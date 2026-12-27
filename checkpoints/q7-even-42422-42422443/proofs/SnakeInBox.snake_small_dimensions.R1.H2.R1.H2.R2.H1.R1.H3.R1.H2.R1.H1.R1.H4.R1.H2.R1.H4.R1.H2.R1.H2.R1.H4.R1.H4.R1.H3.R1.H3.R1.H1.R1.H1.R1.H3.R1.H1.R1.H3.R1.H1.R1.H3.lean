import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35453 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359031) (lf 972874287273410608) (lf 155655)) (node (lf 8338730055520019054755) (lf 1144030862041055260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 139646433181750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 1022413883576811558) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 3359079) (lf 7674701319752812838968) (lf 11476770955)) (node (lf 783720904639398026) (lf 9371873817837565493278) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 7896161338824648720460) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 127558584336488) (lf 1941709) (lf 1941709))) (node (node (lf 3422773267) (lf 86870478766110) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 1026916379263418414) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 1144031961552781398) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 990876589946519566) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 1035923578652311580) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 1022431474555158548) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 792721505414152214) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3547567) (lf 972881983854805054) (lf 1335443)) (node (lf 8412526037914533249156) (lf 138546787385372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 112156629106746) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 124809335144496) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835723) (lf 3252619) (lf 8191291221909447508030) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1144001175227203614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 954876378753957966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2089199) (lf 7010438364923710062604) (lf 2089199) (lf 2089199))) (node (node (lf 83418980840614172431630340) (lf 117653516009479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 918829989548884014) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721031) (lf 1144052852273938528) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 7674701296663068655630) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915351) (lf 1144013269854748700) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705567) (lf 8486529193584326639668) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 1022435872735952918) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249059068) (lf 1153025968278323222) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1171591) (lf 3244369) (lf 999917875270238296) (lf 1171591)) (node (lf 1035923583015338118) (lf 7896017198347805163550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1035944469373550650) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 1022425979815510078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198713999) (lf 3539325) (lf 999920078051590232) (lf 113811198713999)) (node (lf 97318524477583) (lf 94561892745260) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 1144027563506270286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709713) (lf 140748226920460) (lf 15906709713) (lf 15906709713))) (node (node (lf 84023517546408279781031942) (lf 927828389891653660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 1144009971320422446) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1022424876948422668) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 792721505279934484) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282383) (lf 117653516009500) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 139646432919606) (lf 4765294659) (lf 4765294659)) (node (lf 122609976598687) (lf 1022439171539320858) (lf 122609976598687) (lf 122609976598687)) (node (lf 3244301) (lf 990888685379911706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3359067) (lf 1153025969352065062) (lf 1253509)) (node (lf 11879653541) (lf 1144001175226859550) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 139646433181754) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056431) (lf 124809335324742) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 98959536390151) (lf 9731956877) (lf 9731956877)) (node (lf 3288719405) (lf 918828890037256236) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 1144030862041104468) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 8191210129628363997196) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 94564442800156) (lf 10268893333) (lf 10268893333)) (node (lf 483373) (lf 98962489425972) (lf 483373) (lf 483373)) (node (lf 66526426865689) (lf 1022424877082640398) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 1153022669609173012) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104910) (lf 1144026463994478620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311491) (lf 116554273030198) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 124809469231198) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 140752253567002) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3506487) (lf 140749300826160) (lf 548875)) (node (lf 88253503491431971867082756) (lf 117655797940252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1035953265466703926) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 1022425978204897318) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3260777) (lf 990899682509619256) (lf 13624270987)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8486457149184428113996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1044959923018727518) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 86870479028254) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 1144009971319881774) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510599237829) (lf 1135024762164019286) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 936836692953399310) (lf 1728691) (lf 1728691))) (node (node (lf 86871821664394) (lf 98959670804508) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341883) (lf 963869282746941492) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825607806998102042) (lf 1044959918052671508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953151) (lf 972865490509299734) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 106501) (lf 3162439) (lf 140750240350270) (lf 106501)) (node (lf 56628540137507) (lf 1144039658134208540) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973352521) (lf 1144026463994478650) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 1022421581366280248) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 1153040264614051902) (lf 7527046280383705464964)) (node (lf 1433647) (lf 783720896786710572) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 963883576398102606) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7010456379322219577356) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136316053) (lf 126450682773511) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 9371873826633658515502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 9372081023002843512934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 8560181040999756775438) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696838159) (lf 116553870131228) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551768223) (lf 1144013269855305780) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332689936415) (lf 140752723296278) (lf 53332689936415) (lf 53332689936415)) (node (lf 3416479) (lf 792721505682587674) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3424597) (lf 17181671584) (lf 139271)) (node (lf 3825541159) (lf 9371756724247253647390) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 117653784674362) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 138003474792510) (lf 909387) (lf 909387))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 1144008871808253996) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523155985) (lf 963886874530332756) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248886993) (lf 7010555458514021908492) (lf 17248886993) (lf 17248886993))) (node (node (lf 711652314142883974) (lf 1035914782559158300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 66524279136281) (lf 954862082686631988) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 124809334849548) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654554501334) (lf 972865490375082004) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 105014032031895) (lf 126450682773532) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 112156629106742) (lf 13624729795) (lf 13624729795)) (node (lf 122609909481630) (lf 124805711134758) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244303) (lf 990893083426488346) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3490139) (lf 1153022671488221232) (lf 1646737)) (node (lf 15637815465) (lf 963857187447717918) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 138546787385402) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 1022435876628267088) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 8925954076) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 9298122878036193493036) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586627) (lf 1144030862041153620) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 990910674673270796) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 1135001672419213340) (lf 10805780629) (lf 10805780629)) (node (lf 8389091381) (lf 1135006070465839156) (lf 8389091381) (lf 8389091381)) (node (lf 103971162662587912732344344) (lf 124809334865934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 990896381558767636) (lf 2089211) (lf 2089211))) (node (node (lf 88521290481808) (lf 113256140750876) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377215173) (lf 116556286296118) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859747) (lf 17181925536) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 855774099891798052) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 972878685319921720) (lf 1138821)) (node (lf 99517413499043) (lf 125351037190172) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1135033558256894006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 124809335062566) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3457387) (lf 999920075904106552) (lf 1155085)) (node (lf 97318390292621) (lf 963857189729648670) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1135019264605683788) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 720654015100207116) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1144001175831429150) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 963865983540740142) (lf 3557072917) (lf 3557072917)) (node (lf 134704738771093) (lf 139646433230938) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131109) (lf 1044923084010487822) (lf 8121131109) (lf 8121131109))) (node (node (lf 86871821664394) (lf 954862082686615580) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228243487) (lf 1026919677798596660) (lf 4228243487) (lf 4228243487)) (node (lf 16913244372) (lf 1022407285433204758) (lf 16913244372) (lf 16913244372)) (node (lf 140204310257855) (lf 7674593214670058078230) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1155205) (lf 3293511) (lf 120959433703492) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 138546787581980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 113256140750906) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 1022435875017654328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 25840603766799) (lf 3187075) (lf 7674737355146901635140) (lf 25840603766799)) (node (lf 34637904994319) (lf 810742494819418156) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 792721504743063564) (lf 16040714415) (lf 16040714415))) (node (node (lf 954862087250813060) (lf 1144031961552699399) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638441930791) (lf 963865985822670894) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 1022399588180606988) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 6789077440436839301140) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613777399830) (lf 125351036895260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650795946142) (lf 116553870164022) (lf 139650795946142) (lf 139650795946142)) (node (lf 52232909938719) (lf 1130507970409906202) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178761) (lf 972865490777735194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598041) (lf 3424599) (lf 1153018272636338212) (lf 598041)) (node (lf 7046766629) (lf 954849988058726430) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 117655797940282) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 7600842271574514024582) (lf 86870478536732) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 963864884029112364) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 963886876543598676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362330144976) (lf 7010591487311040937996) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 963857191810515078) (lf 810742494416699420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416614568) (lf 1026919677798301748) (lf 12416614568) (lf 12416614568)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528305946681) (lf 6789149498030877360148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 122608365592731) (lf 954875276826345500) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042021443) (lf 1144026463994478646) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315920) (lf 124807321747518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 7969849208440028119066) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7379454317793767374980) (lf 3408225) (lf 1153025970023153712) (lf 7379454317793767374980)) (node (lf 3020251171) (lf 1134993975837933598) (lf 3020251171) (lf 3020251171)) (node (lf 112713566560397) (lf 1144039658134208570) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027071633) (lf 125351036682245) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 9371981911925203976236) (lf 11879702673) (lf 11879702673)) (node (lf 14295916691) (lf 9298194957620464107604) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 720657313769357326) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 95661404307484) (lf 14563942553) (lf 14563942553)) (node (lf 434205) (lf 918833286070501428) (lf 434205) (lf 434205)) (node (lf 119311441764553) (lf 124805308383252) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345131228) (lf 990910675210141716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805772432) (lf 1135020364117164060) (lf 10805772432) (lf 10805772432)) (node (lf 8412670170696942895236) (lf 117654187327542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 855775199403425830) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 140749837697080) (lf 1335431)) (node (lf 125906229469349) (lf 139646433181724) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1144052852273938486) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1022424879364341808) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 8191237178713918963774) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 86869472395294) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1144026463994839116) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 720657313635139596) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509587) (lf 98964972453940) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 1035923578652409902) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1144052852273938522) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 1153018271159943182) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329101) (lf 1026919677798285340) (lf 1946329101) (lf 1946329101)) (node (lf 34638576148511) (lf 1026919677798645812) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 1022424877619511318) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099733975230) (lf 1153022669743390742) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 122887) (lf 3359055) (lf 120960239009872) (lf 122887)) (node (lf 783718705347707014) (lf 783713200205316126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 1144027563506122810) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 140749837197368) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 8560262135479863541828) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 810742497369554988) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491791) (lf 113257751461966) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248936145) (lf 972865489838211084) (lf 17248936145) (lf 17248936145))) (node (node (lf 84022336846697872777953286) (lf 783713199668314140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 1144009971320176686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 7010456383720266088468) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606352326811) (lf 139646432886812) (lf 122606352326811) (lf 122606352326811)) (node (lf 516145) (lf 125351036928054) (lf 516145) (lf 516145)) (node (lf 69825364418639) (lf 1130517866014703642) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 6789149501329412243482) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3211609) (lf 7674674288259443916838) (lf 1253511)) (node (lf 11342766245) (lf 1026907583170396190) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 125351037190202) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 140752723673156) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 95660598853639) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1035922479140782124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448465) (lf 1026937269984641108) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362061512880) (lf 1153022669072302092) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5972893719) (lf 927836086473162780) (lf 5972893719) (lf 5972893719)) (node (lf 4228341787) (lf 918833285130829876) (lf 4228341787) (lf 4228341787)) (node (lf 53332287348821) (lf 1022408384407977998) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466033208) (lf 1153018271562596372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122608365592719) (lf 1026932871938015260) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681079912863791333380) (lf 113257751363638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 124808529707088) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 1153025968546758682) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1812062219) (lf 3391845) (lf 1153040263674527792) (lf 1812062219)) (node (lf 11611234467) (lf 7896134291938117009438) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 138546787582010) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 140752723837016) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 138547525812252) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 95661404373038) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 117654187360342) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 6124994650483552600078) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 963865983540641820) (lf 50029859676187) (lf 50029859676187)) (node (lf 1024029) (lf 927840487338524724) (lf 1024029) (lf 1024029)) (node (lf 119311374647448) (lf 1022418280415428628) (lf 119311374647448) (lf 119311374647448)) (node (lf 1139548161054703836) (lf 720660612841160726) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013838499) (lf 1026937269984591900) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 6443188278) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 124809335046180) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 855780696961564720) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 120958091526192) (lf 286727)) (node (lf 1351717) (lf 117653784674332) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 125351037239350) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 1022418281623388198) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3424615) (lf 7969849224932702535736) (lf 13624254603)) (node (lf 1417261) (lf 954849988461625374) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 954875277229064268) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 17181671523) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 918821194462494750) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1035923578652377134) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 8486529212276024311894) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 792721504877281294) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 95665565057052) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 8486457135990288580660) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844703002650) (lf 124809334915092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 828750302433181718) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3195205) (lf 120959031050302) (lf 1597587)) (node (lf 8412526040113556504708) (lf 139646433230876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 1035940071326974010) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 1022439173015715888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3375481) (lf 1153035866567475262) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 9298185920734395400222) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858300615) (lf 9298113889528636407886) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958095) (lf 990874390789013516) (lf 1958095) (lf 1958095))) (node (node (lf 83418980840616371656237060) (lf 6442926085) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 7896134300734210031662) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775720983) (lf 9298194966416557129828) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549845) (lf 8191210130727875624974) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636696870927) (lf 3892756508) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638307647519) (lf 1026919679140855860) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701911) (lf 124809334931478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 1153035863883120662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1044953871544025176) (lf 1237127)) (node (lf 1384489) (lf 810734800385507358) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 116556286296122) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909421) (lf 1022431477373730878) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 3359103) (lf 140752254074968) (lf 96217938911371)) (node (lf 105015240155279) (lf 918828887084285996) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 9371981930616901648462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248919761) (lf 7231862344203410636812) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879251) (lf 954849988058529820) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 98959939256372) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1022425976460066828) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 828750302298963988) (lf 17114783975) (lf 17114783975))) (node (node (lf 122606352326799) (lf 6040272924) (lf 122606352326799) (lf 122606352326799)) (node (lf 5033730115) (lf 927853678659469366) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579551) (lf 1130525562596212762) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 8191147086930162090010) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384581) (lf 3391835) (lf 1153035864956862502) (lf 1384581)) (node (lf 12416524453) (lf 918821190502924318) (lf 12416524453) (lf 12416524453)) (node (lf 12248998395249496195084) (lf 125351037239354) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958091) (lf 1022439174492110918) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 98965106622492) (lf 10805715087) (lf 10805715087)) (node (lf 3288703017) (lf 7896161321232462676012) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 1026937269984690260) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8560145011103226118156) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1026915279751708700) (lf 10805780631) (lf 10805780631)) (node (lf 483357) (lf 1026919677798334516) (lf 483357) (lf 483357)) (node (lf 66526963769417) (lf 1022425976594284558) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007707) (lf 7305766418486741418004) (lf 1007707) (lf 1007707))) (node (node (lf 8191210140627843072142) (lf 954876376337989660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182403) (lf 116554675683382) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 138003608764510) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 1153043560733065242) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 855785095008075832) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1135024762163740700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 1135032458745249846) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1022431475763118118) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3309929) (lf 1153035866164822072) (lf 11476885643)) (node (lf 3288702989) (lf 9371900839435329765406) (lf 3288702989) (lf 3288702989)) (node (lf 8707854109071898132620) (lf 954875279242330188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 140752723886174) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 1035914784774340638) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 918829986595946542) (lf 3825639461) (lf 3825639461)) (node (lf 121510599237781) (lf 1144031961552978006) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 972865489972428814) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10604470418) (lf 98959939239964) (lf 10604470418) (lf 10604470418)) (node (lf 4228309039) (lf 963869284357554228) (lf 4228309039) (lf 4228309039)) (node (lf 139103053717709) (lf 140752723279892) (lf 139103053717709) (lf 139103053717709)) (node (lf 141304358887647) (lf 120957017702422) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 172037) (lf 3211591) (lf 891820489096872004) (lf 172037)) (node (lf 56628540203047) (lf 126451891093532) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 954876376337989690) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 1022424879901212728) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3473785) (lf 999920076306759742) (lf 918828891447050372)) (node (lf 34637904994343) (lf 783720897055146028) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945487) (lf 8412679181188222074958) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911023) (lf 990876589812301836) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 963883579015348302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 7896161322331974303790) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 15235022971) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 1153035863346249742) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882882575) (lf 117653515976732) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819218590) (lf 9372080995515052818484) (lf 12819218590) (lf 12819218590)) (node (lf 69825498701855) (lf 124805308432410) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 828750302701617178) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3490133) (lf 140752387833950) (lf 204817)) (node (lf 7046766631) (lf 86865311350814) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 117654187327546) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 1044959920871243838) (lf 909355) (lf 909355))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 918828887084318764) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 963886874932985940) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886961) (lf 990888684440387596) (lf 17248886961) (lf 17248886961))) (node (node (lf 7895918115861830975622) (lf 86869471903772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 963869282075590708) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 1022439170599796748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 120957017686036) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122606218076311) (lf 8053538844) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161600707) (lf 1035940071326974006) (lf 14161600707) (lf 14161600707)) (node (lf 139652943757470) (lf 124806382223408) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260687) (lf 8191183115727181119514) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3539291) (lf 7231979457584931782704) (lf 1384601)) (node (lf 15637881001) (lf 86867861520414) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 139646433230906) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 124809335406672) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 9060171804) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 1035922479141044268) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586579) (lf 1026937271326900308) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 999920072951316492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 1144008871808172060) (lf 12416393365) (lf 12416393365)) (node (lf 3959791645) (lf 1144013269854797876) (lf 3959791645) (lf 3959791645)) (node (lf 103972048137830297584173080) (lf 1022439170734014478) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2072701) (lf 8191210134026410508308) (lf 2072701) (lf 2072701))) (node (node (lf 10805821592) (lf 1026933971449659420) (lf 10805821592) (lf 10805821592)) (node (lf 125908377247941) (lf 1135023662652096566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 1044925284241702948) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 120958628397112) (lf 1204357)) (node (lf 125905692565667) (lf 126450683035676) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 1144040757645852726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1044959919260631078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143965709) (lf 3506539) (lf 140752253812792) (lf 42333143965709)) (node (lf 95119232770189) (lf 9371909846634584522782) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1144026463994642508) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 6124958620587021942796) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 95666571755566) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 95663551889454) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206597) (lf 1135033558256894042) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 140748226936846) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944730714125) (lf 963869282075574300) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 1035926877187555380) (lf 8523341871) (lf 8523341871)) (node (lf 16913244364) (lf 1022408384944848918) (lf 16913244364) (lf 16913244364)) (node (lf 140203773386943) (lf 1153012774138593302) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1220741) (lf 3342663) (lf 1044942876427747396) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 139646433427484) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1035941170838618170) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757368004680) (lf 120958627897400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43433863553039) (lf 3219847) (lf 7969930296323065118788) (lf 43433863553039)) (node (lf 34637770711055) (lf 7527082324569524437036) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439694991) (lf 9371909873022863589454) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248936169) (lf 828750301762093068) (lf 17248936169) (lf 17248936169))) (node (node (lf 1237015) (lf 125352379449351) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 9371909855430677545006) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 1022401787203895308) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 990874391325884436) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521357615255) (lf 126450682740764) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 117653516009526) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364451407) (lf 1022424877887946778) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 120957017735194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3473751) (lf 990893084097576996) (lf 598057)) (node (lf 3825606697) (lf 963857187447685150) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1135024762163740730) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 124809335308356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 94560953008133) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 94564040261676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 9298122900026426048596) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144944) (lf 7969822179145682452492) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1253401) (lf 94561624227868) (lf 1253401) (lf 1253401)) (node (lf 12416614552) (lf 98964100005940) (lf 12416614552) (lf 12416614552)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 7010555462912068419604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014031999119) (lf 963882476215304220) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042054213) (lf 963883575726948406) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 138001461280830) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227925) (lf 990896381961420826) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3440993) (lf 1153029268558086192) (lf 1138699)) (node (lf 3959791659) (lf 1144001175226892318) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 126451891093562) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 124809335472216) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 125353386082332) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 1144008871808794668) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 9371981933915436531796) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7010429358823966933006) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 918829986595848220) (lf 14564139161) (lf 14564139161)) (node (lf 1024053) (lf 918833286473154612) (lf 1024053) (lf 1024053)) (node (lf 119311441764505) (lf 1022407285298987028) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153060609606975724) (lf 999920073488187412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2617548835) (lf 1144027563506122780) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1035945568885194806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 1022425978070679588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 972868789715271718) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 882809991307231294) (lf 1204363)) (node (lf 125906229502117) (lf 125351037239324) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 954875276826345530) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1022425978875985968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 7674737351848366751806) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1134993975838195742) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9372081008709192351820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 6789068428839538032652) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801187861) (lf 98962489376773) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 95665565155374) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1135032458745249888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 7305739393590442262542) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 1035926877187244060) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1035926877187604532) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1022425977131155478) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099197104318) (lf 7674701301061115166742) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 188423) (lf 3457359) (lf 1044949473497514064) (lf 188423)) (node (lf 8486285992611741450374) (lf 783713200473751582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 963886874261880890) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 140752723574840) (lf 15638257833) (lf 15638257833))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 8191327255104513048646) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 8486313016404165951532) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125297862) (lf 1135020364117262414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 120957017620492) (lf 17248936113) (lf 17248936113))) (node (node (lf 84023517438318590189256710) (lf 86865042718748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 1135002771931267118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1022413881831981068) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 990876590349172756) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357582479) (lf 112155286781980) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228325425) (lf 126450682773558) (lf 4228325425) (lf 4228325425)) (node (lf 69825364418591) (lf 1022435873004388378) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326217) (lf 7010510430214329516058) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3227993) (lf 1153022670817132582) (lf 1384583)) (node (lf 11879653543) (lf 1035914782559354910) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 126450683035706) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 140754334285892) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 95666571690012) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 94566053527596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1035944469373599828) (lf 14027432137) (lf 14027432137)) (node (lf 1153051262549885104) (lf 7674701295563557027852) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 3825410069) (lf 954857684640038940) (lf 3825410069) (lf 3825410069)) (node (lf 3959840795) (lf 954862082686664756) (lf 3959840795) (lf 3959840795)) (node (lf 66526426882133) (lf 1022413881966198798) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543862660726840) (lf 7010591491709087449108) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7010483411371519295630) (lf 1035940071326973980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926681115943860034904068) (lf 1135020364117164086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 124809066578008) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 990906277566218266) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2885902347) (lf 3424613) (lf 140752253747248) (lf 2885902347)) (node (lf 11611234443) (lf 927828390697353246) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 139646433427514) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 140754334449752) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 139646903238684) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 927837185984872494) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1144031961552732246) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7010438366023221690382) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 95663551791132) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389042221) (lf 7896161325630509187124) (lf 8389042221) (lf 8389042221)) (node (lf 977398781112287384) (lf 1130507970007253012) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089087) (lf 6789095455934860443670) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1035944469373550620) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 126450683035702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1022439172210409508) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457327) (lf 882802294725836848) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 999895885037682736) (lf 155659)) (node (lf 55528357437477) (lf 117654187327516) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 138546787385398) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 1022421580158320678) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403045515) (lf 3457383) (lf 8191210153817619808312) (lf 10403045515)) (node (lf 24741897609229) (lf 8412670147600688250910) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 954875277631717452) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 17181728988) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 927828393717252126) (lf 10403094675) (lf 10403094675)) (node (lf 98968060313746) (lf 95665565122606) (lf 98968060313746) (lf 98968060313746)) (node (lf 121510330785989) (lf 1026938370838528086) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 828750301896310798) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1135002771930857500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 954862085102796852) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844702937114) (lf 138003474448404) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457101795695841518534718) (lf 855771900197453846) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3293509) (lf 999903581619077182) (lf 1597603)) (node (lf 8412526040113757855876) (lf 125352379449372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 112158239719482) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3408249) (lf 990910678028714046) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 1144001175227400222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 9371900865823608832078) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958063) (lf 720660612170072076) (lf 1958063) (lf 1958063))) (node (node (lf 99516071190675) (lf 6442926087) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 927837186790375470) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 1135032458745413732) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 7305793436785970806798) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 112155286749212) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216672815) (lf 9298185932829023305780) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001951) (lf 1022439171270885398) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260675) (lf 140752253534230) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3375445) (lf 140751985180760) (lf 1368199)) (node (lf 2751782949) (lf 810734800788160542) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1135023662652096570) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1130517868430622782) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 3383707) (lf 1153043564893814872) (lf 113810124955787)) (node (lf 131404458762415) (lf 94564040228908) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 1144027563506466894) (lf 1712209) (lf 1712209)) (node (lf 17248919729) (lf 7010510422517748121612) (lf 17248919729) (lf 17248919729))) (node (node (lf 118208171548823) (lf 86867458637852) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279136309) (lf 918833285130797108) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 855771900063236116) (lf 17114783959) (lf 17114783959))) (node (node (lf 122608365609119) (lf 6442926108) (lf 122608365609119) (lf 122608365609119)) (node (lf 13356277955) (lf 963882476215304246) (lf 13356277955) (lf 13356277955)) (node (lf 140202699514015) (lf 1044959918455324698) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162383) (lf 1153018271965249562) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3440987) (lf 1153043561538371622) (lf 1253521)) (node (lf 15637749925) (lf 927828389891883038) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 126450683084858) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 9060139036) (lf 11879456911) (lf 11879456911)) (node (lf 3288702993) (lf 954857687056285740) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 1035944469373648980) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1153025967607234572) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1035922479140667420) (lf 12416393367) (lf 12416393367)) (node (lf 1024059) (lf 1035926877187293236) (lf 1024059) (lf 1024059)) (node (lf 66526963769369) (lf 1022431474152505358) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007675) (lf 7674701299961603538964) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140077751713934) (lf 963883575726948380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 1026937269984591926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892579) (lf 127558583844968) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 792723705108496420) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 882806692772347960) (lf 548899)) (node (lf 88255274414891845003001860) (lf 1144031961552699420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1144039658134208566) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 1130517866820010022) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3391851) (lf 990910677626060856) (lf 13624369291)) (node (lf 3020201997) (lf 963857187716382750) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 9298113888429124780108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 140754334498910) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 86870479274014) (lf 12013723795) (lf 12013723795)) (node (lf 3825639445) (lf 927837185984905262) (lf 3825639445) (lf 3825639445)) (node (lf 134704738771141) (lf 9372081014206750490710) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 120957017636878) (lf 2007157) (lf 2007157))) (node (node (lf 10604470410) (lf 918833285130780700) (lf 10604470410) (lf 10604470410)) (node (lf 4228309023) (lf 9371909858729212428340) (lf 4228309023) (lf 4228309023)) (node (lf 138553297895628) (lf 1022401787874983958) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304358887615) (lf 999887088273571862) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3227975) (lf 936856485370658884) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1135033558256893980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 963883575726948410) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 1022431476971077688) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891648401540) (lf 3506553) (lf 140752253861950) (lf 918828891648401540)) (node (lf 26941189316623) (lf 9371729710346070769708) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 8486466157483194499150) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 8559982881516640485388) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 1144027563506122759) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098979476296204436) (lf 954858786567913518) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110882003) (lf 1022395190134030348) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 1153043559927758862) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431767) (lf 6040240156) (lf 52231030431767) (lf 52231030431767)) (node (lf 17047216302) (lf 112155286782006) (lf 17047216302) (lf 17047216302)) (node (lf 52232909938767) (lf 137999447965722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 855771900465889306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3359063) (lf 7010555471708161441828) (lf 335889)) (node (lf 3288670245) (lf 918821190502891550) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 1026938369496236090) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 1022425980218163268) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 927836086473277484) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750395921) (lf 8412679184486756958292) (lf 53331750395921) (lf 53331750395921)) (node (lf 15638077617) (lf 8191147079233580695564) (lf 15638077617) (lf 15638077617))) (node (node (lf 963853893275631750) (lf 1134993975837704220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 98962086740020) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440164409) (lf 999887088139354132) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 105014032031887) (lf 138546787074076) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 112158239719478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943691934) (lf 101165807984696) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326223) (lf 1153022670011826202) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646745) (lf 3318163) (lf 7969849220534656024624) (lf 1646745)) (node (lf 1400875) (lf 1035914782559387678) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1035953265466703930) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 1022439175163199568) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 113258757996572) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1135001672419639340) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9298185950421209350228) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 140752253452300) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 810743593928343580) (lf 14563877013) (lf 14563877013)) (node (lf 8389091357) (lf 7822338320538517733428) (lf 8389091357) (lf 8389091357)) (node (lf 103972048106303450790821912) (lf 1044959917650018318) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 1153025968144105492) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805821584) (lf 1035941170838618140) (lf 10805821584) (lf 10805821584)) (node (lf 7822338331541218279556) (lf 1144030862041055286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1022413883442593828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 792724804620124198) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 999900283084193848) (lf 1138823)) (node (lf 125906229436579) (lf 8053800988) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 138546787582006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 140752723427366) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217805837) (lf 3285391) (lf 1153043562746331192) (lf 42334217805837)) (node (lf 97318390243469) (lf 86867861782558) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271347279) (lf 1035940072535146572) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927759) (lf 7010402336126691033100) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 95666437570606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 95663954542638) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1144040757645852762) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 7305649321597894688782) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378261) (lf 98962086723612) (lf 1946378261) (lf 1946378261)) (node (lf 8523341855) (lf 98964100300852) (lf 8523341855) (lf 8523341855)) (node (lf 138553297895628) (lf 1022413882503069718) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445881521099734106334) (lf 1153018271696814102) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1351813) (lf 3457357) (lf 1044943975939375174) (lf 1351813)) (node (lf 96218610196643) (lf 1144052852273938460) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 113257751363642) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 124809335210040) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863667727) (lf 3375485) (lf 8560226106682844512324) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 7822230229749414133804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 113256140849230) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040927441) (lf 855771899526365196) (lf 16040927441) (lf 16040927441))) (node (node (lf 47830836387863) (lf 1144040757645852677) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 95663954804782) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 124805308317708) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 720660612706942996) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521357615247) (lf 8053506076) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 6040272950) (lf 139650795946142) (lf 139650795946142)) (node (lf 52232909873183) (lf 1022425977399590938) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227913) (lf 999887088542007322) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3490135) (lf 990899681167441956) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 86867458834462) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1144031961552699450) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 1022439174357893188) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 95660598853637) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 94564442914860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 9371909876321398472788) (lf 114912858316945) (lf 114912858316945)) (node (lf 1071986469257216176) (lf 990893082486964236) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1677910037) (lf 94561892663324) (lf 1677910037) (lf 1677910037)) (node (lf 12416516248) (lf 1135006070465806388) (lf 12416516248) (lf 12416516248)) (node (lf 9076798001593970114710) (lf 1022401787338113038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 990888684977258516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122606218043535) (lf 112156226453532) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042086981) (lf 113255738097718) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 124807724400708) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277077) (lf 8191210137324945391642) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 1153030368069730352) (lf 1006739467)) (node (lf 3959808043) (lf 8486421095098641645598) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1135033558256894010) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1022439175700070488) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 126452897726492) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 810743594331045934) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1144030862041350228) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 990873291411587086) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 927837185984806940) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 8412634130898297126964) (lf 368669) (lf 368669)) (node (lf 119311374647496) (lf 1022408384810631188) (lf 119311374647496) (lf 119311374647496)) (node (lf 1153060609606975708) (lf 140752253517844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11208532131) (lf 963886874261880860) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 117655797940278) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 134705812644037) (lf 1022431475628900388) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227943) (lf 1044926383753330726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 891817190561988670) (lf 1335435)) (node (lf 6641602578041397330052) (lf 126450683084828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 963882476215304250) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 1022431476434206768) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098436) (lf 3424627) (lf 8191246185913173721150) (lf 81000834017453136398098436)) (node (lf 792728653582860428) (lf 1144001175227154462) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 954876376740692046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 8559955859918876213260) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 98962489376775) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 1135002771930955822) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 126451891093600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 98964099989532) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 1135006070466150452) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701915) (lf 1022431474689376278) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 7969849206241004863510) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3490127) (lf 140751448309840) (lf 319495)) (node (lf 1035920284480454790) (lf 810734797969588254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 116554273030202) (lf 14564335817) (lf 14564335817)) (node (lf 15638241481) (lf 140749837393976) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 8560262142076933308496) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 810742498980167724) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 1144027563506221134) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040730801) (lf 999887087602483212) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546404981246148614) (lf 86865311154204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 1144009971320225838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631495) (lf 1022418279878557708) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 8559982885914686996500) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282391) (lf 113254932627484) (lf 105014166282391) (lf 105014166282391)) (node (lf 466993) (lf 8053538870) (lf 466993) (lf 466993)) (node (lf 69825364353055) (lf 124809334964250) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178765) (lf 6789194537325686030362) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646727) (lf 3277145) (lf 7674701309857208188966) (lf 1646727)) (node (lf 12416524455) (lf 86869472100382) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 8053801018) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 98959536390149) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1135001672419328044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 116556286345300) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 7969849200743446724620) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 963864884028997660) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 963869282075623476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1022418280012775438) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496542763149099064) (lf 990893083023835156) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191075032088930599054) (lf 112158239719452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907571876035) (lf 1144027563506122806) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 15235514528) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 990910675612794906) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9597722763) (lf 3457381) (lf 1153043562209460272) (lf 9597722763)) (node (lf 11745452195) (lf 927828391100006430) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 1144052852273938490) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 124809469722718) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 139647037456412) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 963865983540707374) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 117655798022230) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 720660612304289806) (lf 2023603) (lf 2023603))) (node (node (lf 50029859659795) (lf 95663954444316) (lf 50029859659795) (lf 50029859659795)) (node (lf 8389042205) (lf 954862083089530932) (lf 8389042205) (lf 8389042205)) (node (lf 119311374549144) (lf 1022424877485293588) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 7010456384819777716246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013854883) (lf 116556286296092) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8053801014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 1044959919126413348) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 891809493980594224) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286731) (lf 3473719) (lf 1044931881311469616) (lf 286731)) (node (lf 55528894341157) (lf 1035945568885194780) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 139646433230902) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1022424878693253158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3539303) (lf 1153025970560024632) (lf 11476787339)) (node (lf 3288703013) (lf 954849990474891294) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 8412670172889455689804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 17181925596) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 963857190736281630) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1135002771930923054) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 1035945570093285462) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 855771899660582926) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1144009971319816220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 963869282344288308) (lf 4228341791) (lf 4228341791)) (node (lf 12765696388194831515674) (lf 1022439171136667668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953183) (lf 936836693490270230) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1044939577892864062) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135032458745249820) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1135019264605519930) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 140754334122032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918813498284261508) (lf 3424633) (lf 8191327250706466537534) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 6641611587432091074604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609573945543) (lf 963883575995449422) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 6789095450437302304780) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 126450682773509) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 927837187193028654) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 1144040757646000230) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 7969885230639977381902) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431771) (lf 113254932594716) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216672799) (lf 1035926878395613236) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701903) (lf 1044959918186889238) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326211) (lf 1153043560464629782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3391829) (lf 122060555944030) (lf 1630343)) (node (lf 3288670247) (lf 810734802398773278) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1144030862041055290) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 124809335259198) (lf 909411) (lf 909411))) (node (node (lf 113811198828687) (lf 3408255) (lf 140752388325470) (lf 113811198828687)) (node (lf 131403519221903) (lf 94564442882092) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 9372081009808703979598) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 6789194529629104635916) (lf 15906513073) (lf 15906513073))) (node (node (lf 118208171532435) (lf 86867861291036) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 927840484519755828) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 936836693356052500) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 125351036928028) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 112156226453558) (lf 13624713411) (lf 13624713411)) (node (lf 139652943757518) (lf 124805576917028) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211535) (lf 7010591495007622332442) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3473755) (lf 990893084902883376) (lf 1384593)) (node (lf 12416589993) (lf 954849988058759198) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 8053850170) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 140754334302278) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 3892543493) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1135023662652194900) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 990906276626694156) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 94566053412892) (lf 14563877015) (lf 14563877015)) (node (lf 3959857197) (lf 98964100038708) (lf 3959857197) (lf 3959857197)) (node (lf 103972048137830297584173128) (lf 1130517865209397262) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2072827) (lf 7969849205141493235732) (lf 2072827) (lf 2072827))) (node (node (lf 88521290481808) (lf 113255738097692) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 1035944469373550646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 17181728928) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 828752502127525924) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 936849888300892216) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 6443188252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 126451891093558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 1022435873809694758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3441003) (lf 1153040264211398712) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 963857188119035934) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9371900864724097204300) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 140753059471464) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 1144001175697211422) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 954858784151781422) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 138546787385434) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389599349) (lf 999887087736700942) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403070090) (lf 927840484519739420) (lf 10403070090) (lf 10403070090)) (node (lf 8523341879) (lf 98962489688116) (lf 8523341879) (lf 8523341879)) (node (lf 14832795852) (lf 124805308399638) (lf 14832795852) (lf 14832795852)) (node (lf 141304358756543) (lf 140748227002390) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 565253) (lf 3260743) (lf 972885282389688388) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1144040757645852700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 113255738097722) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1130517868027969592) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3539321) (lf 1153043563148984382) (lf 1171471)) (node (lf 61026184060967) (lf 810742494550982700) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439695047) (lf 963883578008715342) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 738678309214519308) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087049461892) (lf 1035945571099918422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796951) (lf 963865983809404974) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 1022398488668962828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 720658413683654676) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431759) (lf 6442893340) (lf 52231030431759) (lf 52231030431759)) (node (lf 17047216286) (lf 113254932627510) (lf 17047216286) (lf 17047216286)) (node (lf 69825364451415) (lf 1022413882771505178) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 936836693758705690) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3408215) (lf 990888686051000356) (lf 598033)) (node (lf 3825541157) (lf 927828389891850270) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1035945568885194810) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 954857684640153644) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 8486466160781729382484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248690353) (lf 1153018271025725452) (lf 17248690353) (lf 17248690353))) (node (node (lf 963857191877664902) (lf 1144001175226662940) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 98962489393204) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 140748226986004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 122606218076303) (lf 139646432919580) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 1135019264605519926) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 124806919094328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 7674701303260138422298) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646761) (lf 3375457) (lf 8191210149419573297200) (lf 1646761)) (node (lf 3154485291) (lf 86869472133150) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849541) (lf 1135032458745249850) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 1130525566220091472) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 117656804573212) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 9371972904725949218860) (lf 11879702697) (lf 11879702697)) (node (lf 14295916739) (lf 1035944470581657684) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 1153043559793541132) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 95661135872028) (lf 12416458905) (lf 12416458905)) (node (lf 434221) (lf 7896125296833490157620) (lf 434221) (lf 434221)) (node (lf 103972048137830297584074776) (lf 1022399588717477908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224719069) (lf 990906277163565076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521290481808) (lf 113257751363612) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 117653784674358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1022418281489170468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 828753601639153702) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1044936279357980728) (lf 1204359)) (node (lf 99517413531813) (lf 138546787336220) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 139646433427510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 7969876249829001691198) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1035914782559649822) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784527) (lf 9371981929517390020684) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 990869992742436876) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 963865986829303854) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1026916379263451182) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 139646433427546) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 7674638246268285353998) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 98962489376796) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148527) (lf 1144013269855060020) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1022418280549646358) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 7674674279463350894614) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1613957) (lf 3490125) (lf 972891879459455056) (lf 1613957)) (node (lf 127005338427555) (lf 6641602572536254922782) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1135020364117164090) (lf 14027399365) (lf 14027399365)) (node (lf 15638257893) (lf 1044959920468590648) (lf 15638257893) (lf 15638257893))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 990910678431367236) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 810742496966901804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 1035941170838716494) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040927409) (lf 936836692819181580) (lf 16040927409) (lf 16040927409))) (node (node (lf 47832447049751) (lf 1144040757645852679) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 1035923578652672046) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1022407284762116108) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 6789095454835348815892) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282395) (lf 138546787041308) (lf 105014166282395) (lf 105014166282395)) (node (lf 516153) (lf 6442926134) (lf 516153) (lf 516153)) (node (lf 69825364451359) (lf 1022431474957811738) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260681) (lf 140748227035162) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3178841) (lf 1153018272770555942) (lf 1187975)) (node (lf 7046897705) (lf 86867861487646) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 6443188282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941731) (lf 1044959921273897028) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 95666437472284) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1026915279751823404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 116554675732564) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362329948336) (lf 8191183108030599725068) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3825410071) (lf 918828887084204060) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 1144013269854765108) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 124805308334094) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 8191147083631627206676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592727) (lf 112156629106716) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926090784102505085681668) (lf 113256140750902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 124807858618438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293461) (lf 8560145018799807512602) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 1153035865627951152) (lf 1812045835)) (node (lf 11745468587) (lf 918821193455861790) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1144040757645852730) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1044959922616074328) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 9060679708) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 810743598491795502) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 720658413281001486) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 954858784151683100) (lf 32437673631771) (lf 32437673631771)) (node (lf 1024045) (lf 918833288083767348) (lf 1024045) (lf 1024045)) (node (lf 977398781112287384) (lf 1022413882368851988) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153060609606910172) (lf 1153043560330412052) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11476967587) (lf 116554675683356) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1135024762163740726) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1022435873675477028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 828759099197292592) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 936853186835775550) (lf 1597579)) (node (lf 8412490009117514285188) (lf 8053850140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 112156226453562) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 1022435874480783408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112709673787531) (lf 3506547) (lf 7969930293024530235454) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 86869472444446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364581849158054887438) (lf 954876377143345230) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958119) (lf 720658413146783756) (lf 1958119) (lf 1958119))) (node (node (lf 83418980732527781374738436) (lf 117653516009477) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 1144009971319914542) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 139646433427552) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7305766415188206534670) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870935) (lf 1135006070465789980) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705583) (lf 1144013269855109172) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034719) (lf 1130517865746268182) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249067261) (lf 8191210135125922136086) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3178833) (lf 120960775880792) (lf 581639)) (node (lf 1035923583082487942) (lf 810734798238023710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 116554675683386) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 1022424880303865918) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 3506557) (lf 1153043564356943952) (lf 113810124972175)) (node (lf 105015240155303) (lf 9371756731943835041836) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 113257751511118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919785) (lf 1044923083876270092) (lf 17248919785) (lf 17248919785))) (node (node (lf 84023517546408279848181766) (lf 918821190502694940) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730988573316399126) (lf 9371981913024715604014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631447) (lf 1022421578413490188) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 747685509006147604) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326807) (lf 116553870163996) (lf 122606352326807) (lf 122606352326807)) (node (lf 175926021652528) (lf 138546787074102) (lf 175926021652528) (lf 175926021652528)) (node (lf 140202699579599) (lf 138003474497562) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 7010555466210603302938) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3342681) (lf 8191210143922015158310) (lf 1187973)) (node (lf 15637749927) (lf 1134993975837900830) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 138546787336250) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 98964972404764) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1144008871808286764) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1135023662652145748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 990896381021896716) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 94564040146972) (lf 5973155865) (lf 5973155865)) (node (lf 483381) (lf 98962086772788) (lf 483381) (lf 483381)) (node (lf 66526963769429) (lf 1022421578547707918) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 8191183112428646236180) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140627843104918) (lf 1135019264605519900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 963886874261880886) (lf 117111747289283) (lf 117111747289283)) (node (lf 811075) (lf 16846127264) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 999920073890840602) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10403029131) (lf 3506533) (lf 1153049059767681072) (lf 10403029131)) (node (lf 11745452171) (lf 927828392710619166) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 7822347340931912024140) (lf 130306960629957) (lf 130306960629957)) (node (lf 2072813) (lf 138003609256030) (lf 2072813) (lf 2072813))) (node (node (lf 1812127763) (lf 86870478733342) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 95663551856686) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1135024762163822678) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 7010456380421731205134) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 1026916379263352860) (lf 50031738740763) (lf 50031738740763)) (node (lf 8388976669) (lf 954862083492184116) (lf 8388976669) (lf 8388976669)) (node (lf 119311240331416) (lf 1022425976996937748) (lf 119311240331416) (lf 119311240331416)) (node (lf 14093884496544902529086) (lf 747685509140365334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013887651) (lf 1135023662652096540) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 138546787336246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 140752723410980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 936845490254381104) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1148a55119806e4462907c0c9010e02260448670a41b015408e87d10f650f2e20985e707961c2a905c70b022a481a904c4f309ea009a903c6690cce023c89d52058046006c22b520381ce12948ff44a3894648061e48410a3ff022406551fd808e15328fdc5e90cd2088415051f9888e131c25051f785ea45f28fac4ed0a3947ce0b881f0869f05cc1a744c18d4613028f8c6a31ec7113425f4ef39de63d942498f62a13b3c8c8508493213947be80e8f070926407a8f6cfb31f16067478651eb802a005c0c451e98d46134c36b517d8d46136436b460f8bba1a5c39f860e916f45f445b460f8456183a8f3c38f210d479622590cca3c735c469a91e1832636aa8efcf4f1d82064c7db51dd89ce16bc2c1483b912e20ea48ac393071224528edc5af0ef94766297870aa3af0c1438551d5a30e474e17d83430671474633286d6902f205c37551cf848a384a8dad1b500a9473602a91b50139472e3508796a3931a7c30e51c78b8645aa430c861118a21bc2e8487d912e21f28e2c76905860ec28e1c6930c1947063b482c307591ed645087b500a921064208054a33301548cc8208a37f21ec45488baa37b0afc11d51bb90ae1f6645887d8913722e444d86eaa373124c8dbc5251255216642c87d191661f428dac7bf0f6546ce07c813aa3633a343b491b1196746cc2cc859b0b3a32ca8d9d1b3198216b468051b38b5e16cc65451b18ed246c468885b9996a16e467c51b18ed2329c8d7ccfb0b4232f2653c5a30b4e329a8d6c769075d46ae0b38148a3530bf417f8b54a34f0cec4648805915220128d2c71d113b22a444e86ea90b7228442d47c591621f128d1c389071e2efa8d0c7370d2615442a7859707ee1e14441860c90a71cf429488530c191efe45987bea33f05c40778070a33b03c40384b6386e60d945b1519b80761f6c09d51998fd61eca3dbc0550f6e2172420c7b5114221028cbc0e700e106360b980708317063400d818aa32b0bb48c9c6a505b1464686687190c8a1db28c7c7690e861a9c3cb518d8eca0e6c431518b8baa43a68748860a31303bc0f748519152214241ec8771079206e410881aa30f201c442c8971109461643885d2a307139c2cc8580a3031d940bf859f0b0945fe0dc81eaa2fb22e44384839916a231441c517b8e6e1a4c3be513d87f218323d7c7af227945e61338356a2ef134c25e5175887601c28b9c7b700a920464368810a2e3139c295516f8c3219028b6c6810da122464488652a2d71a843ca51698e8a1e523d4c7a9116d44e63b184490cee44e28b3c44d22cb031c25f5163918a218289ec7630b0a160c324913c8f071d843c148c380d201b40f44875a1d220e2431c73b0f011ebe3af88c3118e1ebc3d488b510c6458a3d5c7ab10e9458e2c285830c8a1b7c3b651618cfe19c28afc7230a3545762ac852a8af3065c77045758aea01b42bc455389de13c4013454d8aa61bec2a6515b8d4612ea8acc6a30ce1455e35184c2a2ab115422980268eff1d8439b86930efd454e13486408c23177430851518bca1aa420687470c45453e3cf8796a29b097c12c8600a29717942f4823aa2931a0c88a829f05da08ea434c7ab10d1451e33b881f8b661d848a2876d116a1ebc43088c3103d45162d9844b0d321d8436e86df0efa439c2c051439172218a8a0c451089e009a89fc77d21cf439c43148839106232289ec6e30ef944ee2f385e9004d20d644b8834a273231c3d4886311861ebc45a876d0dbe160289bc7610efd44d62f187210d0a1802898d1311185220e454888290a7221444b88528efb1d843be513390c244c646288b48ff7225c3fd512f8ff6225c465512d84721aac11e512b808a08e435590f48f6f22543db5129878a1042196c03504b207d4110432386461bd4196512781de07c2892c04504b60afc11c41098212041c38540a58d4a02b40528681010609fc33851238dfa1c242a551218a5a14cc3855043a242410c2159036a24310b4214903aa23f00cc0b58070a23b07d410f511b808e0f24226840ea233178c2f383eea22f40742109026a22b096c12c829ea227375c20e8dd8a05740ac81a841b206540ae21084272055444625783c9081d443e2178431090d443612a82511fee0a547f340a980620a6c23e80a8a2170414095510987561abc1d75107820a05ac095453d8a8614f438551058f1e0eba881c047086a01c2880c5e50ed21d0c38550ff820a0c6c09550fda1f2029c347829ea1f703a40f350f9806202923f5c8b30fd543d612c90f4a1ef05bc0f750f5808a07d411e50f381d203bc76350f1808a096c11f4829916220a2877c7670d0a1c843b94817913a22a440b50ed8d62130a409c8c5102543ae86c85d0a1d3231443750e78f52231a872c407004d438e26385d4a1c3086c15050df83be0b0c0ee45ff8bc617fa86ec7dd11421f2240fc7610d32112c3be86e30b011eb63d6881ea1b705fc1ae50d9a19621ba0d8c1370361435e10d90d58bc60fac303481591722052869c4c70ba122363b0886110c61ebc3d488b5118e1db4321877c907f1f14458883e84df1d843c088c70f52218c224867b04de1b9c2c0426f8ec21a6c137877f06a7194c46388b911190d461a9806b06a1434638a90cf86961d62866c76309ca1602865c8c5118507b6391877883d707ac03281eca193168422383f90935) (ReplayFast.packedGroup 6 0x4ace276851aa56344cc2c252af82de0d52956c3df0a314aae3d588aca553062c7da52a782c60522952c7d10f614a8e10d86890c0d4a8638c92232266433294fc6450ed94a7627184fca5371ce42ac92998f024a5e86c85d2908322dc2e94309909221ec44e84ff06121d62268c84109a14a5643488cd0f014a163979284a52719cc38b876ca5231574947d0e924614a3604090f8a5031cbc940528b84220a7a93cc4e524f14a2620684baa4fb49f42e952878e861a9c3ca52858e1e4a0e44685810c8a19243b691310ef949e638c88b3111a16044639278a5030e543c0527f8aba174a93ec87110de1ea4865876d0c861df293dd0cb0b0249e6324877ca4ef0fdc2945275803a0c12939c62507ee186a935c8690b05433e2af90ce8c43186c31086550d5645349358238a4e318942ab8754a4df1aac30d526d909622fa935c1f50c0149a61e2840ea38f488c26391c7117d499e38884e70ab64642932c89d10ca1602931c4ed0a3103460a4801b01a1498612f8238903b450c2c0405587ae207402a525f8d0a1c843b8525d918a12f292dc87711450f9e34383e70bfd1bae43486eaa46b1a1491a519187aa464292cc0850191495e3d488a4a4ab098c1aa525380461042928c1730afd493e38886270ead49362ac918591664612925c87b10c94926387855f116622943ac52478f661fe4116524585b20b6c13e823ca48714a44288864a48305e47d8523f821204aa91ec627229319d48a45191a322433291dc21b064948ae0bc922a9167450c3d488b2a4731f643d352378e4e17fa91ac7210bfd48ce04280caa4631124447522f8d5e45a2916c6af0f3548ae2c190e9a1d2174a914c5ef244f13f4425887ea44b163c3b852238cee1db2910c6870e4e0fac2ff489f898e227a90fc70f243b19dc8e191330ed9486e07380cea43320ec43352178d161dca90ac6ad22d1484e345858b0ee1483e2af85d0a3f703c40f451dda286160a8e6c5310af9471e3d585d0a387139c8dec4490b0146ce2c583f0a343112c2c0519189fa212443251838e26157c3aa514f81c601c28a4c3d50bdd44f62ae8754a21b1ab43ca50ff878a104a87ec55b0ea9433622490cca1b71d848d050c980524732462c041241d22e62f191fa90a7177442948b38ebe4642458c0452291029601880a4915300c487e473d8e7a44f2453c257221922863b290da913f1a548644899807646ca44bc5dd238522563b491c6912701148de48918ec24772447c763230522263b4914e90c71d84431488182d643fa2f7c5db0bdd0476015811c8c1b1774306420b805a082a106c02d04190826016820887b300bc1ec43d7805e0f5a04dc0290135025e0148096813300a404c409d8052027209ec03b027904ee01d813a828300ec0a0413f807604fa09cc03b027104860158120816f00e405b40bb807202ea05cc039017102f601c80bc845f00f41174231807a08c2116c03d0459048e015812287b700bc1ed420f805a083a119c03d0465047e015811e87fb00fc1fe43ff807e0ffa1fdc03f07f5100601f84008f031d843c048479172211a43cc8b910f11eee46287ba90ef2314440484d918a2132400c8c510011e9644a87a48fef22543fb47ed912a1fb23e1c8950f8520be44a88888f9722543e5482d912a20ba3fac8a10fe91f7645087dc8fa722843e94821914220b2405c82110151f9e41087e690ab21dc42a484b90ee212a41bc877106d222e44b889090f722a445347ff91521ffa424c8a91091209e454887a903b2074413485f903a217a421c81d108520ce40e883290db21b444547fd90da1ff23fcc86d0ff11fbe43687ee8f4722cc3d148239166208a3f8c8b10fe11bae44f86ea8f77226437546539126194a3dcc88f0ca501563dd80548f671ee402a47b18f6601523d3c7b100a9003e3d3800e8f4b1e9400747a38f46003a908c3d50cea1c6c2328091054a080c2f9435d8eca0d723b6c75f0ed91e163b087848b0b1d8c2c245898ec616222c0c7630b01160e3b185828b0f1d8c2c345f18bb617c22f9c5db0be5480602392008947011c25151ff808247fa8fbc68323ed46ae02191aaa3971da48e551c98bca47228f8c4d323e147a634091e8a32b09dc8ca516b8ed245aa8b4c76922d144ae12c912aa25b011489641ed8ece07b28a6c5e3229944a60239128a223011c888511d84b24472883c033220d442e019910a815303b40544239808a08e211dc045047508f6022823c848301141204413808e104a20bc047082d10460238410881f011c2074415808e10523ccc7690f311e5e3b487968f371da43cd47958ed21e523cec7690f3908fe022823e843f00d410f47758ece1dd2055c0310155029e01880a6840317a410043cd8bce0f32097c033025d04b6019812c825700cc09540cd80820332068c04101a1188e2f286228297010c0a5414d808605320a8c04302a1053e021814e819f010406740c980820322065c041019502b601880ac8293010c0a44131806604c2300c5e30c0118162f186048c431794310461f8bca187a30ec5e50c39186e2f2861a843b00d410e4225806a0892110c0350441088e01a822287df00dc1f743ed806e0fb21f9c03707e50fc601b83f087eb00dc1fa46038bc6180a303c5e30c0d1de63b387788eef1d9c3bb47738ece1dca3b8c7670ee1480e0209202a297)) (q (ReplayFast.packedGroup 6 0x10646e88dd3083a10ac80e90270a5e14dc29883c5081a409428683f10d021c2c2fc86a323e23fa43388087061e07fc013811106063eb40ef823d03423fc419a8a3c85974e1c80d85730a3e059c7c2816d1e8a03e40b9900b00a2014c20c82cb203e1074215901d204e0f1489483f10c3217ac2fc8ff11fd20cd40f9830f027a08343f787e085974e1c80d857302da3d140b9816700ca01ac20c846908ee11e475a9383222e14bc29b8531078a44a41f886b50d3e18740fd85fd059608e415c8ff88bfb07ec03586f50c0208e402c806100d609dc13f821d0606009a165c1fb204a402c7c28dd11ba61c2c11c85fd0e5209dc1658fe91e0e078c1878289035628da9c3c42708464e248135385a70e4e149c4d383203d4e1620c841d08464e1480e53878832409c88b8427270b101c1f6901aa7071b2481453818a1604b29b3c0650af91ad620c8dd11ba6137c34086710d6a1a7c20891168beb1424811450d8bea14341f8535580fa0384065534181024cfe07680a6a1cb48249b0854b028e4392996c261044145d68aa932ca24b098c10f5105806e45d2289c6a309a6113499f84bf0a261da41d680c7075d144e35184d3089a4cfc25f8681220a19c416684bb224a1b54289935526824d9c1a8537789fa211c45253558f120eb29a0c6a309a61a04226933f097612fc89286d504d64414338808726c6011c9a093610a9e07dc0ff86f306a21a8c2698681224a1b5413593648a271a8c269844d267e12fc34091050ce212ec89286d5086a09ac02393410812185431b851301c2447c9aa9377090d4a162d79284a6ff1dec1d64b2f8b3a2cba38ec71b0e3a1c445c25377810e0b34070937707594df656a837718d14dee399855d0b3214a29bcc36313414dde3cf937706a12b461bb8ad0a6ef43e42c8827926e31cac2a9851ca6ab038488f8681268212049aa83f0a6b3190c89b5355810e0d44395851b0e12154c0fb832aa68b1eec45151c1a37e17ba289c2cd010e122424583f10a0a144c3858351062a0c041538280a24b1a8c269844d267e12fc25d91050d021b2c13380e526864704338827926aa44943c4861d26b1470635184d3089a4cfc8e084bea67f134c3518681267e1b543c79105089a4d543b387a0a67f113434084d30d4609ac9b884bd086a4d14269844d0d464dc425e84350f1e1a0420486370f424d1c99f8778a6e7035c7ff536980f202e29a4c0d91e054cfe22686a30d0244143d087670ce2134c25e843504d6162c1f8848906aa0eb403282770149441622684d30d4617942f187050df244141358641086a12f425d81d926e5441637c86ff0bca17a42698681089a4d0435186d5220a4cfc02080e50586076406281d309764d849b483aca67f1a8c26986810daa44142f282670df2113499f84bca20b4ddc9a4844d220a12fa9a4c6f90dfe179422684b501ca0b0c9a480c921fe01f42445377889a12f425d82c30f1e0eca9bace5f1c1e182c73b53738f1e09ac9b185510b954dc60ec9104a38b039416191c511894dbe036806f06a94d169a28640a6b7019c9ad536d80ce01941ab536b89ce138c67053698d02134c351878906a24d9c9ac86d4a6cf43fc023826b086a190439483cb062a181a9b2c35502d60caa9b1c16506a94d86904854ea6bf1cdc3bf8883112d4d7637e87090a9d4d16226878f0f421c841a8935d21fe1d24303831526894d762e083aea6b701941aa535984ce11343b4878f0f1212fc1619343269243fc244829100fa19c4064933fa67e4d2e0368354a1ff10bc87f534984ce011c2269341080e100c03881650a9e1bcc384870509da4d249a583f109114d5e43d88c8a6ab19c415d83aca6a707cc1045351852a087a9a7cd89062237f29a6c35f06de0dc44aa534b8a7a19c425f829126854d2602385e30c0214f4338870b03ee12fc0439208a68f1dbc391872107e2121a9a2c767008e0f2c87f876f090d4d0e16180e505ed4d0601b803109114cfe2f387050826170425f81d30a9d4cf63c1933ba1b2175299cc16d02614cde1c69028a66b138c27f514fa29e0b62999c0e901594cc608e932f8fa21f6a996c6a90ce14cae03f8188a65302140c45327833a3c1a992c7ab0ba54c4e2ac931322b94c8e1289172a64315642e9531f8cea4bb298ec44908c94c668b99318a6371cbc3c0531990ba15b298bc8730ba54c56085814aa627174c426886ea6231b8c3248580a61f086c194530d83d6062c7db530b8d1a1dca984c72b0e154bee43588691036233497d530780ca04b2982c6a926071d1c206861aa6030e9c43152ff85f6227297ec65106b94bee1d087830dcb1e0432586e506b94be634d8782a5ef1c943b952f584ee0a8a979c27705b14bc613b8670a5df13942c152ed87aa17ca975c21b06554ba61a38758a5cf11248c052e5a2aa19c291dc72924754b8e3b691310f014b8622692898d524a2296fc7290bfd4b763268580a5b701f401352d98ab613f296bc16102914b5610d8600a30f461c19c52d38bba1cfc44e52d187320bfc0bf835d0ca2460286bc72721ad4b3e43d8758a59b1eec45a52cb8f6a1f228fcc0b50d3a47e28aec4e322b94b263879222a58f19bc15152c5826e1d042ac9170a587059c0a752c18fce21aa95fc0e909114af622685c8a577097411f52b980ce01ac0f452b780d20fba95ac06903dd) (q (ReplayFast.packedGroup 6 0x2d3aa4ac5e30bca09ac320806d06ad51862f185e928c1524e00d80a6a923266c3138998a91f17b46ea548d819a522e1d681da999f029c00d812a999b178c2f28ccf0c4e3332a44c6f90e0a17942f385510a9e129c20854879ce61d4c71a4e799d1e39e43a98e3aa90b02fc25f54838bca17a411e54818bc617a41328220a45319d41ea9228a8ff396427d8e78a8fb16642738582a8f70bd436b54798bc6179c28483f0a8ef17942f385310825475615682e691c71cfc1c5860f0456475246dc8df11c601c246bc8d711b601c2a3ac47528e710dc1f7547185e609ac369546f866a363a5fecb9506862ff2a2bc03328ad51b66fe8d89061e38daa35c05f00c207c2a34c16b0261519e1c4945aa8cb37bc2f68e2aa8c703b426f546184c608822dcc77b196616e2a2fcdcf1b8e0c3c6b8545d85da0eb26d2ce631cea14946d2545b871e2edaa2cc17918ad515e082807f227522e603380ef01d222e2a2ac06703e1514e2859338a8a31e7c8b5544f8e421de296ac72925a951362d7859d1895512e62485a318ad45be21a916e8f6f1edc2b454498caa197416c544783fa0c12a22c6890bfd510e081812aa2df097c8b749338ea617b44995441878a0fc22a0c5410a921c2aa1fc7d1023950f612e823ca877040c0b0814ca87307d410e52138e46484aa1bc0eb21f14dee273937aa86b1bf437a85ff078a1882a19c169025550c631192610c3550be30382650bfd50b634383e10c0d50ae34782a4a57f03c495f542989ba509e074848aa7bf157c39793df0ba5509607192588d8f1b1c35e8670a84703bc8f9542189ce1622967c38f10c60d1c96788c8a83f09ac0b78356a83b11342699288a8131e7ca04541b8bca1d1c98454198a3a120428d54178f961f928c2c55f23094c2627693088db7228c3ac46d98db6195436c5415872a4b8aa09c4e70e724a0a39ec5dd0e794fe63b6913323414fd6399855d0eda4fce92b8754a7e3103498292970aaa188c8d5825f27df008411c533b826e3e32981c165029d21de43b88b4a52f10343a3854aa3b71ce48ed50d5888e126a867c58b03d92366464887b0ea9235639390d489971e7c3b94465871e44da1f4c97d27ee1e7c4c3872f27f24fbc464887b07d207b49c78977219e25b21f4c97d0f3e261c39793f927de1dbc1f493f727e10fa64c393f90c4a11941f4867512fe180410d896d06be25c2232c97d12e6162c4bb897b0abe167494b931a87d318949fc872f050625f499d84c5099a131c26589750d461b5417982f527de232c46488c710f6450c9f983e912f248c44bd43e9906a1164312876111b2235c46a88db12f6163c22493f50b0a1b9c98189810c4e18b4349897f111617fc03d83cf07d21194038809702a646d29f9c72f27ee173c9f953efa7de1e0299dc6250e5e25f499d86910d261a644c0897528261e042d1930312f1504e4be88cd0f564fbc2ea533b8e5e25f49f7933b0ef950463aa925b0c19503e1818109065550362cf85d2a7e3232443d93f10ead502e23084c50da150263509168a80f4d5c89b540590fa219aa01c465106e21faa00c43b07e91eee17d87baa7f710ec1f753f792fa4fec9fb898290a70fe442953ff8f3e1dc29fbc71112fe4fdc4c393fd8f3e43ba9fdd3fb13094fde9fb8982a7f71c3c4c153f7a7ee25c29fcc38f12dd4fde1c4897b0e1e2614388897f0d0a1c4c4bb86dd0dbe1c342ce8781118e450c3bc93f58b02162c2248972a7e71d649f8c34712dd4fbe2ce897aa7db05949f5c26b06a9435e34790d6a7d31bf419253e784361a2414f487990f222929f2c17123f54f8e28a8322a7c30a9c151821104f6009a9efd0d90ef92cbe2d18b2ea5ab1a2496a53dd8e321db2443c88710160cfa0a1c0210036050c9b053db82124f0a9ecc30f04114f5e0a6810f821e043438553d580fa038487c80a726aa03249e9c44d0d624e729e8c8330f994f3e11b86ab05a94f3628593c2a7974ef43d353c989f64f1e07c8120a78b19543318488890b12142398670a78705a409648258fde20929e0c60b045d4efe3448600a77b1f643f88139045a066c15480c8a777008400e818ea77311049dbc6410c0e19f432053b58e52181a9d9c8330fc54ec608b830f09f614741948b808ffb1a9c3ce42e78f661ff417353af87260e141c58bc0a75b01bc035857ca75704e4005822ca75305bc0f84f638d5a3d8a9d3c6ed0df6146a9d2c17127364e8e03481f0a7431abc1d4879aa73f173c83b539d8d1e4bc29cdc1710af94e6603681f0a72f05cc1aa539581d247ca9c9c50b0afd4e4632d866f053d4e3e34687250ef111f6236847d0ce14e3603f818ea7171f4c3e4538982221c2a9c3c0f9023d17de18c812a864309940108109064217dc110447784b208e2165d023270e406c23b902105961064284857ea70b04740028096a70718543204b3d820a04b259ac0fb0326047a2facb3d0b662cd2165c2cb204211de214901f085a11da286c07f014d0b2e165850d203e108c80d85f50ae9143628682cb0ae9445e19a81f3046128de03a80b901321ad63df87c68a1b4e0c81384270bea406a23bd383204d11a608e932f02750b2e03284190ae60b2c9c284df203e1074211901d20360f141f642cba70e406c165901f08ea408a165c2cb089a4e1c80d857302da3d140b9900b02ce3e1402c806100d6) (ReplayFast.packedGroup 6 0x49660e69258a9bb01d422e809aa8f71a0ca3d54db81c243e2a6cc4ed0aa9535e01880e900e1129625284ad0ce10f5e20d83c107f60f5c411882aa9ab1ab43ce52158b7e485225bc4b1096e19c215ec2bd058e19c2a69c5250275534607d830f0239533e0f987f90fde0824170822c84631fe411854cd804a0882991c02d02b200ec2169322a3ff12cc8ff538182da4e02a65c171256a4e6aa64c24503e60832a61c26b04c61802a60d32f023d15ee03280690af552f604382bd019952a621784b524d15246017842522e551ae03c80b6a7270c7c28b9468a5a71c943908220a39f0a7c15280eb014d46d62928da6a087021489d4d798cd2410a64acc951bde0c446bc5153a1961e02821c2a5265a0a8a6bac50b164120a63e7882907f934ae186815b0239341e0aa8ba181f204e2453d1b51cae108c738474fa982473c6fe44f986224d4a1e1d1730faa047a11dc0e100fa0322091c03500620a9208cc6690e0e178c2f486f105460a7ca2b94a8813b178c2f28d072986454c091868d0de202743bc94c30cd21c1c68391b3064e4cb415280eb23e6373c6b8815b28be371c2f385e30476375469585e505063794453939328d6410c21381750e9e17b422c858b2922083c5d08b81172235d42ba857f0fd2046427c83c30a3e059c3ec85871b1e04f4432832f25a54cb62f185e926594e4e38386f1064e373c6f28dab1ae206541869490a36705b49c94d078bce178c34686f10ef2027411d81230cd21c1c2f4806900da01bc68391b305460a7c053822100364e0419351b3887a10cc220841900de01b403485e30bd20a0c68e8dcf1baa37946ec8dd704ae00fc8219351297a34d428580dd08ba2c840968d8f020a055c6d581972191410e6e786690e0e1bc415283251b8e1434a29830b1b5635c40ca94909a0f027421e84330882106403785e70bc61a3437887790476048c33387070bd211642448d07064e088468e8dd51bae517c6e383c11bca35d614188a70bda083c41283d89a3b01b49d14d078bce178c34686f10ef2027411d8667087a1224220806f0246197c38385e928a60c949a886d499df037c06b8d64847710e488c409d82461a3437887790df21c142f185e50bd2179c141823b1aea4464034806d00de106421b843b085e410c44991b307e6116424081f11b9e376c6f28dc91bae02743a9860b164233bc68e85510ab2341a8d9c5e70bc64464217843b00de01b403487070bca17a4378851503e20c9c6e78ddb1bca37246eb8221192a1d4c3058ba6a087179c2f1868d0de21de411d911900da01a4091904303e2373a88cd1b307dd410e34686f10ef2048c11d8d750cd21c1c2f185e922320a94821826129530c9c11050438bc6179c28a83f100d2410a88cc68d0de21de4091823b1aea03ac2409119208701b40f883b71ba135d633487070bc617a42f386f105460a7c24094b722320c9c037822096430584081812c8477048c34686f10ee61c14334823b0a3a35d46e794a90d960bcc36782ed164135d6a638169224e0a8a5a8c0ef15ef05a40f848b983860b7211dd4c302461a3437887730e0e178c2f285e90d960bcc36782f505da08ec59081f102c605a41938221117238c47158d791c6e37bc27d946506222e0245cc7070de20c9c2f18c95117237dc73b8e511c1e36842f6833516a122e645c8af716a6381c19a8d9891731d4c45c855f1c26369c19a8b48992b0c341858d7295ef17945c28b53174e2bdc27d822b1ae92c862f485e50476199c2f18dcf1bb637546f28dd9208637240af802f04ae1d4c01e946b26a2088469a8489060e037422e9173192a2c84407822b069951ae6e787070bc61bc46e38325061651aaa61c1230d1a19a415194c32972531e0b494c581d207c2a61c68d0cd20a7c09186f10e0e178c2f483270442019c03581f12973373ca54c3bd1b95048e091934b8bca178c135934b0c81048e34686690bca17a4a54812287d311ec05341238d1a19a437887790ee652e4091865f1b92530c367847b01da0a7c6e5850d014e518418d8dab00fa35c46ab82d7032a0ab41f48982a9871a3437881230cbe1c1c36a8267052a4d92a48c5e30bca52444ce5365a6ca0d42a60c251049637aaa5fc02f005a37c28dac42b084e393a8ccc1f32331048e34686f10ee619a4a5c8667054a0a8ca30831b0d9e048c24494bc824717a43468669054a098c2f286f10ef21dcca5c82a305da08eca3083070d9e0c6c2f185e70506048c22c858b07e2106421c809d9bca34d46b88dd91b92376c014819901ba027401e824b02ba46d2091c5e30bce44641f98419087213dc6f28d351ae237646e48ddb0052066406e803d0496057409187b0a70b1f449c241238fa2048aa5ec5e30bca379469a8d711bb237540cc845d13ba52ee4ed862713b152e60b781f101de03a415154b78a2a12041f94ccd999a3342a5ac02b005e35f2a59c01500ae029aa58c31b28c152be0b594ad84ce0d52a55c07d019952a688a823ca8ef10cca3b54a79bb637842e78dd8a94b1f7c09d4d7f9afe14946b754a380da01bc1ab44c989921edaa50c163293f06f40f3549d93fa33740bd8c42991305a40984c87991632243138c86a93704ec8dd8568a9330414097546b8bda2e8aa21c161288522e62f185e50bd251ac45c81f100da01ac0b482210c8251b471b9497868e)))) (q (q (ReplayFast.packedGroup 6 0x19c2afac0eb015957ce1e383f2abdf57bc1ba8371157d57c67d481971d6157be4d0836f12d518163008605085e0f1434383ecabdb1ccc2ad87589ebb3d747e481931da9579eaf38ba90686305a205c0470816009aaf5c0ed2ab542ee1fc90baa3bb13948ee525d8cca19a4337925c8297059c0a555e9811a01fc24555e786960d1c5ab55e58546540497955e3a862198c1e655e1808601040f155df80ca0332aeec2590c2e1802aedc0230acd57663b184e51135575e303942f0439476e34086a3089a47c425d94db288212228b2c6b122c920768ed84e70b5e207446355d580fe02aaae9c36106c6256aae8c6830dad4fa637693e8a51709e494555cf8c4a0d043ab4bedab9e0e241c18becab9f311c1c78bb0ab9b02fc2604c8b8206052a572d303029e0584193409593fa322c04a8ae4ab97189416f86d8ab9319cc38b85f0ab631cd4ad84063806a018c019806106aa0c8a958c44925624a4aae3d365064956ce01380472b65571610882008f5f16dc0bc87aeab8719fc44495c18dda1dca8c3c22b230e56fe313860eab7b09dc3418670ab77007413c91ceab2b0d1439a8756a2eb17948ba50e58b82439286dc5dd21b50d4e3b08352a99f093ca67485982ba216202ac41b00a920460ab88108233195c08c52cf8e5e4b3a9a3c68b268d4a6e2d1929a8797011c1e544cf8852133aa9cc42d2b294a7638c929ca9c70364a9c544d80f2538aa25d44d2895050e0308142a5af040c96b53b984d64ee22fec65d0bf949362cc924ca3231c6c8c855b38d4e56caad4c1592b514676021919ca9a3056ca6854e581b25392a6fc42729bd534e0ac94d2a9bb0364a6e55b9837207a227cc24509f151c63419470946f035451b53c982b24f229e0c24b27814f6612793d8ab6f16ac980524f8e62493a8fcc5a923f155263a19548904b059c412552984ca54a2ad0c4352b41565e1329596aab31144aac4013824e004aa73c43b29cd548612f9520a6a709149a94d798cae35e239ec6950e794d461309350a6e703649b9534981be4d2244cc155113122563a288949127096c44948898d422222440c0331101536e03e94daab6b05a459e54bd81ca52f2a20c42f288152ae07094aaa8f310e4a3c47fd8e861ff2951c7292545433e34590cea4d310bc93444a38862128a895c1f5225544a62179128a23b00d488e55b38e8650c21a9c5dd06a61dfaabec3032af956c61a38756a5eb0bb497a43e78c7a0f9aad7c9f706c630faad6c5b30b0956ae2c290e70f0955262e187fc831b099c0c6485d84c20872412c53b029915ae44d880306710c7e0b58131063e53ca2b3c3ed2a920fc2028c56700a215aa1edc0ed0159082e21385ed014e43e422c828307b62094105482f905e217220ac431094e1052a94c43b2a5156a629280ff0279569e01d81590f694b7e10e92df043d082e12585ed03e6082aad2c0e5019a52f404455a38b821532ad0c6190821567e24b81ab0179567607384ab2b37073c91955998d461b5432d84beab2f17e411044cf8b9e125c267559584ae564e0af87b4ab231a0c36a558f81d6556aac6c83f099d562e07881f0ab1303b423d850cab0f0b3433855858caa199414f558381e247ca297c52f0ae9560607380cc811702340458670aaff023422b553581da54d28a6d14d047955f61808026aaf7009410f447783ea11daabcc4ab2aef039c26f55758d4611343408670aae719dc2248460a33b058c8ce55718e8a472aab7c6af07521e5aab6c30106064552ab5c681089a47c4ab4c2bd01ca2312ab3c44708c155962188410a6cf05a40f342db80d24d9a169c2db0cca0b4aa27c685289d558e1098200aac322f443e85f2aabf179c2f183f0aabb03a4aadc07f21f15566050955784f6023aaaac69f0c352e8607c8ba0a9ff108c1e0849129fd4e1e0aa9386aaa704b4a0d812aaaa30fb4a8883c70975553e33e8600aa9b1d4c1878b8a90230d344088138a713044c9c4554b80ea552a46ac68711a951560359454aa97035404c55498d0e1802aa3c2930ce15516006820aaa8707cc116554188fa029aa9fc51f0af954f62198070a9cb01e4a72553b81c653daa9cc1a329c954de0df81e890b3047c42c856caa6b11e405343e981da0fa2a99c49701710a9e0b8857e853b0a7432e82a6a6e311042bf40138036005c009802126e154c609e93b307fd54be1838120aa5b05c4a6b552b860e0d42a94c5f90c81549e304823caa4b19f42ff5523803643e2a90c6190479542e0c9950aaa3f10ec1f8551d886a104aa8dc4410af9546610e94450441545e24080a6aa2b03a4053543fa87e20aaa89c0e921f154461e2842f07d9543e23c84deaa1b10e42bb550b80ee0262a84c7450b7e5352a83c26b00e1530607181ee902320443f04ba182aa53045d0550581aa117424b8a36a62b06cc98a550380ea035405c550180fa038405354ff8a4e0fea487c911121e01c2a7ec43d0af953ee03f88a8a9f304149c054f78026005c03854f583f20c12008c011002a01c2a79c10902590c7618e83150e154e163df9384a9e313b42bf54ef878e0fba02ac03f07820152a76c26b0c8153ae089818ea9d302040418670a9cf17e41f75439856602da12cc2592871539624980b8a9c7067415680b6a9c306749b443c38056057421483c286d3271c4cc8369144d537e1e0860b07f9) (ReplayFast.packedGroup 6 0x291627b851f0ab615d48474883948a1c4cb428bb71106312ca25855b259d220eb428c57138a13945228bb7071e5ae434587670e5e1d84389837515aa027444187812c62232446382f925bb22748a192dc9107165c2d98c31089a1a8c269941d27a6220ab18c4e5068e0e3c39787130f022324463884910f6450cb1895b123ca318c3128c31249e4c1463248838976319458a83f70efe1a4c1158882adb71a8c26986d4ad0b291438996db2d0a591c1b18a050ab616bc967568585fe0e24b2383632c4228743a396850ad6176cb318a1a8ad713941a3872f0ec21c4caec856b114a089c92095b0adb70d8c4d756b9ad725b66b5a8c68ad730d94b5c564786c6283a522ca451983330463551538e5e591ca259153114522462d7929511215b5e06391f0adab1a6c89b565d89a65974b0856d397120d7c62556cb8d365b2ab68c9c52d9f0d7c4cb56c5ad8e0e54535488391061842b10c77f2c42231a660c363144532d6b628cc10b7a16dc65a4cc19a2216d466056cd83c6077c04280ccad971a6459356c986ca0d7c5ce56c787120e1c55056c595422a542d98a7cad871a94ade56b7887215fab59d4ab03b92bb61b2836115d906460458190ad171c843034d1b9a3631a2b44c5c30f313f065b092ff176d2916b5984f71f825a24b458351292e29142ba96c31895291644a8a4506e2251ab45c4f72d1622542ba8351292e5adcb61c55b211d5b061af96c0ad6f0d8c502568b86c6251ab44d6b72d661a04b6196b72d661a0497b96b8a48318948e44fc19f825a2462b819b03d613dc2ba8c4b138a062c2ad9240ad133f040cd96b72d661a0427b968903165a2c0bf92f7033607ac1a894971f555a2e0cd818b03d613dc2ba8a0f19f205dc2ad8fb09f835adcb5986811f825a2cb61d2f718d15b061b18996ad772e3c1b88a0e9f835accab88381242a066c389818b03d65aec50789af13d213940bf873505fe193c7e056bb82ee3edab5bc76b2d6613dcb5d859106ca5b0468d8351292e424a68dd6b709ca346ab60c89506f2251a68dc76b1896156c68d837715a95afe0f59048ad7b0de41b98996ad775acc0cd81eb09ee1dac2c89048ad675acc3cf8c692d730d8c510565b89a6596ab44ca210b225a22b5bc379141d5ad61bc89c4ad670de4b5656b18b7e5072b57c6370da9591e625964716c1584634084d32c21459e35085c509a6459a9bbc71326ee4ba2b56c79f14425aae1b289c4ad53134cb53c44d09115a9692b92e89a37346c6028365176d346e38992e9114a211c3d484fd079e4a8cb528365268a176c68d56a598d24a4c6314c9189ca450c3d495fd0b0e4a7c64856a383b61e3c0ee56a18b3643a68749666a66303e40aa9330ad3f0f84951569d87525a6e2e294d4ac5f022cb17569983323a92b4bd35b27515a562059430ad2712141515691868e2edab47c59f24555a368f9817100d215fab45cb6106e22712b44c19b02ee07ac0c58fb2ad0f43a4977568586c60d844b05683882215323ddc7bb25d15a060b881ee8f77228c39a87baacff223c0c0818323354d163b282ff0e6a4d14974567d8d4e186a8eec59f281a05fc8ee8870a5e31a3404e92f0acf71314260519b89ca1c4c1c182ff0e6a4ba445288a3108e5764400964309fe177c2f08339067600f48cd5679ac7a04ea8cdc7a302aa466aa51c7450d5e528ab3bc5c30f3959d62e287fcace722ac3aa5671a24215d2a51c5c3294558ae272962aacdf0e341df566da81a2932b35c5970b0159a63a2854aa92f0d2ca4b56678b364792b32c6af29470ea43ce52e98e6a4ba28c8c4e523214946a5192509e0b3c141c6878f2015586e271961aaca3594427e563184364ed4b1892ea8e97212438c875f0bb645241ea889d0e9613f2b31c63725a9598614a8322acb711343518681097647c4a20965b0911597e1b9837913415976a6d84bcacb7028405180c8acb353a40555625916a458cafe84e51176212445e88352c4a4c722ffd5110bfd595e8999292acab05fc0bb8a1887b317b41ec565383263aeab28c625079e17fab27c5ad23c9593634e888aac9701140238622ac9319bc15047f7845a1fdc3ef5647869657b2b22c3bb20454cc69988138ac8700ac01785009f8305fc7e05641821204ba8ebc023004a475ab1fc11709fd58f63d287deac771a7cac85639a6b60292b1bd35b014d43f638990fcabdb1c4caf652d989c64b62b10c7132c4158d600d812cac6706dc0f35631879e045c28050fd8e6643f2b17d389031d4de61af9378ac5b05ec54e562b8c9e57f2b14d12b053d589e31295b0ac4b064c280562387521ff2b10c5dd0e625762ae2c3012b89587e1c18385160d587635387430c39586e2ad84fe903709b4445464f8eca2194435889d1036193c1ae561986c6285aae2c2792b8957de2f18689254657dc1f6561782ee05fc50b5615844e1872b09c36306c225a2987c729261d0fb695192d508760fb2b08c44d091506469c48190a5d71ca4975560f8772408a97fc73525fd58363a391c8ac1701ac03282f6ac133d4c7df81931d91581e33d888aac0b08441525603878e115a782d0151f0606ac782560182d62cf2affc1951f553f0627285b5089616227aac06726c5120e7aa8fc103263b2a238c471090619c2189c203062557f627284490b0d57eea7480a6abf3200445155f7878e)) (q (ReplayFast.packedGroup 6 0x573cb7148dd918e450c11486df0e2a436c1b189972c4e2632114d0db06c65b3c1cd88c7102a0d8c17f8735119220141a3833b10f64ba40ac95b10c4a0ce4113833f22861d942ce92d10aba4d14325835f132613a4275818311ba583409d82291335436e1b1835f1329184e1b29613119221ec402839b05fe1cd41a38339044e184c86d8363068e289c4ff8711249e57b4ad88a2d14164d7e312960ca1b7184cb8288c910f64b5431283632b621c4c4ff4613ac262324402839b05fe1cd41a38339044e58643098363144e1c4443d95b10c4a0d1c39a82ff0eca289c2ed924f113a5be42738a0a8c27586417f8735073623244028347067604ccb8288c7228621ec96a862506c656c43ad86df0aae184c505852526be18dc5164613a1ae277c22488f9254600dc96a862507c61a2410d85e30e5613b4b35923b27d21c0cabe90db0aa209ec516861329d20a92b35c4ed29864d9437e966b0a9d5c161b1835f133d5c0e1e283eea5fb20548a192fc99a7334c09b8a88ae031f4c9c356ff8e26157c97448b9838a22e2b7ec6a309795bee36f91bcadf3583451656f78c4a460ab7ac683053d5bce2d1927eade3169c87150d5898e4352266c4cd0ba95abe34f96aeac7b04ec114c2292c79422645288a30f52432c84452e58d464b92b77c59d25c5526e0ac949a867f00f401d833eadbb1cac28c851b07ca5b7297ed2fd0b114cfea74933eaddb176c33a96e6add708a43d156e98e6a1c4cb7056e78eca1a6c13a888aadcb170494b55958e2a5652addc2112b755b8ea2793e384364f8c95156e185fe1d942ce84e526895a163b39684adbf1a642d393deab570eb40f055a38952568a325c35d0c961944ad545ff8d3e17fab6ec12900e15b6638886750be15b4e34692f6ada30d1c19d56c984ee1a9417682d4ad8f257cb13c59d237932762d1859d1992336c64e962726095b162af8180a1a7169c86956bd881a1552b5dc27705ad5ab6a8082d6852f0a3c14b86708c73065c76044058c721d1c34f84050c3508063848200ad0b1ac4978567984364a8c240829cac9b05ec54a5607832a581ab15c69f0e8e18dc30d5625a2624a4ab10c10d02a1585635387432c29586e34f8cf8ac0f1c4cb0d5329839e4ca2afbd14309ca161c32695d8a59b176c9669292abbb101c1e655bd808601040ed55518dda57722ffc67d0c6e17fa30fc3a52da917fe2ff861ea8b7043c0a85403828a4dc29ffc2d304be49129acc27727cd4d168c692111192191c44e52dd8eca09cc939c4472c0d48f6389923c9143097c11f48178ca2193440b88a08c9f0e6417f817f0c9d49c6045818ea4231d8c3be88c925ba231a8edc4d323b5466e03f9514a2a7112cb26513f8cca0a8a844d3590ed916f634c85bd0ef93f069829271252d3a0e34182a29c6716bc5474cf98e66156c271885110f614a493990fc9923038c0654c8b8de2178c88e832498c70d945104b9b8e4218025b9c3db2bea1b5a5a7c7450e15275e86e80b8923b19fc9ff491bad8e5b146354883886e12ea40dc6a10f3917860b08c8a8ad70cec099854e8ac30e4cb6a43ed8d260d4a1eec67f0ef106060c089d728b606042b58ad50ac2220c6108c5713ae1c4c1ee8b6122a60d2c1f6869b0d261a6458a8c6518623a0c982863718c50fb661084e50e5e1d8438991370bbe23242d9887b18621d5c312930518ca17747e043dd8d1a1d9c4418c210e5e1c4c27b87250ee60f74348869b162a09dc74195f718c50f7661084490ec213dc89b85df1196165c2d98c310d46178463183ed25464b541ee86c92aa1178641a887d0bb619d440d92108bbf44fc866456b830215ac1b78b608ad738cc2b0d6d90303275c6488b7321121124272835f07121cbc3898e33123a246c5a7949705fe5884b158b9b030606042b08647268a15ac2ad87472da5158617f84e519f20e2439787610e2644dc40e88c92336201444e85610676177c2f09678a80318dc98252ed881a4c1436484c0a4bf031c1695089910613dc1af8b8f0e4a19fc5ce4e838cea0f5433f87670d4a0bb49788277088a4e4415182030122500c9764b7391060d7c5b987250cfe1de427b858e99f305fc2db92fb0b0532464eb888309ee163467c871311061cbc3bd87a11d0e0e2474187612d922bb41b28c91226e1a4434d95bd1675324627288c9118e22741ad8c9099f30d9468745bb8b7633e24ebc9d7198138ce33f888309ee1c945cec58f0ef1275e5ce879f13ae220c27b86a10cfe502c5b0834b06a2163c33f8c2109ee497ca008c6307aa42225ccc58f24bd275e5ce879f0eca220c38984f70cfe502c1a894972c4a1394b42925f0ee21bb4a28859713ae300c8668e331731275e441836313ad5a1627b88830b1d589627b88830cfe5aeca05c7252449300e33a83d508921a8433f94510b2e4334433887d106a502c8a44b9990ca300c97f8b98a80350041fa84370da1502e312940aac3f21a48664d1b87aa58925cecb9d18d60d946904b9d9a362e72ab8c267255d346e9be84f711061634b5686a115da1da427b95bd2ae20eac44a85751a36430c1b2855b19fd55c6ab890ad1a360d94b0f55bd9d0a56f4176939120f6085c1de9093255e41229bec37906c631a2576caed26f9579613b868305da5792441c8832d0a0dc4b685685910658c6b608b60973b5af45ce83711441) (q (ReplayFast.packedGroup 6 0x31d22efc73b0b3a177a232c73b08c9249e9518b64855f190c4938b190d361a7463b8c330b861d14a84945118e631945dd838118ea1cd438783470eda22ec460880510f61eb4b7f92e91882155c276854f02660cf415783beac7b16742c290e710c5249ea518c770d3230cc2e080c723e2308ca518c7717761cec1c78c5b0a3e31942ce8781118e450c8de86df0dd213ac4938c72925305e44e44927a636233c3d688cd0f56232443d88050e5e24a4493819b17760d1c96795b106720cec2b28563049604ec3ef91730baa037c1df56198d261a64619869b163216743bd96192522308ab0cc51f0d22192422684d32c320fdc9bd8a11109d586625d84bd018e172aafcd5f9175d584e36a86d90cfe1e8215cc25b03f60ae411c55f9a60a2ecaafbc395139d46661229198a7571f743fa93aaabdb01d405b55d9887200dc02080e50319573e83c8f5909f641caa71c169221546fe29b84c0a2db192c4e747ef917621ec3f750db86e228d24c3c44d09a6121a3bfc5990ab61dfa47dc01b0fcb019409546eb8ec648c427386ea8f4b1aeca7441858f4a1f940c248af8b62487244ec4d30d4645b2405c3c908ad202627385ad23411ee6ae491bf2525192e0c1861f0c96060cacf464ba9c6060c3dc871106c64de43258a288f731a34a7183470706060c17f87650e6a0d8c9bc90cf1446278450c864b1452176c33a88090672089cae1898704ea202c8c387b9145d202e2ed83470e6a21ec44e95b1249e139c3128a2f2c1a2832404c8fb11fa0d1c40188091016450c3d588af2462493c5068a2f21b627cc2cd90e28f73112447d88fd10ca48c450687b90d3a436c4f955c38d4a09dc17696ad0545567e1b1836112d5538e0c185f306c62802445c449111552462ae92e8a89b44d412c861c99171c1c64543d9884e0f62a09c3652c25133e06c84cea7970364acf53b180f2538a9acc0d728994d162ce9412828701640a153258cfa5aba98fc71b263d4bc63a29688a5db1c6491152d18d025aa293bc76725e1452638d9148a4b71e7cae1523da20601c402084c0a31b00f49e550ed86824ec2184c715061121b6313886d249d339e34086d299b71a340f64cd98c6e488266bc65522d133263769450993b10f426f4b378e8659f2575c4d3097528761c0835c8f331e5488487988c0b11dc3024a1b8e864a1cb3e859724ed28468a1888e91bb237494949fb87aa265a4fcc06509bd21e6313923d10f2460a46ec62711b9276606390ec932f131cab348f18cfe1a943b3809d271e0bb413b969291bb495c8c14877a52621dcadf48d3a4b6460a309d651230517ce2f986130f3e19fc3b986ed28a2165c0c0855f2dfe1dfe99288ac88d303e4234461383020d8c3098183143117ce0c086130be5187e1b183651469184eb7f88a5102a450c2af83470e261cd417f92d12bb257dc326967e830723743098183231a0e6c39a91370d22187c3bf82ff03025ba42d585a311a619fc1a3835f2dfe228c40083610672089c4cb89d911e21dca4edc7472d79276637687250c4610345c34997966e2a5c57580c704ee0bb416b48dd91a60e6c39a8183226e1a64348877f231a0bfc1a388dd132e339466b85af199650043a3840d260a338c31186250e22089c4a295b0932f1cd42ce85a319b63324a008747081a33643118711044e32744a2d5f90671237639a839b030646343bf861f0c26234c2cb87230cfe1dcc47896470b5e16dc4a2836312fa251c46e8a04928b060c8c6873507361dfc30f88d30c261c8c33f877311e20d8c50e48f18b2e16ac2ce85a306c6284c4a2897b1406237606392ec91a7060c8c6839b0e6a44dc34c88d306c627a2469c59d06c6279a436c8792db1184e0c1918d0be61674b5c45f386ca5862114cce70b3a337a0c1c8c910f61fbc46383610452184c8a181830dbe0d8c4ad8961219e5b1c4ab418386c60bfc39a839b119220141a3833b10f64ba40ac95b10c4a0ce411388c7102a0d841148613067e450c469895b12c2433c2ae895712be257496896270b3a11242c2960d09d613a40c1963d12c908a6309868d0be608a438687110e261c543b9886d11ba0d8c4fc48dd9196221496a83630c4a18dc36589fb26b2183c9fb486d86c62642114c8c910f608a43f7d6ff030108a6464887b2b62189411492d5100a0e6c17f8735068e0ce411385f30fde0d8c4fb47efab62189497483470aba0d8c4fc89f5249e58344fd463586c60d7c4c845f38c261a3446391431196221486787230ee623742f986df0e220d8c31a864b13b2589c50d464b8d1a1c8c3b981ed04364b5495196e30d964d6c9f3829d04f6545a31aca1125aa189431b86cb14264d64307897a8be72324402839b05fe1cd41a38339044e0a0c30990cf11ba0c1c43d87652b62265c31295cf06c617cc50d85db249e227450e84e72c1a28122f9c39b118e20541b182ff0e6a23244028347067621ec97481592b6210b419c824b0c4a089c19f88cd0f56450c465887d0eca1674968855d268a192c27484eb030604ec3f087db0fbe1fbc43693530c6a493c2f989db2c1a274a2f9c6750be61334a484635849623c4b758634ab9f0bfc39a839b119220141a3887b0672089cb2395b10c4a4ba41a3855d06c6280c508960d249e284a86dc6a30ece1d1ca0d9305081a188c180956d0c765a1411c4997a5aa) (ReplayFast.packedGroup 6 0x272694087288c871ca43978c5b0e1a19cca0a45bd95061ca42de9301119221ecb7f8a830e5216f498088c70f52060c62d87250e564a4c62245bd98b62a0c2de96250c861cac3928bea8c871ca4397855f13922a0a2dec7290e5e45ec3be87810b7a190c34883a10e521cac3768cfd176232fc45d93dc99fb1c945df4cbf855e21ec67c91830c4a57e2541c7290e5e316c392872b0e1a32fc1c792cf0abe2a2433996ef150532fe65f87290e3229463958a50997f1c9452f4729997e500c1b6872894ef0e3c431472994ee500c394872b18862ef439d927918b932fe3958a770e52272c38689fd142a4c844da4ca18b82451a64cc39325f12a7e1b289ca952319cc9ee4729a8061cac3948cf518b619cc9ee872915223264340872b19ea29dc39288b522c62a7c1e78d172cce3314269844d2ca12c162ac9334953f1ca4386872b19ea29dca0188bd10fa316c33985ef0c4a22d48b18a9119321c943d0889d198a599c68b4a918e561ca467a8c5b14ee500c386928f1a2d2a1e582839b163529fe075850c94ef29dc63344b18cde12c416e4729a8060d9462e8a770e52316ca0186730e561c34621924918cd29de1b294028e53328453f8cfd0e56500c62d87290e1a32fc54f8a87251e29dc8ed85bf15214a3e94988bb109222f441a84e507aa4a84ab985cf09f932fea01872b251e500c1b284e50e56500c62d86ed19424a4c45d8849117a22142e2969b14fe1c343798b1b18ce2ef49268c51228e0abc34b873f045618441fb96690aaa155c0e984fd23e20f546124ca1a8060d9461a4a7f99fa1caca0186ed194257f465f8a7f2946493465755fd8dda33f4a01969d06ca29ba548d24d15213286543969d194133f6a0183650e56310c67e819b28061ca439586f10dde57f46338c350b3e16fc9508c252aea476c16691f0abfb542461a4cfdac32591c2728cfd280657f462d5647ac32500c633924d18a1586667e872b2806316c66884e7188657f60bf96570b0533f62cf85b119f9541eb339405a2c621bca0651dbacb6476aa01c72518f20d8c51853f189c64fc2280c4e507aa14029f8c55909f94c8639d96e0a58b167c96252998b62470a947c3651885454e3af85db22a622f4949528989ca19cc9fc524989ca4922886c5c5221949262cd93f89f831c343798fc0a43b4c143649288a28f4c14b72940313b544ce35493f0a11357f489992ec9a4b101c2aa4ced8b562722639d6ff071e422262dc72918b60d941bc89c698df582c8c44c5b8e521c94692872b18b633b2632c6990b661df262dcc0b0be631ba1d3c3a7177929b64e185f3135927261ca929892534334a02931e855f451c4948c41055e29b46328c730abe316c272922b1391451e1578a6d18ca167c62d47198e32157c397927ca26f0eaca844c778d5a12ea636c4330825313e2d29320984716a487149299252316a5ddd2c90aba2102494cc65125231dc6398bbb184611241578a6d0b3e0e5498d8c6d118d30ce438886f2286432cb1386e30f0124a66398c331776308c2248c65055e29b42cf892910d222fc964879f18e930ce6328bbb18460abc536859f18e644dc61992152522313a89bc2af14da31945dd8c230892167c26385d510e231b68a18929925216125ddc2af14da27240bc818b03d63ecc2c5837918e92c6621f95068eaf0d2c38a8756855f0abc632476d8ba20fdcb3d42af855e313c639855d0eda316c2cc928e948b1574868476d9632432c611876d055e313c52287230b16247463b8c730b461ce45dd4a4598822c6486582af189e31cc2ba8733148a31dc2d18bbb8efa586462d4a4598e60abc62785590eda1e7c5dd8347148a4d6c9d4904496330abc6278b190aba31ca58cc76d18462c642c5872318da247463b4c6d855e313c2d18b6590de174a58cc2af189e31042ac886f055e313c2e9859918b51db663a8bbb18e61c3c63282af189e157497488a50f521db4639870f18ca0abc627855d25d222948a18645111e316a56cc5ad24392076225869910390abe1578c64893f1cbc3be42af893e31d42ef82af18ed177e2e19408855f127c63a85df0b4e0abc639872f0efa231c8a18c5b2cce310456c90cf18452b662d3872f0efa249e46687ab2de1127e6398ad918ee177c2d382af093e4f7c620449f95b231dc15785df0b4e1cbc3be88c70f52127c4938c2295b3127c61185df0b861d14639881b0e1e0e045dd83470e6a316c2cd9249188213b42b58927a5260ddc636837315b20fac493456b8e6a0d1c45d88b5100a21ec8b192e92342155c374856a893f177c1578447098e2d9463b85c30e8a528c58c8c7310361c3c9648381177622f445d88c1068e1cd441d880510f61eb43ac96ff0aae310427696690a9e0fdc099849f067a0ab41df4b658bbe451c62d45df8bbe2d9463a45df8bbe2eec61985c1055e502463b873b0d460e3c89b88c9118e233446791430f561eb462d8bbb10f631942ce838f18e60d1c33f85d5077e131416f90cf0daa308c31296270dbe56c22efc5df18b549e62ce9278a6ef0bec38f889a8bbf31042728bbb1866170415785df089a3194b238c770e8a5144269868118e6157c9bb83cf2ca31644243564798ca2eec39d838f226e232443d96ff18e52d961bc89c88bbf31046118c65177630cc2e082af0bbe31dc63996ff10f61d14a2888bb25da))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac3948a91117621ecb62870d25d22eca19ec33d1795204e498856b0e52204c4fd8aff0be62c4a4fdcc5b0ad61ca40c08a91116a458c45d887b0b0e1cac3799667230a165c2cf89fb15f62c0c6508a3893f715ac39487350be62f8c157481398b615ac3948181152222d48b188bb10f6161c080870d294624d49479667230a165c2cf8813126e1cd42f982af1f82299249bca4f2d62296a49ac56b0e52060462d8a91117621ecb7f8365176924c62b587290e4a24c458385f3163924c62b581010e521c940c096c5125a528c4988bbf14be47745ff49318202528c394856b2d8a0604392870d0be64ba453888ad0f56503462f492d97ee17cc62945ef87a618bc2f74813867a29d22b5c92d18b61ca44988937252622ec43d881302021cac38686f30dda24d45d895b125d2189c2ae8c4118763284aa485c318560e042cd856a926324b43958930902724b4395881312630d9461f4813925a1cac409836514cd204e4968c5b0e5224dc94988bf0f5622d48b188bb10f61cac2cf83651026503461d855713f630ac22589310b0927ee39581010e52316c38686f30b7e4a5c15786272b622ec249bc72b187a24d61b2892c8b13139c0bf8588926305e44df492d8e4a1cac622836313fd237639983f90d2a33c2409d293117e1eac2cf927e845341243c7904682030404395822914021c941bc8cf68e971ccc89e47198d3e50c2371c4350821183634b860c8c631a0c97a45d9a1fa4aac62745878e622372280d14910fa22ac2af91830dc648a2140c1f70501125633991c125250a163d086d682031ca4b62828518b619cc9ee8101117a21f438688bb109221ec3ae95c90eaa1b8c27f82030682045c191428584521c943948c190be631f2080c2290e561c341838c5b0e5227ec38c85d9126a0cf40808285092a4ac42cd8ce8892b1c341838c5b0e5208a44fd87190e56176449a833d0202311c0bd8a00850b316c2ec870d0e561ca411489fb0e3224d419e9293116a458c1838101089218943af8ca5260a3354399936b259a161c1ad8c46820319cc3af86310c5e18942ed84e507aa4bb45419089117a22ec45a8d1b10fa20d44249163263e1d2cab9931d0a0213f4b2190cd0202037403b815d1026047449887d5260a1f0c4968097092a0a1493949358c62189c3178307192e24dc49a8cf310270f54272867325da422445e88bb1a3621f441a88490e9655cc98e850109fa040406e815d24191c6662d87290c4e08a468a87190bb20cf44fd862504521ca462d8813260a2a0c67d48138e3227ec2ec833d0452204c65e471984521cac67045d998b627ec33987290c4e189411487250e561c646708d150d3e4f7445f87ab0f42176238cc72b18b61ca4114862513f6298c3138cf30d3e2934340889d0da233a465284c50b361c642ea4a6398b627ec39486270452298c351869f0d4a330c59f867322a609d41574a638e5218944fd8c5b252622fc3d585d9149b1c943d045d98d021b440c096c5098a1762377c6810de21bbc269957525a21b540fd94e905220a0250eca9124ae5bfa4fdc7250f421ca439582290e4a33dcb62818118b6189c694869f0c4a34644fd8cc70b36599c8c89163067a21bc34086d1098a483a4fdd305113a343464d859924cd204e3948c5b0ce64a4c45e883513f60602328c5a919790cf6114833d0e56323c3948c290be62f4219ec72b19020cf41b28c1a867b0cf4394865114c617cc526465198b619446409293116a458c45d887b0e521cac37981812cce5bfc5e18ca1249a2f12328c729183e17cc5e3433d8e520cf40c0872b190a0cf66408c5b0e5632fc60d90e719064a4c0bf88b522c6204c2c19181067a1ba43288a1ca1cf167c6414cbf8e52320462d8a91117621ec65f859f2dfe2f1a65fcc810e52157c62d8c8d90822a42640c7290e4a1cac6468c270be62f3a63fc6f30dda16fc89948b7a52622ec45f887b0f560604b6296ff2cd91fbe3f792928e3322dc949433d8b061614273844b1902542463f42298e5208a419e87190b560602639cbd5030630ba38cc71904521ca439787250e1a32fc52a8a9b18e60602541c55b19f91c6638c8a8299fb0f54976926d253933c6313941095070cf46788729150608a2678c7290e4a33c4392871918be32fe114833d15061ca25f1cb0d1f822c4238cc72904520cf438c8a838b3a060238cc72904520cf43978c5b0e561c3437981810b4e168c6398bef11ba2f546508bfa8b7b30fc0c18be284530cf4392872b04520cf4395836506f230f42ce89f6867b1ca419e8c5b0ce61cbc38685bd067a0d9438c872b17611c66394833d0e32060219ec7290e1a33f45418cfd0e521cbc39286ed21ce0cf465f88c923461e0219ec7250e521bcc19e8cfd21ce3044397872b030232845ed8c6517fd439e67e87290e5e316c386862722f6232443d96c50ea933f639487250e562fac0c18c4499e3060c5ff4cd38e4a2f6a65fcc112c362fda651d16324f53196b338a89a1ce3192541d6c5259d16f61c792e2867b1ca42de81810679294620384ba93931a6434d8b0c8c87060c4db433d8e561c943218a8913922324463880510f6450c5f5872b0e4a2a241ca87290e5e316c38686ed068e56c4927862519e247241138339067a1ba466993051946468466f46438e521cbc62d870d0ce6190c971838f14a1) (ReplayFast.packedGroup 6 0x375a65fc5e30bce51d265dcdc90c163792652c6730e2e55849494ca19be253247034c9b8bca17a4a1e4c839c9a17b46f94a29a696197c32b8a290da6320ca564af18bda2bbe6fb84fb1ae528a657887a1013a2bbc2f185e506ea28a25f1d4ad0da92bc664d934b0cbe19a432b85e500ce098c133825d1bfa3894709829f050e2b2457883b9045637947258aad191e0b5a091c6570cd2048c32f807105ea56445f1829e99374d2c64d87a11d1d326e38385e30bd21bc404e821f26c9325e5e28de496072c0c70f4c8f838243da646cb0907062c7a641c16f1bcd320607893a898ff03ac00890f898eb11045e345018e361402633c26b145d2f1e13486ee95df178c2f28bc715dd316e2f185e9152d313e33385e30cae179c88c848b07dd31062f185e504d63102622d41907dd310621d8640985751fc6c54c299a6a372c1448dc6983f371c1858dce983747846b84bfb80d2019c3774bef879e1472233c44b08cd2f8e01a86690cae0a8c10b80ed00e12f6e23c83ee97ab17942f3853908252f4e6f585ed1c0d2f462878a9a9797058c0f34bc795e6189c5784bc5a91e371a5e1c0c5097d2e6e72e8e4d08ba350a59fc0e100e12c0e6bb84fb1c312bf612f914a95d71be438287070dfe1bc40de81b724151b8e2f285e70dc52a6e21c955e952f098410f4a919bf217b47294a838cce1c142f186570bce1bc421b84390916146c1f94a75891e033a531c10b2085297e32f8669229e452a52dca5b0ca528be21f86ee823728cc5d4811b19e928a65198a290c4e28ba52dc18119d1295621e9196949f060432946db8e5e167438996c519461b6a526d6c50eb128e6276915e943f139c9424a1d80b201742be874529e222da49bd1430f5246f436f9222926b1a8c0238041089a45da24fc699093d24c602c805d0af924b635387432c9522de02180470aa9221e2e7901e857b0af44624879814e02b434194e89083125c51b4829862e506a409c0472a791fbe34687788eff3b7c0cc8f688e574db49d44611a25215321a9c8870c2109ce34982730cf60d4a394c63717351c9621884128b6b17943a3840d0d52276c3858623021e511a15ac3bd0569115622a80c50985119e2da858488c7119c32284628ddf17942f186408ca7287c1b18c668c43176c33a84470ca5181607e847704720974192460384ca087a300c25d26c917be07e832b064e098c95745d9889656b22c3c6010c061c9ca88456b8ee61ddc391858e8a5301fc01344fda52a1612271c02500de0fc21e9d6c51a3e156468543d183be02140f1433d8c3e273c1bc8c7c865f32cc8d7417d81fa0c9418f832a826b0f549f841018c6e1884302861c81fb0c1c3868c5b0e521fbc2b5873309c6156c0808763026a19cc94992cd117a22ec45a887d1092214443d91630bde13f427f87590eaa593c1e880fd02b6189c0be832f0b320602197c52922e20ff419793b3027105f6b2784e30b6214a497783fd02f250fa09ac3070e1a316c39487ef0ad604040c085870b32156c27187330bb20cf4915940d10e65a1c989884910a221ec0be813509fa13fc9bd875507a20f4c08e862710510cf6392833d14bd17662b581010fde1ca42ad870d0efe4ba22c3c5990ab643a2080c1010b0e1a9c394856b0fde0cf439286ed126a2a6c0c085a519f221cc62745878e5215ac3f7855b067a316c39281810b0e344c54b8a910b4a21022c3c7ef0e5215ac0c0833d18b61c9431385870bb22a6a19ec7290ad61fbc2ad851f0202316c392872b0e1a1bb44098cfd116e1ab4b4e85c5030215d454885871176212443d92d921fa0f3c3128a1d10f20cf45fd86ef0c3922de40987ef0ad61ca462d8181152222fc3d5855b143a174c2cc85a117a9204e394856b03021ca42b587ef0ab6147c08087250e5615d440985c510f2317c2f98bfe90f316642c890c090271ca42b587ef0ab6316c392870d102621e468988dd197521e63f7856b0e5221e43bf96fe90f3334c40987250fde15ac394855b18b61c3446e8c1090271bb439487ef0ad61c94409961b10e6156c2e948138b32168465d47ef8ad61ca462d818110f2287462d87290ad6060443c8a91117e1eac2c386732d8a1fbc080870d125a204c9479249281a24dc45b4813925a316c394856b030221e42c396c50fde204c154810114aa24c42d48c8c92632fec63f8bd4925b24b43f7872b0de6328462d87290ad621e40c08a91116a458c4988baf2cce2ed2498c36510f124b662d87290ad621e40c0858706ca0aba43cc7250ad61ca449885f310f22f6cb628181125a21c45ff859b0ba524b649887250ad61ca42f9887917b606048a1966717fd21e62b58729126217ccb6281810fde204c154810118b61c94395870d0de61ab4a8485bf075632844968c110d2e21e46788bcf07ee27ee2268aea92631c945df87ef1262316c394856b1026060446987250e561bcc63a8ca1186e5bfc45291432cce317a498cc5b0e5215ac409818111a65b143928a711262541c62f48d38e6a189c46995be92631fbc40982a902021c9461b8c7f18e924b6398873518211fbe2b587290e4a24b43f7836517651fbe39287290ad624b43f78c5a902724c42b5872903025b1440989fb0be62bf45f78c5b0ad62a4445f87ab116a458c394858702021c349479667281a0cf45e9916714a527ee4098c5b1262)) (q (ReplayFast.packedGroup 6 0x2bec6098e5680bf045c058805f00ae03a40718aeb03d502c60b78c9b1c0e392c70c8247001a1fac514803d016200acb1981e71b6606f40e08d991ac20554965935894eb178c2f48283051244946f84a299c9e178c2f480df01b2037470c8d611a824d446468df1050613e2058c4191be5003664d87db0056381c01e8def1b3205546f58c670f6200347478e4e801b00347038def1b3205546f5802b007a1f6c63387b101a603e451482a901a61f6c415843d086210fc7288e4d1cae534c292860b033602c42008a751ac100367038def1b3205546f5802b007a1f6c63387b101a63a3c0068e4e9d1f037c70c8e4baae23752006c7db1bde319c6cc8e070fe620ac514843d086210fc7288e4d1cae14949e0860b001a0ffa514cdef1b321f6c07c86f90e0e1bfc2f286f11c963944a4483cb1c9a534c0cd8a289c9737bc6cc87db02e654fc0b988990336392a633cd990bca179c20c8df318ce395c2108e4d0822104c25384a90a3e39546b081ab1131322e20c86f90e0e1bfc2f286f11ca2107ca448c8a9be7178c2f28df29c9707bc6ea4def9eaa37bc71f8165293e37526f9d4ed114d37be1c0865f0cae37bc6f98e4b16461b52725cdd51c0b06fc0f54df3990237526f7c16529592c8e72a8e3f0df2197c72c8e070cce1c1433485e30bca1b24a7686cb1c9e10d42208e1905aa393425d854b1ca20aac2908491164537ae123824b1c3233a472b4c6d8a3e17942f385230a4e39446368e4c945343dc6ea47f1807a092c3d8462f9ac2066c51495ed27160472116cd7d1ae6381c38385e50de20d04116880d045637c4194830f13350b9611680ef05ca0cd46cc81630fe2079a172c62f19d2395c3a982e48fe306f40dd8e3f0f723582317c62f224e37c41a087070de205a46be8329061e2d4a317c249007a178c2f49351265a3504183834d101e396401486cb0d9e393c45380dd22e508b672c822d02be3754172d4231ca108b63658e5705ca18bc6f78249007a178c2f48deb18b64d449968283013a350418380290f621e9c8b987bf0fe2203c1168233069a001c313809706f2302a6f5c03d1be252fc0f992468c5f18bc19a8d99020637ac6ea4def9cb21b2c36788a69a2b189c72b462f8c5e3752650cbd51c9918be1a0880d0c5e0cc471f83351b3203bca50480d8e0e1bc4193932c8c5f35f40ad94b50492089c01e8df103e60c3c11687f30fe21fac4068ca1069a0b9467487a70c5e395a674c6cb1cb131c620c8bc7114d0b9612480d319d237c40f98cf71c320b946ea87f118e208b46cc833102c6527c71f4cf781ae0eec6ea8d6118df345471f42e58fd20b944068ce91be2012c1248dd518de358406a8d4119ee50dc00d8deb069a0c1c18794331af937ae19a83311b3238fc0b181bd029131be3f48ce91be231bc67bc28306164d4a637cdd518de0edc71f4c6f83820b0c63742e585ca33a66748cf3877a3862674c3410e0e178c2f486f126a24cb46a08327076e03546ea8e3f1ac205a463ec1c123110b961a58df126a60a0c1728e1918fa393c06e8d41191a03646b04c8d80fa50da63ec6cf1cb128a60488a2918fa06dc6ea4c8b8796393263ec0f71b6603ec07f8d7d1b3200cc021920698e3092419a822c9453197c3348a2905bb0b746b982d89453358471f87b900ea03540cd8a290f921fd400585e50bd209047038c711b3203fc07c83371b6635f41168249048a38ac4408df098e3358471f87b901ee02440218c711b66481c07d80331af931c671f86f90cbe072c3ce837b18330e24606c38f15f12bee3dc85e50bce1044726849915f60e6c58647b98bca17a415482b30f7128a62f285e9016e50e415487b98482381a30fc65f0cd2010402282dc86f70dec3dc8a290c3e0e0c5b5837318f928a63dc837b071628a4646837a94530dec1c0865f0cd2179451490f505aa0bb462d4a2994521c1c378832497570e341c18a7296af0cdc6cb461f813a187c3dc837b070228a42f185e918e22b7c1c58b1f16ae088c67b8b6a96af197c33487070de2322c1928c5b05a91ee65ab8c1917561ee458482ed06ee2b225abcbab19d21b2c3788bab013a316c56485e3181a28a43838dff1bce081c5ab8b51065133a6609837b14520edc71b4c138bca304c2f18def18192eae2f28c130bc630341bd8a29175637bc71b83bb1c492eae1bd83810cbe19a468682d516121ee69d7837b86f633a432b86f10ee637ac60c437b99e633a42f18a290e0e17a4378837b18320274301832517550dee31285e3181a1ee410186cb06f533ce2f28ce91826178c6068cf31bdf189c60b4cf399d237bc60c809d145238dc38386f117560ef467983249bdf1dac3d04deb86f226e21bdca290cd21c1c32b86f1053e0c94564837b16ad35ce2f285e91a53096c11e4d279b56347e6c7819d1aad346e01985e90bce021408280269a335954b16894e9a2b07040f54d0d8bca17a4685c25f047933a66748bab97560274af74babacbe436c5d54cfd9b26369c3058d9a99d333a43b5833c99d31c1c3348ce90bca1bc4514832521ea197c30f8b1f18fa027462d94b905ae0b540e083ae8c3f567c04e861e99f3373ca378dc899d317942f482a904820eb47028a291c520d1c6744cf78686081c6f74cf398b63892674cd27182e08ac5a04cd39466331e8b689b89987433c1f74cbb9976) (q (ReplayFast.packedGroup 6 0x71c407c5970cce041442b8515015e197c2f284bf22521ad44074857aabe01b4096480f97a21c142cb86f90bca44a42a58105006e178c32b85e90bce39cc7308521195a24ac89d95e907de01bc21d8e810fdb182c11e8e108d6b125c24c8e5c812f1ad404b47d98df21c1402180470aa108b607f813a84130cdc48941e780824b6a001c16d29f900060008d7d03ce000a019c169038a47ea001c6670cae000c7298593091200046be94c71ba9000e11680011afa000c6ea816917f607c2001c209000235f472b80031ca21d4c715816b0cbe195c5f140038066000c72c878f0df222240008d7d0a52394a3dcc10322751c962f185e5297518beb1a90f880670dec0198dd4845b394c04e8003000235f43178dd522fe08b46d981971a8118be4b3856986c2272a019c003000235f4019816903d607c40e181c500d2019c02b80ef1ac238fc52f82d31c320ac460c45298a1616421a6c1d50aa10b9623d83da845b4ccc074858b21f2006c9e140038006394a106c09d0b25000e0018209800235f40f3cdd5038f05a4ac540b18082346a039c203194900d62f285e70e49000e6ea80351c9e39540008d7d0df2197c33387050bca179c0b481eb03e2066c03480e30006358425f8db3092e10440398e4d0aaa36642938ca8806b393c72a80011afa173c6ea80351ca101ce7278e55000235f4019865f0cce010c53181b31ac212fc24b8a7c800700046be8e4f1caa00cc0ba80351ca202c400188570f8a1f640f38d990086040c0e3913b00fa01cc6b080d92a65079e07f8c6d0275071e0b480330086040c903811783765302058c0011afa19a432b815f1c5652c46f880b11a820a940cb828d12c102c600094c71af900d633386570a164f342c8858f0036027424492bf21f1000e7278e55000235f4214800d18da000c0818d98801b15a4b62856e800739540008d7d0066197c33385e50bce147c63685211b32393402185e1082e2f0c89d40019baa00d470c800d1c5602c40008d4101d200d470c800d1c56056c2f285e903d6066c0db81bd038207146d98d991ac2395407d8c6d02761f7c0f887cb00d608f49ac8e068003000c00081931b66375408b81b703d5045e00680351c3238ac058c3bb1c7d00d60068e2b02b617942f48dd505ca34a47034003801a38ac08b8253049e38644068df08003000c727800d1c56056c0008d9901f2071c08e87d5006a1fb4317403581f200ec727800d1c56056c01585e50bce1f3c3ea87d922e61064453841d1c9a104c28f813d066a343470340018006393c0068e2b02b6045c01587070bca1bc402180b103ce203c3ea87b90002358401c87b10fd600d46f88329061e534408e8db301ee002c104820d00c235041448e19133608b41a68ce91a2901862f485e7006214a201ac0031c9e1ee401580b1001a38ac0ad80011ac200e43d887bf03ce1f5402181170cbe178c32b85e90bce00d44068061060e047407b800501f6009c6d9807f1a82025c14186030da901860068117101a386401c8e2b02b600ac2f185e9065a088c703828323a900060f387d500860034715815b000237c401a8a631b6603ec186811c8003079c3ea80611c32000c72787b90162010c0068e2b02b600ac18794d1023a36cc000800b14c61ec401887eb1a820a24104406180860034715815b022e20346f8830f29a204746d980f700c2298a3dcc00d1c56056c06980df01b2037470c8d611a823754172807d0376381c16080c883cf000c72787ed03ce18be06f80d9145238646b08e070c53096c16ac2c12295079e01580031c9e02c40068e2b02b645cc01e8e07001a38ac2f181e7065a37c418788e083cf045c38385e50de243d419440b1883210a420e8ca11ca1000e0068e2b02b6045c01587070de2079c0588db301f6000c1838329023a20343ea8e1905aa358401c80d722e6375407881f102e2058c64542d5801a045c38386f100060ca44068e191c560eec6378dd4841f14d42be40039baa0034715815b00060b946b98e06800718bc6f880b11b6603ec0068e2b02b6071c08e87d50f8638640018d4105120b52001c00307b611ec72940039c3218bc6f880b11b6603ec0068e2b02b6071c08e87d50fda1f440f385e50506083c9a993d91c0e000c4cd86291a1a395a314c00d1c56056c015862919ee1ec2317c00d1c56045c4068cf285ab01dc06d8096838f00341868e2a8163003471585e30bd2375407880b1060e0c3c6f8822100d607c2058c00d022e1c1c37881c7065202c471582d5045a262216acdf11a8219a432b8e1905420a244a841c79baa02c46a082d5001a38ac0ad8a751ac2071c0db8e3f0f7218ba0e3ca751ac2003408b880d1baa38ac5918d9915f64cc419981c71c7d2c8e0788bca95f706ac8bf8e5494eb003408b880d006a3754715815b0082567404281b514c644ec72a8d9901ee31b408e84690f9e06b43ec8e3f038e04f216ac00d1c56056c06d80d51c32358417281b51c0e0b04a1241e784ae094c72b86cd1c31071e01a865f0cd2179487a8e07066a36640218a6305ae0eaa006cdd519020032058d5891ca5018603081c70291017e1619258801b37549d48e4b1c32326c703805f1c7e197c33482d5001a1fac51487bf0df2199c03480e901c635046b08a7500ea025c0c98db303d606cc0dc8d991caa2c8c3ce84bf066e) (ReplayFast.packedGroup 6 0x1f1405d82a907862bf46e482ad0d9a372a1e1c7d3104213dc01c8de508420f0c6ed8bd11ae24e1c6c784011b9e056c12b87b48803326c6f2842107ee32ec200851f26050f0e21080390e0a1bc42ab95390a36373ca588dc704a2569c96b8d8e80e70fdc02880af0cbe199c26284bd00e600046ee83f70bc6179c4f583c30c4a10ec88c849513e10f0e2f289ed0cbe195c65d8d730da901ce000807301d22bec26781f0840b120468e83ee80e70004028866707ee197c05784c5097a01cc102947922fe1be4382854b16462f0c4f242058bc6199c32b85e70916133c1f7885700d2203cadc8e7c80e7199c1fb865f015e131425e800111da00dc32b9207150601cc245885680e700041fb86670cbe02bc26284bd11da00dc9038a8315361be438286f10e0e1bfc905807312b203dc06c803928f208146dd8d470786152c73a89e713ca06942d7894106f62bac3ce43c382c6178c2f481bf2a6e4ae4077821f1c3e0a246fb4205800251e427b8e0512b2178c4f583f70df21c142f4854b13ca14846c383c30486081410f8dfa95371be405787050de223b438380370dfe482c0b185e30bce557c1f98a9b13c601a422c95370a9627945ed855b13dd2f6e6dd8e751a8e069451b4a8387ee1be438285e30bce2f44081855113ca29f428a955f07e6278c4f488c308b215640cd8a371a8d29f673985251b4501ce333865f097a02744f885e313d619a432b80730549215e38285e30bce1bc41f983ef0872146a41fc62713dd1fb612f82d680a3000442b80511b5618ac6ee85e30bce52dc3e6c1951ae118ae6d581971a69014642b800100a21f3431585152abe01a457b462b800202bc3e687ed107e18aa53cc05903e1210e6a38d451a96173c2dc483f832a065c69747ed997e00dc32f86670e0a1c1c2f185e5008e44a487f9441240e12fc28a8545022918ae69980d5005200043e68cbf1b6e51e46dd8039015e00dc37c865f0cce1c1438386ff0de212f46da84930c561fb42a8920b236e36323f6cdb50cce000465f865f097a00dc02192070fda051c0f547ed800232fc6db94791b761fb46e081bf0b911fb629085cf195118ae6da8cbf1b6e51e46dd84290df21c142f185e50bce14541f9951f164211646e285511b1a05642928cab0c5632b23e6c4cf2746199c2f186570bce0fbc24580f123e61c14aaf86f10a36195c33385e30bce0fbc0e3848a899f00dc38285e30bce01b4035805900ca05c4aaf87cd07dd014605780010cbe199c2f185e50bce03a44898051225210bc87f84bf07de1704a3b84810fda07a2028c00114fa215c028800101d2178c2f384cf09024e641f744cf81d247cc33389130cbe02bc25e8a7901d2133c0f887ed806e1c14036806b00b2557c3e6d6dd0e0a1bc41f2851b02d253dc09544cf8bc6179c1f7806f087636f426786f90e0a1f340bd81790aa206fc53247cd9ce6133c0bd8179185a299429281bf1b45133e74085e50bd21fb465b40518cce0004489865f015e12f453c86f90e0a178c2f38bdb18322f44a5b854b1b7a133c22c8e611cd600042f185e707de10ec1f984f7034a53943e4885b1ce6178c2f285210b9e32ac65680510c4e3a02267c7050df2152c3e68e5d1cbe2a0c41f84ce8f9b39ac0d294e50f9a210c2678e72983300045ed891301d230648f986f10e0a178c2f3851b07e611647398dbd034a398473584cf107e539260cc00115f703a457d4bdb81d239f457dc481041a02b2541c0d926d253840cd85e11b4529e62f185e7150629e448984811cd52a0e2f2848f2252124c53eca7d0902398253ec5e30bce29e61f7806d2989244e2f185e7086e2f6a42bc0af0002197c33385e510ae244c57d8a8300fe54d425f912918321be454180610e0a1794000865f0cce02bc03f9535097e44a42aa8a7d14f239f473085271b4529e632f8667015e12fc37c8d831cfa39ac6d181ab113229e43ef81b70f961e747238c2d27960e7c1bd4a838002199c38285e30cae179c3788c451506557c1f7851b2b06122a636c37b0df21c142f291290aaa32cc633cca70b71311605780010cbe199c2f28cbf097e44a45f18c198d6a304e73684931cc52f8e00094790bca44a438286f90a962c8c5e185e3195632b46548a29000251e438286f90bca44a42a585e3195632fc2f38be30876446465884958e2e12525f1ce891ce2173c73b4bc39b4a2f0c29085231b352f0e72f85271b412c8e0b1931495f7244c05780010df2197c33387050bca378453a84bf1bb244a424b8dd71bba51e46ed94a70a9614846544a7d8bc6179c03f8481256e545a030c0430216018253accbf1bb9244e42b80010e0a1bc44898437197e557c28d8ddd14bf06e49f24913a2fe000448994791bb9244e05780010cbe199c2f28913097a43fc2e0818a922737646ed885714be000437c87050bc617948948dd70926244c030810b0aa2363c2928cab195a24ac6f28a298c4e32ba495c7050bc6179c378843b188a547a489c857114f35c40cc8d348c5718ac26848578002041442b8515114e244c4958a291bb9297e6ec8ddb015e197c3338043008e1f646c784bd2372375a514c10510ae145433385e30cae179c0b481b914520fbc87d848a945305a40dc92b49257041442b85151cf9244e08288570a2a39f46ee88e182d206e48fd48a78002041442b85151bba)))) (q (q (ReplayFast.packedGroup 6 0x9946e48dc728be00f416a8ddb28f2122c03e802701ee04843ea87d722e6533c889833517aa363a16ac03d1b96037c6b8802b0aae10a4495880f233102462f385e3010a1084a8f408594ea1fc40428dd90bc6179c04880dd1a6a52dc6ee409185aa371c3148dc903e603940428bd11bb637946ec842b04a200b402080370bd2179c0488d3500fa009c07b81031b1e05648c68335295e373a048cdc9007a37946ec842b1b8e094401685e30bce0f943d987f909f2373c1f980911b92379412886670bc6195c245851528822c8465d91171b1d13e66f2842b1b8e09446e4803d005a0f943d987f9012207cc3348267223e10bc6eb93c109f20aa4a1582f687cb2f446ed815f02b2373c6c78267223e13e41f28b2089f3178c2f383f387e6108628a8ddc810b37946ec842b1ae2108469a80dd0fe202140ad815d1b9e57646ed408585aa371c3148dc903e600f46f28251005a00dc2f185e70f621efc3e880851b56542c27c8b34810b18a46e480e5008217a42f3808514c6009c6c780f7231a0cdc02f8dd089f313dc22c83f2823b37446e386291b9207cc07b807d01c235c438386f11b1e0cdc9de832b0f9e1fa418884f9023a0dac5a144218842540216acddd1bca0b546e7825714ea376421585e30bd2179ca3c8ddb02be1fc4406935118b614540588d3505060fcca208dab01ba11646eb8197007e43223f8c65f0cae1b5216acde514ea37642f185e904c65184a58821f060e35c441f8ddb02ba377416a84812a010b560158283085619a432b8d35054603740cc93850fe20b546e4483f808200dc33385e30cae179c21c947902e60fbc59f848a904309ac88f480f8bc617a41418603185102ee000880f017601ca407c001197e3a123f6c6670cae50a235ac5e90bce010403e80270c3f1c1438381bb036a045205dc43b017516e607186f90e0a179487f854f03762f2a05dc65f0cae1ad2039c65f0cae1b42028c00100a201cc05d80010b723474aaf45b98002199c2f186570bce16e430f81690a2a34741f794c509151ad65e386d68c3f07ac2f2848f22521ad460980af006e1be438287070dfe1bc40df81b90f821fb430f805924151f0637c87050e0e1bfc378805701d2482a30fc7070bca123c89486b5182606e40e287c10e0a1be40df8551015e00dc37f86f10fda482c02e805b11ea23ac30f88ef11ae23941fc83971c811fb638286f10f822bec28d47c79ce2124c73247c1a8f2199c32b85e30bce10e41f7939509151ef64c48183131518b647588f7030623922dcc001038e32fc07885b888d3055423445b98e0a1bc48f9851a8803123c2d38cb48787123c2d385b8841f350c24c8d4a817717942479129006e1be438285e30bce375c24984991bb2378421b8cbf1226557c1f78d3509ee116401480d52a961f043e9885b01762f446ed841f041e363c2a885252b4e056450382430ada18b43778de4841f02bc0218103240e072c96b40bb89ee1c143788d710a364e1c6c78167041d01ce028800100e602ec6eb83c30bc6179c21783ef2882179487f9129015e197c33384bf0a8a363c200842189023772200c45909ee199c32b8d350916552c28a87c12e0235c21e1c5e30bce375c21783ef08b251042f291290e0a1bc465f8913094e34d46f08a370356066c6c78bd525ae146a05dc0010bc6179c05d8437197e03c448983ef08b20f0c6a187bd146d0f0e2f185e7086e0fbc2f284d3225102ee0578001006e1be432f86670e0a1c1c37f85e50de210042108047225243fc05d84bf28ee151449583c28843199c32f80af097a178c00084010876179432080af0cbe19a4134825f1c36382416b82ad12e91006057865f0cce178c2f28401017612f42108e64880302bc32f8667080212f473285e30bca1082200c0370df2197c33387050e0e1bfc2f185e50bce1bc40239129085e43fca2084bf07de51dc2a29419078745fc90540bb8cbe199c2f29129097e43fc2e085e30bce10bc1f794410cae1454a1387ec80e7014405780010cbe199c2f185e507ee01cc1e180bb080212f4738842193da20fc4f544018e0a178c2f386f1086e32fc078955f07de11642008a3703361084b40851a884305a420085e30bce10dc1f78459146e066c8fd4401922632fc6a440bd81e2068c0ce8d3f294234c205dc3f70176035406b840112261b3469d40bb8bc6179c21d83ef08b20fdc05d87c10f92552c2008cbf01e2244c3668d3b084202f43dec19b0fd9108615482ad15fa34e2200c5e30bce10ec1f780af0cbe199c21040bb8bc6179c21d83ef08b20fdc057865f0cce02ec0cd8a370802108625e8d450902133c47694d704d2097c3de8e1d055a382a200c9130d92353a05dc3f7015e100421080bb00ea1ef465f80f10fd902ee05783f7084210042f185e708760fbc22c85e501761f1c3df80990f7a03c40f7806b0c811fb626781e88f7b178c2f3843b07de197c3338669097a351424088ed099e25d43f694d6884310ec5e3440188760aa457e84011c160ab45e38e1c88030aa457e89130d9a10040148d39055a34ea200c42101e20aa457e80391c021ef4701825308025a0470747bd81e243da210c0f100720ab4366842121ee385a210c24908025a0470f4401883e564a1e1c5e30bce376421b8cbf1226557c1f78d3508b200a403a80d5013228dc3e087bd0336) (ReplayFast.packedGroup 6 0x3240e3830e8c1717946ed8de519760f0e3a98c0e819320346b986cd059e00d42f286cf1cf2303c5fa93750a4a2f0c0648d62806f35cc67c83c3006e1b3c6d483351c290dee305837a806f35cc6ae8c7d006d182e00083cf0bc60cd47048e1317a614943a98d04859f1be438282cf0aa10f0e6b986cd0de200041e7870500da05a4a44851d101a00d418783c306f6182c20b8d6d1ac6149466643c380020f3c38287070bc61bc46d08da71ade36446cb83c321d9182e3828001079e1bc428e837b082e182c70983351c6d182e2f18ccd07862f0c09b81c31509105e00085e315de13ecb628d891afe17b4682437b9c620cd4707430f8e0a00041e786f10a3a178c2f2837b15de0c3c9ba84171ced0dee38386f10652178c2f28be517ce2d243eb946c861f000427d96c51afe2fd20f7c20f0006036c06a80dd01a600041e787050e0e1bc46ec8d9d1aca387473486291c16182c716833503de05a428e8d81101a0ca427d8df5061e2d220f7ce691b3a1be432f870503de070c0e08e6d0a9e1e741bd8e428c1718a47058e691b3a1be432f870502de323c0f78e4303860cdc736854f0f3a0dee2918bb307120dea107c003041e03746ec80db2846387220bc5ed1811083e06991f3041d0f0e00083cf0bda2f4ca3283351b21083e00180db1b9600ce3678de68007000c6a18d350066083ca3b81c31a5a03646a28035059f10c4a44420f8066000c6a18d311a6a1be438285e50bce0b3c2a7820f086610441e18d2d01ae508c69d43c3808e34d437c865f0bd2179c0e0861f018a031c69f879d004e24541bd42cf9a961be432f86670e0e1bfc2f285e70de200d420b83cb1a8a12fc8b2806f086607048a58d471a7e34e429185cf066e2fc2107cd35027b05a406981f08067000c6a185e50bce00cc6a5820f006a04f420b420f8006350c0198d4b28ee34d42f285e711861044a44813d896a351406c8d2c8067000c6a18d3501a61be4382859700665a042a740338df21c1c37f85e50de2230c1e540039a62000437c870507ee0f040018d2f01f200cc2cb85270aaa083c1e1813d1a5a06ac24c87b2827b149c00083c11a6a012c02780d3284a48cc24787b307f606b44198d3f0fc60b3c09e8d39066a43dc69e43c3841e149c00083c11a6606843d98a8f0b362a32107c5270b2e00041e083f71a6a1be432f819b0f66083c69681c1017b1e741e1837a8067352c69a80331a5a070c0f54033800634c469a80d301b2035c6a28d3b006607c43668d4d1a5e1c1c378806d02de05c4a44880d1a7a0ca46a3954d1a6d00ce06b8d3b1a6a1494a118d46800734c4019851f0a4e14946a58d47017a34b406c80031a8900ce00083c11a6200cc6a280d91a5a02c469980ff0c16352c24881a10f65182e06c8d2d017b34d406980c8806734d400083c11a62012c02780331a5a035c69d86cd1a9a1fa46a588e11a6603fc05e813b0fbe20b41ff860b0e9d1fa63668d4d1a5a0fdc37c865f0cce1c142f185e50b2e12642aa84c3195628a465640339a6a05a400083c107ee34c406986f90cbe1c140588d3301fe00cc3d980c91a9615541e181e906f607043ce40c982d2070c0f44033816234cc0cf81a11a7e00cc6a5409184d201f401886f90e0a17942f382c3019202440ec951d220605b42a747b38096013c3d947d780020f3c641860b17a51f3e2f285e72ac91ece3d9813a8f830f041fd47b98fee04e23d9c7df105a0fea3a7cd731a711c9686e8d068b730394acd43ef99360fba27cc6c91d09133e2539128892b1c944ee443b80861ee2210c06b0ddd0fce02d86ee87df00fc01e8e0887cb090c8a5874e85ab33943138ce2851306045bf40918cbe199ca5580c903b212ea042ce77236a399201bce0316ae38a2000c001010a00dc04884cf040b038c0f840bb9356060c4e04091810a00dc05d80010df2197c2f185e71a3a44643d081eb0382070c3ce40518cd2178c32b85e90442088c95c86b5054500de0008051010a024401b8d690bc6179c0f5820500a200040428d69197e359416a8d510cbe199c2f28d2d032635540dc8d6b097e2f8c89484911ac500de6b48cbf28f20b546a880370e0a178c2f386f11a3a557c1f784f728320a246af81eb03360f940b1816f1aa635741998ba087cb197c32b81f101de1b5216ac1691ad214540f880692abd024604280010bc6179c21d951f07de024428a87ed15ed03de07f949a8123000402880bb010a024407b843b0d96356c6208d5d0bc6179ca8f8625006e197c38286690de224ac28d91190512357c16c8afd1ab20aac1988b07092a2c02144c1eb037a06dc57587c114f103dea3c8d68812302ec000843b0bc6179c1f78085006e199c32b80e301ee0b54048947902e2122c35a81ee8123000405d808501ee0b5421d86cb0bc6189437c865f0cce1c142f4892b189e0f943018289257207040dd81c30f3a153c2dc809106f50a26000843b0ddd024625d8bc318da210c0488e23051237ea1f2c2d512561b2c33486570bca54a415042d581c6010421d86cb0bc6179c1f7951f0cce19a432b81690a2a441424594db04ca0a7a07bc6c901750246573849515d1021605d80510002355c04286cb188229d400080511aae0244042843b0dde373c6e582531bb2037c6b8815b0056179c2f1951f09ee10ec1f78041006e199c32b85e904be)) (q (ReplayFast.packedGroup 6 0x60c47f485ba462486444f485785da536a421c4b9096619c241fc1951a550ca607e8328906305940a4814f0a8e043a407c48f080232d42cd8a9c8fef018c58c403582da00d405940098f9620b405c800907f51fce0df81488fdb143c0b696b68fd30f6c053829929d11f5e1fc937a88ab018c3588747081a188c4ec8455046e455490481470aa90d1643d88050e6a0d14aca83390c4a58523e7c01f0046063a3d9c15902ae42323d1c0630dfa1c2445b95dd004d1d3e07e8303065518a60ac813a8c3f1a34110c29d054607dc110460b82ba148c0d5800d23762262303c66f0911144615786252c39140e39986ea893f064c7e2406380c6140c24f89188a07018c1af836311bd127e1b888e888430ffc89892c8882f434c86c849e87ff169c24f43d98bb646920d8c38d03610f2e33e86068787462c404437b9e923ae40c98fb0861f06940ce8f8c86133c3c0d08ef684630d94b82422f8e121472107cfad0f1e3ed2106cfad264e3e12105c5a5267507ce7a596531f6507be2d090ba83cf1c3c9fa409780ea035404b95ec831b1c44678413d8bda55141ec411d885e5c0a064d12d25e608e205ec395070e2c7a059d33901fa53ca058c06b00de04c409680fd2bb500d628185110e1500c652789f6801f271400789cf139603f44c58031139a1c8c4df89c309ca00d436d40938b3a270a02fd27913850146148928c80931cec4d1400f801e26fc39180311399003e07e898b001e00de1b989cc801f271438686ed0e4251443cf89cb138e5b144e1800f180626ea01ac345134500c607e83731315003e27287630b2e176c07e898b0e1a003c4e7803113821ccc1849316806313943b19215137a599c43292ff1345003e272872f18ca328c4de88a32dee2272001c003001e363c06981f100da1082001c00f0006034c00083cf0cce178c32b85e91b4e00c46ce80d901be354c6ca807d2a02536c3149351090e364c6c8820b09ee017a018c00f1b1e000c018847b041a4cca018cda3001f003c06991f30006012401883db08f6536c02880d321f2006c01b800f00020f3c38285e30bd21bc428c82cf278600d40f8806d00d6087ca4186ef061e35a41bd80d71c2d0146001804900620f6c23d80d321f2006c01b800f00020f3c38285e30bd21bc49a886cd1ae647cc28c82cf278600d4187837b1c6900c600780d323e6024c01b8049001e000c00083cf0e0a1c1c2f185e90de2146416780351ce6398453e803126a21b341928e811912105c6664031801e024c01b80490006012c32b8669053e00c438386f1038e0c9c0284093813a0124001804f88f6164a025ce2101ae35a2024c00f0006034c0278093009205bc02580310d6a43da025d4ad0095024e00083cf0cce195c24395011cd603646b44049809e003c0698001079e1c143788049012347cc28e4049801e034c0f880911ae617a400185e326a2013c00780d300be3234aad8049012607ac32f86691172582a049c17100da1c1c37883290df21c1437f85e50a9e0f2c5e18c95170e264c0bd8b5c8123000c02594db00bf02742c8404f827a003a025ccef1ab6036470e40499aaa03646db4037801e034c9d4400f8006034c00083cf0df2199c38287070bc6195c2f48037009636ac0078dd901b2037c6ab8dcb008201f4314800b2a024d446e48115090e371c04994531bb601241339469223e13dc1058de5012210d46e88dd70aa20d6419b85251765012660f8cf916860db44c4400f809636ac07f80bd1b56000c01880d300020f3c2f185e90016355c68f80d700f2372c9a886cd1b8e325c6b9800f008e00d43e78431094e0b3c0ee818d19f22962007c0011bae0f046f28049009a00bc6e48cbb03e6003c3d188330fe6537c059822e8097000c025804f1bb1012e001804b009a034c2f185e900bd00de001804b009a034c2f185e9006e03246ec805f81b2037c6ab8dcb001602c49a8805f023903260018037009f56246ee4037800600041e785e30cae17a4378804f0192002c6ab80d71b964d443668c97006e02741ed847b0d9e1dc201bc6cd1b56347c2f18aa3006e077425387ce8193013c05ec00300360fa46ee404f9b56000c06980010e0a1c1c2f185e91bb2036406f8d571b9601f4314800b29b64d446e48115013a371c049804f09ee082c6f280911ba20cdc1ac8bbe81271c1c3788325024a52b2027d46919f2307c5aa40379b56347c2f185e50bd22a8c69181db112632ea005c0310bd2179c0f340038006036c10781ef059e00d40058e1b1b2a036c70f852500020f0406a8d5b1b96034c37c865f006e02c40b48daf03d203fc0cd81c303821ecc05e8e22806f036c06a8d5b1b96034c00083cf0e0a1bc428e8d77160627d40c980931b5e0f5c0da848f2465002e0f7820f059e00d400180d501a600041e785e30bca1b3401b800b1ae655c46c78d571bb637946e48cbb1bae0cdc2928dd11a060b0c5e292592962306c503400b806e000c06a80d3001618a49d48d56801700dc0f786cd041e0b3c01a804b009e013400080c92ae2376c6e48cbb1bae0f0429283ff2a6220c40058230819300dc0f786cd041e0b3c01a800301aa034c2f28d8f1aa633f487b81c317862fca01bc1ef0d9a083c16780350006035406985e51ae600dc30580c91b42369c6cb8cfd0785182e3058dce819335cc36682cf006a) (q (ReplayFast.packedGroup 6 0x268c1c5870705f21c0c4e5870f06ee2554b61868312e219c413d80270a2222ec911929313765a7c4e34511868e1cd4402887b067256c4113822b0a211a9e13d8afa8d130aa41d540b5938a1a244b889c313460e2c18080b50d5a1a9c4de82af0482166c115905f0f16418205ac9c30d1225c44d1838b0dfa1e741bb8955196e26f467188091382170c49e80b5139607ac1a38f0720164d6c0674ce392e2268c4338869110a22fc94989c725aa18943078637055d32de181838b0dfa1e744d185c50b7e32dc49e46899386268c37e82f90d5e33c4b4d94a3137a27044e2844b0e82139c447875f10ce271c41a8ce311d64a8c344821b079e33ac4dd8677132d33c6357876b11d60e2c18083030e0e1c0c0f5902319df164c542939d19c70ddc4aa4cb782a2270409b81eb1f092226a518093139d0e2e67189a3196e1bf41c0838b071e25c44e7969d294622244de89c3138227144e589cd0aba1c3c974924b1011338e671836519dd338e37e8ce307022222677c383136d214e34a885299d70c0418187070e061bd4542942d0ce209fc57d4ce9950a1222671c383071226e2666cccd073a0e644b74ccd92720e5c49d4cb7996e0e1c1c1893a996f24f41c689a299670c5c8834cb189ce490c4044927924e0ffa657c59f0892237a3fbc16f01e21fda2c1c4e70b62160a656c4ed0ae21472655ca6f06c6252a654c79f2da529560208a54994f13b457581ff0e1515be149821d83ee087207bc0ff085203dcb62856e8a331bd43848518994b199c32f84bc9943141c2c843fd89264ec49e883fc8bf317e4abd94e69937011c21a8820991f03b421b950e8aef05c42bb46138e26184a556c7411371220e00e888295532aa455641fd83fa08f20adc15b1e5d281668c8a728b5f28142d78a0e991b00840954c8b83b6077c06385c6955b2ab456f4c8398aa16646304b3fab9a2cfa640c1931e892e3e9c48b8e98fb2a844a3964d14d52a86550945913892a860bb817f141d16ee54685bb154234042d88d1098df3bac7ef81931ee52e7e22686a90979220e00d830487eb047444183f4972f4e243858b8fa4ea063a5c6c775242e163a5c4c1991e992a7654e859d0b462e1a54ecb8f0b5e2e2254acb9f172e16645c645bb953a16ec54a4a9d8b6e38ca549ceb503323d122f6c28d0bda258a546ca8d0b5616942cf8cfa951b2a3454e859915252a362d1859d15192ab655583a515812aa65548aac98db00bc01680291d850cbe659832e98cf409c2f6901a94f705ec1234401880216742d58a7a80230044a7b818e865f319c1978d10989f0b349018670955b2b241cb8aac95530e7c1cd8aa8988b180c1924c418602087a56bc8711845258e56b836312c530ce2df940898531c2c28c83cf000129363898a4c983f5b14b434c1b8b3e05e48c5858492530664759487f823a1472230c4e508920f5498f8929183621fc2e7883708c1306e1ea9227263d298e2248a62974744745d190f487b30994135832885fb0bf41ec4ba38c6e549238fc71d17461c7c6754c1984f2558a609c26704c60a72368c67f0d421e7c3684c0981da0a4c601d4e92a812fce01480db22e52f9e01d95a9083e48e22b7c1590ade46ec3144be58e5e16743be4be38b4e105a323c6490c8e49923dcc65b0cc611cca749514830f03fc0ce8186848f1b942ce926a816f1b942ce961e800f167437287810f0621a49884005848e4eac3e480b7000a001c3dc478582da143ca8647618e761b94434859d0ec213942c086490c9a1e149bb88c6903310c4254957686bb0bfc0bd835c8dcb23342ce88630dca4c6c5de817b13691b9637288cd0b3a4c6c4318bbc8dcb167446688190dca167446687828c27157c3094bdb8ece1a7c8b04bd582f627ca5e9c4d929092f4686e950297971c8c28e46178c2e43d2445c76311152f1622783cc975704ac010821c96af02ac056801b260d20e6964883923f110ee11f824100de0094208406380c610ea52ac06314a91ad603186b49027018c4094b4f80c65b7259fc06324792c8e03192e49633018cb4a440b80c6102a581c0632b652c06031919c95fb018cab64afb80c655f2578c06327c12bbe031917495d7018c8724ae980c64d82573c06324112b96031920a9547018c9034a9b80c6467a543c06322a92a1603191408aa7018c2a9402780c6009a038c06300e12a0e54383a5073e2ef253ec769169d29d696987728433055c09c40b1816201ac037812d0262008c10c83f082031a7c0804a63871e58f2305c4290c1504f6128813c816705b40594a5995e2000251bc71b2511237638888dc8b7b06042de4a298b3a30ca503c7352da127de34195c28ebf1c5c3af49e58d4627924bac66d12e911562e0845488031dec200483f871e2eaa358c1632a6d12c635884b08f8303ec41f441b88361f024f6c2452a8527ae06a95ec864b03f4192432b81fa0caa193c0fd064d1eee38a87ba8ebf1d7c96649e5889a59724ecc0252bc525d632e925c92831cfc8c3492b81fa2b9248cc6a32ad524563a3913292271c5497f4911ac8a400a02ac02f00a9240607e940e91ff167494148e983664b5a470c2952b1d235e0d5815501f2149c00494a48c17173c30541e991ae07a4449c90d1126240246fc17f25f6460246bc91103d3016402b8041008607a48f591ec9173195432d84bc9127) (ReplayFast.packedGroup 6 0x3c2246fc2630655233e02288ce91af035c06d8e90849b09343db48cf95f6009c0fa832a915b15140a848978d02261a444c5a30b3228621cfc39f108f211c6f4487d82164e32431ca9d1529218644c932f270d0f5e0b3857c873f211c1cf83d70ed219ac3308e8d0b9e0cbc73d84bf100305c410243d7873e1d9c40088471d0e164c2c884591d1a13dc28f85cf1cf614e42848e671cb612441eb48478ece20de3b487a0904f16742d3883690031da43b387a10e021bdc2a78e8723e619ac32c87670b22164c28492be8ca31c0437b816302e2153a1d2c59f0ca10e7e73788271002211c0da8db9037607047228e6f0ed219ac8b2839f074a0e0c600817b13710e96737839f1b3e1da43808bc119060cdc19989db1c1a4aec717439f8b3a0e7c5da83a516250e7e1cd839f15fd211e737866b0cc212fc413c8270b36169c3b4883d980231843258d16904f39bc413859d106f31cc65c482790021da465e8c39104e2f546dc48278ed22f7461c81b707063912400ce6f0ed21c0437b866b0cc22a34413854f1b3e05c4a6084bf1ace10040d58800904f058c0a4810b1b72530473787690cd6198425f8d6708020694400c80f15010c366d58dcf1ae20c9c1868195131613fc04e82308ff71e3c3d045678632159a3d1c6570cce12223c9c49329ca4f4420d478d9d72065c7d8475f9d7a065c7da472981fa0c6438546e78dce419c12690528dcf093c129904e8d4f2a1c2e646798496095c7f7464d9fea092480b4647820a49c22f8c25b0471160627286da848f139412345118e8e15421a4c349067605643ac44ffa69a262c1b08950894306540cb8e98893f08340d1819f1ded00161568004861f127c184c30f0611127e77e8f7903563ed2234c41d0922235a231c795038a1e5a20bcf19092641d21c5c49f1d9d0ad6263859b0ba221cc438887b22865bec3ac42738b3615744308808812f118c05a82732da61a341c5830106061c1c37e82f90e061e7c04b864b0c5a1cec329841713fa11a44f786a3150e2c8c93b826d04f6260c013869b2daa0ad41158a2b08121c62234cc651429105e13996d3271e02d43cf809708c6192c329862d0d1a0e2c2c58a1513ba11242ce86e51452237c4348cab2462282420b96f113dd118e05a82732da64e3c346876507160be447289af0f3e26d404b84ff134a163c4d686e5195e21a449d92311356105c49389a6882f0c0418187070dfa1c0c37a8a871646170413d8ca70a121e8a170c5f313c509ce13986f50cfe1dca139c0b50f3e09cc1b0895284e702d4325846884df16745014007816a1bd433f87730f3e001c04bc9b90c9628ca003c6f50cfe1de405a876505f218b417089b5135e13fc4d2872f135e0c6405a838b0b1e26b437284490b3a001c6578869106e20f42c088cb24621b9c4d5809712de09bcb768953043626c204bc93b0a2202d438486f5055209cc4d38417098e128496e8557012e14741e7846284e702d41c587070e062bf422a96c3136609cc4a945118d361a4c34c896f136611544d344ff8e5e162c4d489ad0e26133e272859d0c8e4842170c6f50cfe1de43b9879f016a192c32982e10b1627f450a93210e36289410d846986c2259a170c6f50cfe1dcc3cf80b50c96194c170882704060e2c383870313ba11a44b3821b144a176c33a8a150dca11242ce800710d2160446586df2dce17c44c186250c620bb435286d501da21e2234c36101690b861c588c9000e285205ac38b060e1bf417c89a3016a27344e58735138a0d1c267846913760b844aa8ca9139e144427f88cb1192080c10d887d100a21ec4e38339249e5b641139241055d133e05a89cd0cfe1bd43bc42e185c2268c4e580b5139a0d1c33f89c507161bd43b9879f139e144446787ad077d0b864d189cb016a27341a3867f138a1cd41c587090dfa0be437a82df05c225c4352864d06321dcc3cf89cf0a222324463880510f6450c50383392dfe04cc11389bf138648c4b1389c10dbe4ba4ad885570c4a14742a8854f2392133c36a464d816a273433f86f509fe132c4e744ff9346272c05a89cd068e271439a838b0e121bf417c851111962324442880510f6281c19c8133044e13fc2ab855d138215441fb864d138e1c4492795b126be0aba326c67f0e5244d41578625112d13fe1a3873525d21d6c3888625226a271a234c9c50e6a162c4df89c32dfe5b1438984e50ec6229445188ad1136450c42388010f56193427f8a07281a223c23440b5816a27122d4c3df004d02d61c589a3016a273c28888c70f52232443d85a8856b232440288cb0ff60ad419c45a986ee4a4c4aa89c725aa18944e5870f2b61144639d96d510c656dc4b885a3127a22244e040b5816a16a41d4897106060c0433c878d134623ac1c5870705f21c0c4e5870f0a220ddc45d895524464a4c34189bb138e2a14951867107c21a9a2d4c709016a271465b89bd0cf21e3c4d187070dfa1c0c49e83ab03d616a44e5834706ee40544aa831d05da09dcb7a46798dfa45ac33c89c10b8602d43c9876b11d60c0418187070e060eac0f58cef209119e665b89bd016a268c18186fd0a3e1d7c33c8137127a55bc4e1880906ee338c4aa475f82a2075c8b5467993461d044e184e7138a1dac17c875f1f4a271c2c985912442435c31289550cf2079c4e54cb786060c0435688eb15fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef47fc4e1f842205f270ecafb0656386e0938129004e37249454e198f42412270bd44b18d5288e5118c689c2b30dc2638c269bdf1ae46f74a8b954a29cc53085f31515384634191589beb37d45194e0f8cb6198c36b4e0d9faa3dac0c98ee09c17536c05583db010612fa704cc570c962fe2703cc010c963182639cc730b5138162e08a8717a5380e7f18eef03263dda700c0a10b5137de635864b180d36866d08a149baf0cb4b1590f49a4311f436b4a359ed23f4c0c98ede8c87190c51a4a239bae34824d7cf4d1d7a064c7da42ad944626bc0c189c485570ab415582b11d250ab61568e94964b46fc59249119222404a6facdf514012f5e5eb85b317f137d64e785f3137137ce24586b90ce137c635095d09bdf1b0c3384ded823a4c94894422984523ecc0d28f0c9bd71a949ff86d29bc3110421e86d4846b1a9411b8235248937662ce8cd6968f0d1c1a58b468c7718ec9824dd783063012693c017002a0104021818923c6349c4684dd58082011c2604dd3872a40926e4c2f305ea01c26e2c46b0dad370634096da99af174c3d586e48ec30e3c3b04a7b89ca29ea3b8ccd70ee11aae355962e9b77164c82442bb85760b143384db9834a3c1a593c9e9164d36de3ee889887fb10741fe4db59eda3b940c98fd887170e2c7ac4cb58cb219ac2444b9f881a2e7a642c40b29b131de3298181190927ce4f989ef137a060c4d34a81a9b6556c0f24a0f8a125ada249c4932069002644c80090fbd253e2268c769297378c6d681a71ba524ee49d8a230b6e283a49dc59f0b562862407c94b129e24f40c1893a8803203c65a840115010636398818c9b374aec6cd408d811a063a5e9c6a317a536ce0aa93c69b0303a46c042dd8cbe0b725edc16921f517e613285f88f7319ac3dc4b198bca2f6a4fdc6a313f516d62e085b4878716641e143a58e8e2c621c8ccb508020e9205ec391017936be1c395f69b53078caf0810b004d36964b389550306254a5e8c7452ced296e2e087452d36074ca6c45bd8ca616f452d4b4197a22262594d0711f2a0ccc834443b8c3210ea592c4c123b22a0e333865f097d27a64f485a70b3a2c924f4cb390b362ca23e1c7c313d227cc2ce89e693d3166c2d38a188f87288c4f485b3141d061e03c8186855b0ab476240dd81ba1f0a47ed0ad21260eec83d4397950623f463d8397182d23f65418b408c5b18b447e4ac995be192c5644da3877a4052444d35504765404a6d844d2d090bae41281dc85d30bac17480708b5f010c0ee88d084df09bc5118889141909be2d7888904dd36864d68183138534fe69f8f4a9b3f0c8c00383269b3b0a1c1458eae9b3711dc120830106493666a7a830503fe0a7a6cbc261044936569b495031d4908966a182249b233bd474b81931e01363600e81fb115136267d98f8b0342411a6c3d3a12d653606a4993c29aff3ac47f28ffb0bda401a6b7c0d901be3c62002cd6f000935f662788c49aef35dc0b983269aef0c9c54ad2550655235e46b8a949ae33f847ba81931dd933f67d78cfd1e8d0d3e133834e9adf3e8c8318335211517ee57d832a843b08742fd86709287252c4a1893b0be624f26b6d41312aa0ddc4e64d6b83f608e26b3c6f10e0e1c14572475b8d1e1d6c284848898833104aac8afa9acb3cf40cc8eac9ac71a3c1514ab1a69a0dd45584005a0ee418c8458fa31e56035c0ab80049ac30cdc19a90869abf3e847c983311f31357635780ce9ab73f840cb8eec936726cc8044d598dfa045215ec4b30579355e7b78ee703263f6a6aac4890b25354e80f8f87033e3eba6a8ceb103323d02698c1571a61181e32e86069a9f1144047414d829a079256ec36306f20dd456e43d187a2063c0ef4d4784d64e5a6a2c6570cce121a246c6570cce12326a1cc41064d16a654285a919dd3106620832285bb19a416e4d4182ce045269fc1951f650c36383830c9a7b2bec1934d3ba72212fa69cc32706461c1c14d4d339d620ef47594d31866a0012697d003077a404a696c30106511f1e3e38d6c9a573d1c0cc8eb689431284b4c8f349a530d8c1bc8a709a473aec0cb8fb284b7096c0fe4d1f8cae19a41524d1b9d6e065c7d7429985220a643384d158cae19a415145f782da04242fb80349a2301fc082818e9a1b196c9634d058caa44fa54fca9f1461340e7a581991d7534063b4962e99fb064c75b4cfb86862f623aec07f29d51d6e347848a8dbb1d6c36e875c99f320fc525838914c133de16982d9008a19bc13e827f19dd33ce54384bc85370a6caa34cf18cb65922677c0270aa60f32675d00d202e3f9c2f68eb2953b2a7406f80db1d6d338e000829d1a7638942f68dec997b525c3294cb788664732657ccaf21023e6c19a905c995f32bc7cb83311f2132be199833720b132ae11d85c52955329e2f391d684af00ec12b449f9ffe0ef4807420d841a127c77e81a91ef1278e1988f7e930f278c06f898684af00f401c8ef8849f093c12b8fea8cf300ec33c4c6798ce3fa2639cafb02291f5632e827d04ee4b7a33cc0391ded193633c864c8f871f543e1950a987301140384bd5a212561c1d54aff84c2099c1914a9d9d6203747ff4a959e0603547584a2b9456037406c8e9094573adc06a8f0894533edc789819d1f1d278e9b993491e2d056e0ab815a93670ef480c408984fe022416b498781ae) (ReplayFast.packedGroup 6 0x221443786d124fe189439e8ba69d1f19245b48e8d1d1e45ac33f95c09d1f19245b481c524b53a363248b8b8f3e2da25a4c34716912d2e5a5834717153a1e0b181e496f32d1c5bc4e7d8a2a1222028c0eb00a2121273dc51b08de147273cc1c702d2449c36b4e71a88605a410281e485630ac44254e5f9ec23f340c98ed89c1705a491f42218d1e08825ecc2a3053a07dc2a995970a392f365e684c717b12fa61a1834b17d1318e1a8904b18c640626e6c9f92b15303635295e496d30dc41b1837916d12d96352827705da3032324c64908c529e602b8a7890c7064c7b846498c920dc41b18b6a8c930dc44318b650e72373493f887110de450c865931b0efa19241c4888f16bd37361b18b6698d715d409a4b6586c62d72508cca316c9191603480a683cf1d2c0f388a50c8a284259bc62507ee2cdc1574c638b322a2261fc0c72329308683e9065212a3cb46988fa6981b1a3c5d882a291f702ac47d80ac97fb007400d8c6b025d2fd60ef8be1a88612825a6c6a329b647c47054a8997c22d341a38b94943f1ce450f45d9951217625f0c34b17f92eb600d95de95c30d1c5d64ac395c2060c5614b6183062f82562c1831589287e397873b17e9244e37d851c87eb57cc1fa46958726303224dc67f170100c623189c5143e118c24d879f0cfe2e04018449b98c6118e9be8a1f0f3e19fc23195c12219118e50f937d0f3e0d8c6258c3118ae397c273844b0ca6060461f92131842219c432883b110a118c15783f90d2a1cf424d8625098a1b42231c79f0ca62edc1a38c570ec61a843a1846306ea2b54654835116c237344894e6fa5a243fc4fd4e698e4e54921a2c2fb068931ae3438c6a9ccf049c08a4e658d1e0a6c2444e5f9cbe312a50fca1f0559385e1f0802698d70fac39395d694ef0364ac69368943f287c1b18a4f187d287e50f90cf06c6385c6108869119a31ac53b8bb699834a8c28a92ea98531be46144a1f9982287c3294e638cfe1e7c5c048e3976e2c545b088e3055d121e9468471815a43e41ed848508e21a0404184869cbf315c2d68c309cbb1a94a554e5ba8ce37da5fcc46b1bdd2fc60b68de10af9287e50f818314462fc45fc4a1f989631a450f8c569cb305b465b4bf1943e2fc272bc6a505da574272ac01d225a0b62729c6fd27ad30866258c212386315a728c0eb219e1432727c93529653936823850b135d32067d68c811d69392e7a18eb303263eaa723d66109412e265c48ebc9c8b1a941d64e43a0be34c606b8d309c833f0c76681931ead19ae330866b097d23f62c988fc97031c8c3b9419f833e40920d6cb811f5a06b47bc4b8796ba05fc5c34e3f8cfe4712719c02b254a1f02718c0fd28b52fbe378870517de000265fc6f10e0a32fc28e47a380020f3c3d14e2f86960d0c52e4dd99a2a1ca414e4c298de21c1c3828c289b2f0f14a734d6d8e0e316c1954cf59886157461d4cd5ac1e400a1abcc13053a0c6c1ab4b8397064112649d277118918fe31f863d00e1320e0fb8a9698b33ed42e78fae97bf196c33186d4979309fc6a74bb59e463f540ce8f9e817b02f467c44b9897255a25d8c47b073e12125c9cd052b212e4632e86650da92e0e82585cf20792e060d081a71f09061e0c3941729c10af625c80e50d8a0af210cc33304312dfe2a992ad004d2acea778ab296f73084649818317910ab6156865296eb4adc2864b718abe15645044b2b965627f25b7c2971b2d2db614a8d968fd303cc3f44b2d82b22cb2595c55d13e90f6e0768b2b07b52cc6a27938f0c3d2cb60af8f8290ab21548008f0b20223e246988ff28fd31fa414c8b2ba51a11f20cfcfb5033e3e32582c709178a2bea571d44b19052ace08e915694f7366438540bb81762822522c7390e7626aa42ad00101ae3c2a425c84b0abe1564598484b965a157459547a58f4a50da386c43708620f3236dc67129d20a02321c9cd0c8628c217ed3fb28e61b5209ace19026a33441ee865301fa060461f835f16fd04d670c8cd51ada04d417e8c5510aa311a17ec71d026a0bf43868c3b16ba3144272834b0db51c3609a944b0e1a2154567836f16b51c363f7870d109621562ac903e9097310c2ae92cf17610bf6a25944f18b2312461e871b0ab231749678bb4826b1c749bc819b289e04d434587790dda1c3407e8a4505fa0e245ef8a7b06be264a17ec3890dca2154425859d0e720d8c3c088c910f60d7c559932105fa4572559cb81170a4dec3a583f70c4a189caaa8b82948b38bc1c487390b461e04464887b148a0d7c5ca8b910e96586c3138b92948b2df45228cdc826b2dbc09a871d81fa0f7217ed331160904d61c4944f026a1674372886905fa2db48668ae306ce2dea17ec3890dca21a42ce873909ce48c43c088c916ea0bf41b08ab2826b33d438e813496df0e24a2787ef271e1c3409a859d0dca21a45b690cd24622f7a5b6cb6d06be2dba5b6c38906be2db42ac8dd8826b2dc409a8e2f86be2e1a09ac3890e72168c3c088c910920d7c5be813517212dc61af8b709adb3864668c67f03d90bf63b282fc96eb33445ba4cf5972233461b3896297bf33443258bde99ab172c546904687a70f4c66a855d0ab233d23d9c7b31f152b7656e8d6c9c5b40fc82385cf2071368e6d190049c57137426d807093f301b44fc4e2984f2009a712ce2507720edc7fb4e25a016)) (q (ReplayFast.packedGroup 6 0x188e7988f51066e3d6a30cd5e7168e176434a81951de50b3e1e181190b260d442c784ed0ede19fc3b382cf028e510c2a3830d0e16220c6cc80aa859f0f0c2e081190b2619fc3b386190d7203b464e82cf2bf5186608c950103b6164c33f8b8b09bb391436a42a7abfe3d0a110ca8919ae579a0fdc4ed179637b42a8411983f604640e481b31d5d046611086c9023207ec3598b8b0f420804112c3c30d021e8c3b3876f0b1652640458175171616f40c787cf2c5e04443968747044a34740da82a723e25a0a112c3510ece1e8c55f8b7913f61764494420183723ac208cc48103f6088435986810786137453c94551a3a507c8bf81b3272a557408c94d7170a1944242832d0e8e58ba0fdc2210d921a041e188d314f2515455a81fb028e06ec70b864883f708844698a7928aa347455a83c317161e843b7858b054e08043b386c90d661a040fd854d0c32548445080252dae56820fdc7a30786070c55e846f0ce207ec6b58d0b2a422f24573851084033224a0f86c90786188c2a6820128824c9455342018a9a1a0424492d10c0e114468692010e8e18dc2a78ae9044a0802311c6c90d661a041e181c3038a0b4c55e8aa70e8e0404a208622957b122455dcd0d0c912ad611088d31a3a515453c83c30d661a045c5939508e61204a6b87a1028a1d9c3b7858b0dde53a424295130ade09e4196927707962b9c3a385b50a9e165c557c5bd0e3f1c7c1b1837113922daa553d529154d234e26e83510d2357c469983bd0c23065c7d544dd88e608843598eb909ba0d445c583ad1c490cb62b793b684b30eb40ef422184b23474a2a822117160f0c196846b2b062c0416787a10ece37bc0fd94550c2208e2196c6810daa1a9434f823e84b32e2c110869111a61e842c5825908ea48d41968aa7853a1922271c747156109663408bdf17221b546958b9316321a9412c91350482138c11f48d38d0211ec5c886d50d4a1a7c3d08481246a0cb45a594fa8d231a445f0869104422e2c1e187a10d021d9c3b7858b0942514c0978131004201ac9f786a50daa0b3cb20874704791a46340847b0daa1a946e08b8b0d2211ec5c586810daa1a946e088a9a956522a110c3c30442010c0a288a928aa347471594d716b522a611088a903923aba454c22128861a0445486a50daa11ec25048a98442510c6e08b8b09421a4674b835103ae3892308c6a5171613743d0422197161e8434082210d4a1b5423584dda4ee1922110c3c32c1a2e2c308847b08ea088426e94552b062e14a9287a10c3e162c45444dd844218446e084dd141e5b32110c61108ea11ec1e1960d0d2251545c587a10b1648d411088a986e20dd41448aaf154e2af44b18ab511a62aea348ceb10c2211d423d8b8b0f421dbc2c59235094204bc0989469004201aca8c82212be20ef46754611878658346e08b8b17222eb4a2a8d1d0d221844074939509023a64aad854d170a01fca228411299a22a2308cdc11a5644a42a681710c213a66a5583ad03c91a463488b5b97261922348c5970d021b543488b8b09021e842c592350b7a1c7e1b883630e3e2dac9ef8b5a975b0f0cb068e991b822e2c5d68d2b2252153475b94531712494475dc5b312512eb674c8bad1b822e2ca55807f15713ae65c587a0975b37045d681dc9d6f162c3d04e999d323ac60e88eaf86a2389274ccdc1141e076c5d6d4ab1a56128428a812f175a04c2507cb8b0759184634086d51a561a7c50786109c873e7c7218f2297cf0b4cb6494da86633ff47588ff91fee40047c08fa91fda00a41988249165a2f9a42acb2d10a90dee2e7837a9a571a045ef8488957f2afc6954d2586e258c25f4c02715ce34923dbc5cf0f6d2d4e20380c5096e09e45a94b6196c230f25c2c6ed0de6153a5a4cbe916922e125d4c27717520a8239bc737181d176654495e70bb22d1a1a6c34d0a9516ce2d98a8899f707fc9e780cc96f314dc8ec45b3968e16ccaf34b4796f22d1c67d4c598f1a31642e781971d7934ee5e5858e9267173c800480983c607840a3938c884f34ec74c90bd084e42ca01fc03f007220247938f151e4a24cc7944e8f9d1e3ea2752cd59206e10948164d598852108c8174d3b88523a925d4d2f322560b4a5cad5851a752d4e5738aeb1ab2009a38fcb8517522d9c5ca871f26422d4a642c74719093ab67e781971db53a96211842b2171107e20f842521613a66212842d21692ade1b88ab6980f0d8cb188c0716d52afe5c485cf1d7206647a44ab98f9e4eec1d68da88d5717943554ab786ea2afc55c859d156d11961c7873b234e119274bd4ab2b55301e2ce8b5e97af2f5c6034e1785460884686955704f2385c3034b4386e20d8c5a1424d88520932494c9291e853a4ea2085509b1b3d1c7c3902d113240dc6c687da9d1f06547a04d8d8fa24f22632c73b18c907d60fa8d8c8d2b0e2434a4e8d84ba44b272ac2d31caa09dcb1492f29cab0b4c0749513251a3952631c27915cd2e9e7d781951e8d2d2e033823e85130a243294ab18bca58ba433d44328a6153a404c03f00723c6a3dbc4290f6d050e098812f2672050a368c18f00fe340a324c36315610f0e2318e8f1d1a0dc41e1835118c62d2c80c43c39d1e2da474683710c92165c2e283c303a20d447db9019151205ec5a1834716cd0f0e1a8918f20322d2c5448b7910120f0c4339163098a) (q (ReplayFast.packedGroup 6 0x2e2c4048d1d284606fc3d087670f0601442f385e50e0a1be42fa4809817e1aec5c587a10ece1e0c2c58051013a14dcac7830c8f071d9c07595f5013a21e239bc4a102d645e2395ce9f032e3de2016c02f005a415231fc0bf1716184230fc0512bf518461d684dd85da1922167c67f0ece0b3a064c1ed0ef25a345c240bf9d72137405f80c928aa2cc432440c99d7202fc1e184dd019219fc07481f1028a4e545c287788beb10442a840c9971602fc75c84dd01d207c40b483c3272a28e42cb85c1038a070c06485b5a89e2aba2a0d0470402404a29bc131025e0194a9144dd817e0d4469744bf9ee606647754331964e27a42fa4305a4c258ec12042cf8d7207fe0768c0283f73f240cb8ed483f318fc91041198d720f6a064d195251a464a05fc3c3023202fc0fc84dd0ede163c0ff80c903f613b43b38b8b03364eec2da822128aa06dc0d9823d24be06d41a882cf06622d0c0cc8622859f2a24af386951a4a1674721906e84430d445c4892904032a24af3859d197907ee27687672b125754a809599013a2e542608d9717962c9429b8b8e81930f0c08c84dd0b1e13b43b78767017e03242f28747172d03265c581f903fe08040fd80bf036e0d440ba80f50191087610e8ed681930324198821d83323d7a100c3c3023213740fc80bf171657548cd950100fe1f3c4048ab92afe1a9455a41ff8786046426e858f09da19fc3b381f9017e041443386f903fe1a8c93841ff817e046488583c30b1e13b40fc88670e8e01b4a2994430a9a1f3c20841fb86a23aec5c441f9840202fa07ad5e70bb21cbc39d873681930dc460340bf817e1afc36486b303f2046406480f51baa07ec2c7859303fe2aec25f41ff8e46038c0e080c523e639c45ec864883f707e405f86c90192128468d835128a6316465e84a281eb032405f86bf0d9207e408c83c303f6515468e858f0b2613b439187670dde03d40a3944303fe20943858d990c9107fe3b3872309da0b3c5e5870b0e8e2a9a07ac11903f202fc06481fb0b26163c68e86c9078607fc8f980e3023207e405f80c903f6163c1e186c91a3a164c0ff9453283e1acc5c581e501ea29ea0ffc4ed0a9a153c6f6874711b22f2a0fdc6bf0d662e2c1e181fb135e0d4430f41fba886514c0ee81df0a9a10d437181fb0a9e050e276814283f71bdc3a39201082219c400f8023059a1f9406640c9878604642c9858f0e461d9c10e8d1d017e515437781fb224214cc0df81c503860d4427685c10d7e1acc0fc8ca71106115c33881ff04421924064861084430f0c08c8593043a02fca2a81fb0d6617040e18b8b03f2155c0e28597044218dc2a04221abce18949ff83050d2a1cbc110865283f70f0c10e8d1d017e04642c994550dde06fc3b3858f0e461704364872b0a86382c0fd472b843a06fc0e281c30786515408c83510b1e13b42e08597017e1acc31281f9171614442a893ff0e5a08fc182861196860cc40cb88a086633b441dc8ec6860b2a24af38b470bb205ec34a89c911c64cf42638ae11849087608c83c30b261d9c2c7872309da170405f81f9094208740ec83310a8610d4371853d021248fc0328ca711060c1467d8410866308740ec81f90942514c05f86c9153a1924250944306a20a7431884770662128e3088eb286630d441de8330843b2e2c0fc80bf0d6604642c984a12886076c32480f59a1a2ad205fc0f503f204645c583c30f06163c2c9867f0e561a8c10e80bf0daa06ec8f995a2843b4c1435187670e4613b468e94552b32560c58081c7197e2f2c2a681e51566128caa78ab504391cae2c9872b1a3a37345ef8b9117262c6446c8a7b94f62adc76b81971f9529ee2d983bd1c812366a2194532866494c2a647838f0603d40fc811917160f0c5fa84a103a6514c2a688191c8a584a3c1c0f503f22f840ee461f8b66392a07ac119078617040fc80f51b9a2d6a07ac0f50232164c33f858f03f2128428a923716b655e403785418c3e192207acb8b03f2046425094430786076c2c985c10cfe03d44fc812b240a1ae455a864881eb2f7c5c886d501ea023c352948c89bb04642c942cf89da1bd48918ded0a3907e616786b30232164c3b381f90793515468e80e90dde21e20fcc1190b260d441e1858f09da1dbc3b382cf0d7e1b2435986252a0252cc5c584dd028e510c18695fb29d2596446c81e1156a4e441e495cd1c0a07e42a043c98cde07841c081190b260f0c2c784ed0ede2e2c22b9603079214746eb855705ae0d4415385b30f0523661e181470ece151c53d44dd8232164c1a883c30b1e13b43b78767059e1afc35986252a022e2c0ee81db0b2e17041c084dd061a53a4b2c8ab50cde4e4422b9603079214746eb855705ae1e0e1a882a704422a24af38b470ca65b2c3c191450e5e236255ad277075913763b388fb0a2a0274afd806900ce019491f812b0e8e48141968670859f04642c783c30b261d9ca598b8b059e1374a2a8d1d272a531ca6b951526662fbc0a2808301025b0c7088e9889bb0b3c08c859306a219fc3b39501171607740f09443061a137435c933e89bb19fc26e42cf878604642c9858f09da19fca808b8b0b820b3ca2a8dcd272a531ca8a9333037e071436a8bcb03f600746068ded0e5a44b430c48d38d2a0e5c9d78b090c962c7a30cc35116861864311819511433dec7dc83371f8d) (ReplayFast.packedGroup 6 0x27a6471800503d618624ebc6830d4257ec076947a93931e8430c492982f629ba489d0611ac23e82471c005031523663c3878b1a01186630c8f4e914311eca3148679fa23b740c98f668db31b5c36c869f0c8118565c886152df91f9600e80210fca029a412c06700d6333a405c5931c0216422ecc5d914dd1e4e07793668ee316441e185928da31a8435185cc8d571bb4489463f8aa617d2311d10f082117660bd8a988b6716445f784848a2303a487b44e39dc6065c7eb44dd881a14421e1d2d10a2a5842112c72f280e1d6205fd3bb05a602fca1e4201a7124e32095c06d0c8100161a88004823750642c940d99f8e06547ad40bf8e8e1aaa002c793017e0f0c06c9215091e1b4408d851f033600140d994e3036a55740958201125104ae7bb8f2d1f4e2d0477740058f2602fc1e180d9242a1b4408d800519122d3431f4005878603643c99455017e4854368811b16d21d9c28f819b24261c8c999863f288605a40e388e309c604ac89381f103820084069823d18420014100862281b3046c3c9877103660f0c06c968d0a9a2e141128b6881b302fc1e187930ee206dc97886d12aba06d40d9817516d2046c2d9851f0336484c6e684dd212a3d847cc8f1d1db2422c44c849700ea03644eb44dd997a579c40585d9217e1cbc26e4771878602fc5b4811b0f2616cc53c8d1d28aa1b443b892f10c7e03a4a6b814515011dc63c980bf16d2046c36883c30b661dc4b4681bd170a2e323b8d2132666380c4058e5e8b673474a2a87670a3e066ca218c8929c605a40e388e30e4604ac89381c110ce138c0108771047a16ca368c0bf16d20f0c346811b104a1b44b4688d903662282112cd1d0f9e089420848d9878602fc5b4868d104a1b44b46811b11b2238c53c8d1d28aa4bc431f94d7028a2282494cf611db23e645a08f1c91c7538c73846d1817e046c46c83c325e21b4246cc82516d202fc34683c30f2606f408d968d11432e143b9486789c6236242ec58f20911e4e1e180bf112a1e4a405ca89197a166c5a34793823602fc368471f866e416a08dcd250c9202fc5b483c30b8617043c981c50e3e508c89381691016217443395e7211e3d84b62811a90cf238c8f38b4290bb2fb45a4908690171a345c0471f96d21a3405f83c30b8617043c99455038a070c8bf8597104a322440590ef1caa1c7a412cb690d1a02fc5c0480b8716397c1dd8db48187030c4054793817e2da41e185c30b8219243468b810b7a238c80c46398c723eda368d04b0402406231fc0bf1c06080472f45b3800a30846b785b30c473f347cc8f1d01fe125c9b487c90fba18a444c908f1ec2514c849461faa0247a472e8d208c3306547db46119d8206647a745f587d61c9c28e45b98b4e167465c45419eea06547f0421d843a41da271c5e50e8e382a258d4491751090611f824100d63232186c6f30e021bec38284ed2c810ade34d82b6844b19fc3b387470d3e2ac2110cf411e863cfc7788d311e5d087683a8f1920e61e4c7e240f58cba474206bcd170b363312064d0030cf23e2c81f90311e1a3ecc07f8629084a035c91c40bf86a20f0c05f8221284603d406481b3170a2e2c362821d0ef21e8210ec0bf0d761b3c36280f5019208840d983c32846153468e94e301de07c4328830d0d962e145c587a1036e05d411293bb0f9e163c2768bef1796153c88c872d0e8e44d48a6912910ba0a5c25884451a4a138c10e8b430c4632bc0cc85cf1da5138eaf38a891142167427e4221971603d42a08b8b09c603d411080f507862e2c3d08767019202fc36286bb020a050c37c927089c7032405f86c50d762e2cac787a104b31d9c04e85b4819302fc12c80ef078603240a281f081930f0c05f80f509c609645c586c501921e82271c3c3017e03d412c80ef2846515453c8d1d00e205145c586bb0d9e1b145a886510a9a0c3430881e50c9235e45a986d0861b16d42f385e50d6a2a0c208425989c6128407a80bf17160f0c12c8043028a0c340f0880929b654046e4840313f516d6075861e861b138c05f86c50d762e2c1d682ed286e0c343d0876729d1096686f82588287050c43344e3817e03d4a2190df141e077a26ec73b179903d607a80bf078617042cb86c517163ae40f684dd0b690b76176809d2b4903d61a885f50c7e0f0c2e080bf0d8a1aec5c587a10ece1dbc30c817522fe0b7449484e301e90b762e085b90f421d9c36286bb221604140358065104a0bdc16e9270904b1d9c6bc92708c3319241e185f5171620942e086190b7a220c471cb431512579c5a38c651691228634a95e68c3320941e18b8b017e1b2c3d085f50942508c2768bcb219e06fc0e18d1d0ede18fc2e086c50d9e1aec30c48839106065c0cc8f3691073a6c0ca8ea690af35940ca81971d3918666bc86310ece215c15291350572446408e8619194d215e14b8477240a5834a7a92010e1618663968618904b02fc5a8944307862e2c05f87a10ece17d431f85c10d8a1aec0ed86490da318c46bc95a48beb0d441e180bf0da2508c07581f102d217d475c8a390ece1704404863f0b2e1b145c583dd0de21e948ca85b48da317d405f83c30b82202431f86cb17163ae441281752b1e39448ca82f329321b4401082392c1a03d480948258bea02fc1e185c1101218fc0ed94431a7d202642b94aa8beb0f0c2e080bf0d76)))) (q (q (ReplayFast.packedGroup 6 0x9842e082dd01c909860ed80af0b7a171c64583d32aea212c34a8a1f04da0adc897856084af1b2c36780fd0b96173415e92d1089a5bf429e842f078a159a097c5bd0c721e8469187670d8a0eb431882bb0b1e1134072c37506c62b2456d8acd01875b7c56740b18556041c31c87a11a4602243678d1b0ece1b1436586bb0942165c27b812702521454283850b219e52b43c684a30d2202c409781db2b7a039437e830104ae171ca5e95a5069a030c3384257896603144f140e581ca03f4192826100e2110c29e84b50b8d04be25185cb0b9a137415e820d04ae096c0974257841a128c19290f5025f1cdc1b18a4a81631e3459684a3084e0ebc1d6819b03b218c417782f105760afc51582570c9a02c496f8c6d0f621e9c3df87c50486123c26385c70a3e4c643a98ae106d604ba121ca2b1b2a3bf40cb8e908163009400c801d00e2115c257844281130aac69184a1020e03f404480b10ed21a8492d85930b223284340812904860c5c1aa870b04d61e1c369424381123892058c089055657c4250810701fa18e43d0867f1c4a05ac18d835706aa09aca61827d0162090a13ec2ab0112389408380fd0c721e8433f84a102d60d54a61826b0636348c1ab95f10a2a090e1dc8375164d022615583a3055657c469184a1020e03f431c87a10ece19fc323831702d60c6c51e878d075e0eb49ad936f06aa18040ec82a90d4a016c121826b04ae022416b88d7172219bc13e84a70b1e02c42898c6d0b8e14f46ce902b0e56056417344a7824e14548678cef094e137a348c6530e9a295a323c2ab0d21181638587870c710e8e3c786388557041c1d18b4b05561da4350925b0b26164434086050c8e4eec57f8769011603f40c7811129d61d3c19393970bea39ec14b8a968c0b0aac3b486a116960e8c92d85930d02191c92d87690d42164c340808b0b22041c07e818f2c5e2364088874f153a03d41938263272e2aea155cb4b16a60aac0828107104218143408a7b219e2b7253dc105167a1644b0587670d4a49c2302c5930cfe1812410c105031e005404686830c0a20844f48767156e5b4a410c2f301fa1b3c715930b02521642302c5930ad61d9c55b42ab820e0e8c5a58b53020a4ca49dd80fd14f6063c7419193002a389418b831b2c024d6c9b786050a2a20841e5837506c635fc55482ab15552d4e08383a316962d6c30887a115fe1aec33f8767152605d42cb87cf022249c4195832726de4e5c5a9836306ea2b7c1c78ac096a70bb410d8b53072d2d6e1d18d5107722a4a5a9d11900252d2e08380fd1a062d0c08287690d422d2c82486c524e12d2e1d18cd4968f2d0c3c7904896870f7470c4b41ad8a33d2598d04d20d617b476442ab85560a2c593cc6712c52b960f58a7903862b921f9c05d07e524463cf87fb12212c9600083cf0cce195c6aa4b238396062a579c0f10d62170425396810aa12b265648af2961308fc11c80212aa52ba623b8d2d04712af6a248dea95771bec9d3851d08ea164a55cc0fd03d217343688ab929d214f42038afa9573173436889e52cb12ade35d9270955f5bf430a951d172114b607e91210a6214b42bf8bc5155d295e3298a572d2205ec7044ab1a5ae477a557c05915f5295e3298a5716f638246fb844909f91dd607e8774954f305c1c18c7a94af396c32943978b7a0e5c34a8bed183e381a38fd32f1b650e8e0e8818a8667357c199871e873b0e8c1ce8bb687af0f5c52b4aa5aaea173254ec6811b8a19c254cc64117212a0607e8e528853151ca1d441f8852107a53dc6650cda19743234a538cca19745f84a478cde1994336865d0db62e8c1694a3d8a1659c251ac50b0ae90ac651e8d91146a120c1588862947b154c28d48639dd2218c7ee4a3982e64eb41aa4a0f8cc607fc70749e98b2616443478e7c93c712d467741118e06044493848fb8cfe16d436b453791f6433c29b48e38d661afca7448258d4234823f2c5312df91dbe36b95d10d02575239bc7370666278a39bc9e91f09100e7178a3d068e291a1ebca5d0aba294a196c32d0e6a1cec552432d94ba1cbc530430d8c2a1d2211ecde107ad04c62e691e90b2504be8198f112076537475f41078c92283c3b7873716d21a343b38403000a1e7c36885cb0b9a53a411e8131025e01b40328023020e029caba844d27a6134c4ba93470a7908f639b80050ede2da43cf85cd0806172c18687670d1a1b44a748889288607ac66d90cf0e461454a29825907d257ec41287e509ba5644034936d065a0ebc11e82d9017a2d0c7c289e920151dbe0028b690e6e1a343bb856b08f61a3436882592ba11cde5b487670806238c00281eb1a4628e43b787370b1e04c4b2080650f0e172c2e686d10a86113426984bd0d1a1d9c8ff8c928e6f238c00281eb1a46100c2838b691472514ca21879f0b96173439b84dd0f3e29ea39bc16b0e6e0d5a53dc72b000a18c41d884a31c4a43c405e8b4313d30cd47f8478b803a005400d827b1645100e50788e3000a07ac69f84a116d21d9c34689e908061e3c3c585b506a200140f58e2488072da4471800503d634fc25088890d1a1d9c2e585cd0da216d4a7483e92b2229ec2c7848108e62e7c9e9829b2dfa0ec4b45840329da389253dc4a10d1a1d9c69f85b5000a433cafd936d075e389251cc8e3000a07ac31c4a0f813a2da2167d341059d) (ReplayFast.packedGroup 6 0x206015802d039650ec250402d826200ac016810701fa4b5c4188323064e0c0c0a48065010202b414a80888103041c07e802b10624b5c1938303115a00b40408d3f27aa11ec23996fd0b990226015802d020e03f441892d7064e0c0c0a4806510f21a941da8e248103042c995402d83164b5c250402b805a022401580a90d421da42e280ab00a2202404040ab811200ac08380fd04ae02a405586810ed202fc2c88d3f025a020465594db25165b0c13b939108da283c5ef8a850f0e0c8205fc0890056041c07e8257015202ac3408769017e010465594db25165b0c2398a85024e34fa05fc02b0ed20224350810701fa095c05485c301561a04a7496a303b61b5c4128791039e0f6c23c8c09120234fc9458a5316fe146402d95c6815754042c98081ad464122016c089005602a408380fd04ae1a843b493d5005a03ac43c868129d250dc17683ab025d00b6016802b0ed202249ea80a9020e03f412b86a101021a0436b878f025d0206040802b0ed2022435081f4810300ac4d9878f1c4900b6015876901124f5405481070d4203b40e783db10f234fc34180a108f2134c26d8c090102172428f87450a5a47b4016831f0f661b9c0644081820e00ac3b486a101120f6c076887908f24a8c23e827709b6134c0508683251602a40e78d3f01fa049c2e4874524c64c241d28081062e016c320891119cd02a6083807f0d421da407e8d11271a08043a7878711c21dbcaf580a9181100ae09880bf0056022409a80510d46044c35288a8814b194c0c082d4805700ac09a808903d211cc05296c32c710296089802b026a02240f4847b090211cc34080bf020e03f41d681db2b7a52aca6d807d0d46370425a967904fa09ac9b7936529da1bf438489d915f500ae09a808903d211cc0558113005617042de8e25075a5b0c072402b826a02240f4847b090211cc34084590156044c0cd80bf020e03f42ba85c7091e1a8c7279575050a5b0c64580c7014a0b2433c8987061a019442a94f31d1e0a9c5d38ea50442094c01584d0850b53a41d6827d03b60c9425a8b0484fb399436d41e98156163c09a40ab826a044c05f808901561a04867847b0f421b5c07a86a50c3e522a055c135022602fc044810701fa54040ed80ab09da164c33f8773075a07a435288792c2659649ad8ab52d764e4430b872904c33a3c1de82a68157022405585c70d4607d69ad8878815704d408980bf011254040ed94b3020e07d41d686a510f2073cb09806904c21e8447186bf0156386c2e3845324ed09860e795d111f62b720fad4b3020e2724193867f06020c0c1d685c7150e1a94b429658826b044c05f8089026a31ac2e081f51012076ca2e95f50d021e9482441f5822604d463585c10112041c07e81f50d021de413094ab29b65b0c13b87a1141d098608380bf022603f40fa86810ef20a120fac113026a02fc69f8089020e03f4a808b5703b61fbc130412d802e01640964135817e044c04481350b8207d4075880903b6517405283ac83eb044c04480bf026a17040838d3f024e03f413e868105560104a5580e129b601f40ec8be703ea02045bf42ab817e044c13e90cf050b09840ed427d8226022405f810701fa54045a381da84c31fec8244081820e4a2c09380fd1cb21fb4890831927220a7c0408cee826b34fc09a87ed05b6171c351889710f1044e08982610ece16446ef405181d6014443c426181124f5408980bf0b2e16f41d7820d15160cb467c878111920d8c43d8a6714965bfc5374113822604c63b387a11bd1044e0988113017e022408380fd27aa09841768683076216d410686bb0ee634a2130c0eb2bea4a345524131822609843b387a10261098605f808927aa0ebc1068d29219e1b4443c935b1c4907f600f951c83d31ae40e7c0ed08f621e2089c0bf0112041c07e8ddf27aa044c07583af041a073c3f78d28839f4a3436884708227041c05f8ddf01124f5469f812701fa044c1d883dd025f083469441138b964f5407e86a5022607a409780a500ce173455c865d11720b5c29e840d03f904be341928b0d4e5b0a089c6a501da0f6c43c93d30b9902fe044807f02ea041c07e83070b2e062c0cd81d1039e04bcac48d11271a1f3c00b83030e9e34f44708987022616442c787670cfe11cc240820104c2147c890853d017e0e5c7a28d8d1ab240747838f8523de0022130c5c7155e55d2089c08900fe041c0978d110f9e4e3400b8d3d02260c0cac482610ece1964330828484c301fc13090cf2c6d098608380fd0b261e848f494192242171a097c107016303f45a140898556348c250810701fa02c412b8ca10ed2022409785930b221a04093851504c21e1c3fd86cf0e1656f42448301150909861558638825f041c07e80b104ae0aac691812f0b21095e33f84ca825f041c09783010dfa0aac04484a1025202c46918507295a128c285878d0a2a049c35087690746472c36786c504ae15442c9804719d1095e6918257257a164a12bc6712ad20ae4106873707ad04be1558107094202c469185070ed203f430240b1820e03f415586390f421d9c04486c50d961b3c16f8d23094202c4097858f04ae56f413e86fd0e120c04181831901662a14aa7878d091251042a8826084fb0aac04480b1025e041c25080fd0c721e843b38d230b1e095c0ed85bd0d8a1aec16f8a3d0f1a)) (q (ReplayFast.packedGroup 6 0x178c2f493510e0e0cac001958f0255000e06485e30bd24d44383832b013a0d4464a81d70192178c2f4935100661c1c195809d009e04f4176835107ca179433488b100020f3c6388283005e02046e78a7f00c2056c22c8003007a37946e380a90f6104f6383832b18ea1b2c3668bef294e072c14440c98cd2195c09e81f70546048c06442018bc6258c2f2895112ce2594313934e83ef04f432f865703ee048c04e828a83ef04f432f86690cae0a7c17286d4827b379c364813d0f460a1c2c9413d8bc617942f481f70c06099404e8641088204f20fbcbfb0cd21c1c32b829f065653ec095c08109fd02b6334870717f6195c14f80ad065600041e7865f0dfe179437885b32772325413140b197de00041e78e3b18562d22035c6570de20802019c06b0cae1bc4058820100d604ac9968107016200ccab881f704c6071c64a41f7a65a55c46bc81d707d2325400d9432825702c403580332ae21c1c0e38326816301ac01980ef0d6255c46b980b10bc617940958107265a08f44ce8999133626243138e3703ee369a11ed57116a232520ebc5e30bca267c4ce89991336262443b82ed12d904ae03580332ae21c1c1928c5b013a01ac2f185e90e0e00ccab8832526a21e8c19387930386075c55181270b2900ce019812b00d608f4127809d18b602c438383250a6e0322127c0b1047a01cc3fd81d4847b04ac03587070de252c412742018d9e1dca096cdfd051a3532095c12b006700cc035412b80d602c4100809d18b604ac096420180d602c42f185e904024d44592420180020f3c09587070bc60cac1008c95192e2662100c34f027904ae38385e30bd2041c4539351065504865f78200816301ac5e3806d224e1b2c6f3406b816201ac0e3812a80d70484058806b013a04ac172816ba97252c4064412b8fe201ae2f185e5047a02c409085e50bc60ae40b580e500d604ac88542b981620484142809d0c5613fc07280b102d705ac9f54285813a178c2f2853701ca05aca7680690c5e162c0564121816204840e382850fe10ade22091b28557178c2f293a900d253b2142c2a7024108f6a2a8d1d0c81075ea2b8b24824302c4a5c86690cae52c414f8adc816308f40909395016104860908657013a197c14386d502460ada090c23d024205c437c865f0e0a195c6f0939b050a1b5457991fb14be22840eb42858cd21c1c2f186570bca1bbca7683d904ca32545b4829f04c7267c1bb89508447560c36a41238e0e178c2f4828504450486155865f0e0e178c32b85e902420c9c36a82b90446013c68a4121847a0aac32f865702e6378415c812128c2098c09142b98cae197c36a8669053e0ade17280c8855708f42f185e5088253b4a5c428b809e1b52058d17f016108f61458bef0e0e178c2f4813d013a08f41938107044632544c8899d13325b1452c8e76847b1c1c09e809d0516048411e428b85160a9e68e94550ddd0a2e09e8287813a52e438385e30bd2180c1959494850b0484193427d8712272a127c26726c9090e694894d06ca24f211ec32b06a1088632f86d484031c1c1958c95131626444c485f3133907de19a8e1283eb1c1c1928001079e178c71a8e811bf22a441858b63174907a600085e31d12352c2f68dfa83af1be437f81c3037e359a0eacdd1076e373a0e5cd8b062237fa05fc287051634da035c70700d602fa064cd1f0002178c064415f944e0d944e3413d97de164209acdcb01b634d2097c32f1d1504b63838001079e178c19584ff013a325c1b4412180020f3c32b85e904c64b7a089c00503d5039638385e30bd2027462240c99b8e34d42f68de480c71be438280c900c6178403e854b15061b8a064d4a70df2197c33387050bca179c2a7951d09762f0c9aa830f151d02fe1328325221502c637c87050e0e1bfc37881eb037e2b92055c4fb024102a63f58823027902266ed81591b1d00f601e803b1b2502063e68daa807f0a6c36d402d820e03f401682570d421da40158b23007e02042e1943b008603f469f80510b22164c340848529d208f4a0c87090aa607dc195408181fa095c01f86a10ed2010c96b88311a7e0c9c1808303029222b4032880b090d00fe25092d70b8650ea016c131007e00ac01681cb0086041c040808902c22c8408180a90a6a15142a3853f26121ca418080ab219e380456e40ab81d603f4afa8879014e372435e86b7003e02c4221954f296d02a60158107005a072ca1d808981fa34fc02886550d761dcc4e4408180560204590802d03ae041c054854701124c22054c02b2876020601f802b005a07540e58043020e03f469f808108e612044e490cf015215142e085470a7e2f142de870b15f6556407240a983aa075c08385c70d4655d46e093ed01fa0c8c69c8a46810300ac016803f03ae041c04085470a7e38949ad831d10f256140564081805600b408381d71c4a05945408a94807f04c4015802d0396348c2508b210a0e1454021810701fa02a401f86810786171c2a28547178a1c2c57d845109121b3c31c403f815200ac01681cb1a4612846ba878d164213dc283851503aa066c08380fd0102147c2a285470b261c2c394867f0ee65a2c18b8c6d0d9e1b2c68d84a31456107c01f815f049e1ed498c87c90ea6090c2498f10815300ac01681d70396348c2508b210a0e041c07e80810a8e1c2c044c3171c49) (q (ReplayFast.packedGroup 6 0x73a028c00100a107fe00081fe82230004088432d80022a72195c00113ad00ae000802a865300045fc402d800200b2190c00116c90c7e0008b788233000408c431d800238fa188c00117610c3600084b8861700043944305800238c2178c0010fd10bbe00087a485bf000470f429980020a6216bc0011bdd0b560008e10807f000401f42c980022dba15fc0011be50af60008d2085770004afd42b9800235f215bc00127ad0a6e000829a85570004b1742a7800217da14bc00117a90a3e0008c4e851b0004938428b80021ee2144c00110610a1e0008842850b000414b4283800229f201ac001006902ce00080b284cb000443c417d800205f20c8c0010321022e000808a84c700049e9424f80025b0a126c0012b4908f6000831e84470004aba422180022462100c00129d107de00084a483eb00049c441e9800253ca0ebc001096d0756000831c8397000436341af80024c22087c001021d06b60008900834f00049ea41a380024f6a0cfc001273905ae000848482b700048e2414380022312084c001021104f6000853c826b0004890412f800219c2096c0010e15029605289fc825726940c189dc824b1cbc39d89b4819705440a7801b00ca032a091c64b14c104862db81792551044e2db872f0e1e22343d740e596da5642064c365131502fe1c68a0681631bd437e814323e902b60bc8a048153233cae240a59352060c4df409d8712268a04ac1ad033d0226537839b14b902160428089034e06bc77e4089810a3ed40d18f0e810b40946dc8fac810318d44df40738be20c12035d1f11565018e2d58dd280c3588449540558c9213fa027c28f1905012e6208326807b1cd41a440399b520782019c71b08c1002e02085ae800716b4658400180aa000432f86570006508c1114003800201545fd91f28003000c02a8001079e00cc6a28039038e000c7408001079e12346a284591ce6015433386570bca179c6c184fb02ba225c3118e6100161b3c027804b0d6a01f4648403980020f3c001803c8067000c37f8c2900aa00040318e81006636046a4806108ba071c735403380063a040008e730dfe30a402a8d8309f600cc01c8d4908ba39ac078800b0d9e4ea4a438d15012900e60018e811ce600046c1815d084a0154074919b2a0236f46b4803900d6002c36793a91c42012c71a82551c6501ae02a9333013a03a4001865f0bc6195c2f486d527524d440fa406380061bfc614805517f6018c6c193c3191204940f840638006018c6a4800100d6117427c8e6a80d7000c739800109f6018c6a486ff185206644e840638dfe015432f83c880c3000c37f8c2900aa56d46de8197092901560018ddc809f000c00080550d9e0954710403d89f23512019c5e30bca321a005ce850007002c53c80028017000c02c8057002a01740308033013a00f48d9857d0afe162c87c8d27009e170464e800a807b00cc04e800300ae005487c804f007900ce001803300c30fcc023804500861be438285e5116e24c45e18cbb125d00ce0308003002a00cc1f4804e80c3000c2f185e511f223dc47988f5007a1c3c94987310c4e155c9f9404f8006016402b805b00ba0044315403d8fb20fcc02380430bc6179447788f711e623d43138084801701040238ca507e6178c2f288f711e623d400588ec806700cc00183f300b2197c32b86d50ff652b40ea403380060fcc039400b8c4e1f1a001c00b00062d440058de70d9e002c027809d18b600f4030800300661be438394a700c60c940a18537006207a4a2885ba80c7002ca578002809f379c00586cf00c200cca538aed1bce00cc0058061294e000ca5787a10cce178c2f482ed009e4d444f4404f8df2197c019879d00061c1c192814300620eaa01ec061001600cc37c865f0cce1c1436586cd178e1e5421a854b097604ba005c0030016071c32b8221054e002e005809d00c60b9401e804e80c700f43f84061800600cc37c8705146a46cc2198d750aa900f600182b70006002c14286570de21dcc36485e3026a00cc37c9451013a17a43018bfb000200bc32f86670e0a529c3298181007a039464d83ef0a9612ec018832f0bc2388c7368e751bf602245e1824c807b5254a5c400b800600f40e3800b164900f6005803d009f05ac001403d801602946f3400b8006531c00185290b22013c32f86570daa00cca53800328ae1be438280630062050c2a581270dc6002c5414003800600f4030809d18b61c1cab88329284607ac002812080c30184001803d00020f3c33386570b26122436795710e0e2034194942301610186001803d0cbe19a437f8593284616ca01ec0030bc6018404e803d00d6048c67180bf0e0e0274054403d8cae027432f82e50079018600186690bc6195c04082a300c2048c67180bf0e0e02a6091832b02260802030c08100c202963648b2480c3195c001865f00c21b5a040c65f0cae013c36a800301d21c1c1558327290216445f780ad000a5a02035c2a700050186a2a8a2e807b0a9c36a400380660324001803d114e018404e8c5b1ada01ac64a85e30bca26644cd899d12a2189c096406b813a35b462d85e30bca01ac1a78bef294e02949a7828880c303240018de70d9e2c9201ec001079e1be432f86670e0a179463a86cd178e2fbca5387a3086a194c0c08ce518ee152c25d8b9b19960fe464f40038192) (ReplayFast.packedGroup 6 0x20cc3f182191132050483d90691eb20cdc9e6850b2726415c0108109287a1d1c2ba407580da3f14006907902e2040c7ca83fb00ea147c2939075008e10cc409952d0aee034c01885990b4241ec0c3850b071501d6057806d001a41e40cd8075013310f421c8433043901d60818f9500da3f14006907902e20fec0cd807500e2560c0699077092e4da43e4907b0fba226408f407580da040c7ca8fc501fe066c023805720ea126403a87df084a4ea483440758f9620b4a8194e508363b3c83b82e520e501b6006907900da3d64a7c907a80db06d478c806d20ee125c6b781b720e2003483c817102063e541fd819b02aa03e42349075008e10cc409952d1d9e540c3e487d30fba04ec10c851f20d215ec9b684f72a5d01b60db9071036a3c64006907902e2040c7ca83fb01e210f4014cc3900e2415c16982b3041100360818f950336148c07b8fc5036a06dc78c800d02d205bc7ac88990c161f6c3ef90770f7e1f2c014806d1d9d00a67ac90711f2a0fec0cd807501aa540c4f581a9091e0aa482b89f908b202645748004801b347453c80f71f8a040c7ca852302b200ec1fd80ab001a07c4a6b95b5038e034c76784f720ee00a43db40f782063e54291819b008a41dc029c1031f2a03fc31487db0fa203c49d481c720d21f047ac40458a46173c07b400d80a606dc0818f950a4605640cd80ab008a2ca409f87e310be071c9cf800c808b02aca7195b5036e06d41fd8e27110232cc8288251048a41fc82b80450fee41dc2e7803110522af458440ab836e41c40da8f1902063e5429185570b2e0fec7ac80f90c1641dc07880ab00e230e41ec905705a60acc48b442582063e540ab819b043204ec8388527038a41f220bd075082e12440e1907c87f7515480442e5991e1a8c172415d8fda3d6208fd1b31eb102ae7ac8419087a10dc218907920e6573c83a815d0782126429083fb10561f4408f80ab03670c1c0024103822e3c640b181eb03e2040c7ac81b31f8a06fc83e819b01a603a40788ecf071641dc24b950510824da483d907308b2163c3e484f70a121f4c83c815d1669045e0b18116820723a47e2810302c641ec9e693c30a2a41e496b87f320e6066c0dd907d084a3c640f881c701d241dc767849708ba173c53b4461821606cc9534457a95249a478c8d6f091e53820fac1f52719114ea80819f29b50b9671380ed08f20992036c06d1c4e41ec1f482e511421006341833487230e44200442b9992095a20fc36313b9104e157817b02fe252209cc0ff066e04e20d4c1a9066e1c94a1c433b86761d44295410f821e46aa1fcc1812b5d0f7638f889887b3010c8fe4151821e05421e5c4ed0e460a0a1e4ca4f2b5d0ee64e9836318390d9e391891c86af13941a7c59d14210bde34f863728990ac615885f313120d9c4a942b193220d9c4ad4239930607ec4b8864b12dd07ee4bd8983069e25f411c89790aba07ec4b7874112e20bfc9fb84e706ae484c4b986eb2462176c2ee886512fe26044288637143508e611c81fb112908e64b88ccd075607ac4bd818b07b23eb20fdc79f06ad068e3848507064d03be002819b005a07140dc81c3037e03bc09a82390ed2496c35085c30b8a164c2318dcd03460bd4ab8912704ca07ec0b483b70efd068e9d2925b0b261a843b48c0d0d0603f49458df12b221e1c1e482a304f60ac40d185531bb108e634182f72516515468e8c0d255e234c11c842729ae05a40a9c15301b30ef406c42f79a3a3034a119571224e05a41918327043608449a887030e12234c6da86bb0f420a149c794ef1a75054e7a981951f7d04d653c802c81df00b453c802d2d2e2b7401694551a3a04d40e1800501fa095c33f877302a60ee489380ef05ee2d4436586bb0d9e350c1918327246a085418183cb21fe33cc2e343b9805a07140dc933307720f740cb83b7077a3b221eec3b7083d0ee6999888307f205a40f883dd07723ef21eec197077243ca1e5c6fd0cfe18dc8e4926f286a17f48888b1882a7001407e83dd005a515499981c5037206fc0e1819b0a3e17042c78dcd09ee13b41e5815302d2350c1918327110647d42f586fd0bf21544894860910ae0edc756886708561d4c319882f0ad90f2e6e680fd04ae4ccc89383cb0e8e4fa487a8452879713b407e82570ece15446f68bcb06160f2c209916f08a70b4c469842787f2109c7648ea11d2a34c47624427832e107e1de8fbe8827584c35288d309c62cc41de83f99da2065c7e34135805a4ccc00281c50372070c07e8171196e51549d2968d2846170c9cb8413026a0f742858509246a350a09ac0fd08261d9c33f83dd026a2e04285850906061acc4418cf711a60fe2209c7a111f90fe61de960887e7093c1d643ef9a32273a1f2ca45155a28321edd6752a12104a1ecc17b02fe24e21ebc27b1c510f4e7869047034a3eca1e1c1dd03be0ea406640d1812a034404240ad9a32273c0568c60874f273c1c189b880070fe400143a381fa571a1d0ca8714a2009a044c08907420e9c537412b825626ea1cdcac315950cae350832b16e50e5e5a285f316ed0e3697b805486d7270c50a864b13590da60bc892886af26141b2897085c3269c17089bc869f25dc4b885f312dd0d3650489ab13ea17cc4e0434989da59a2168d21b05a20a3a167c133140d000600082ce866b00043c541cf8002))))) (q (q (q (ReplayFast.packedGroup 6 0xa646e08435035a02d487f83c50e8a38740be40b58ed20864341833504c61ab422681410b8a27ec07b829b027e06b414c8dc1086a189426983f704da24d40c38897254653b432083251a724fa4a2a8303270253545758381006202d4087ca9f06f20d8c63c40b5816a0d1c6d1849f0b9e1b7205ac735016a0de4452881511562214087860d06c62c72087c10f055d02d645287a9102a22ac442823902be02d43079293021d06b63b48743081206b4581421d868e0d0c06a4209a50e08220dcc55d037108660d48adc83735a9491141a98b8a10aa0c3c5c502024e840c381a90f3e30120d4c5c502024e843cf85c50202031ca518187182a2fdc8b38bcf17fe06362ae8599246221948b1885110de1db49bd417d82aa2bec0be813b050104060c385c50d5a1da408081b9089a134c34091f1126a27ec06282090f3e304460282192a121d1420381d303820634244848b0b2213b4284854e831b2c1c34b8c15177e0fdc01f81a911aa13b4605854f0aae06320d4c697180a30541fb8beb2d8a06a40c68155181614bc9da84811c5908665838c110d2e30545df89fb07ee1a042268e6f21fe2fdc01f855d031a302c9da81a8841347c422686ad0ed222743cd91e9242a09a49a182991cdd06e62e2842b030e2c1c0dc87450e5a086410e84f70b8a061c5fb8c15177e066c60282090aba21445ff8599218a431c8b88a3506c62e847bb421d8372061c58382190e8a2fdc60a8beb0ab615d42c690c28433061c5df83850e8a2fdc60a8789180a15741048851043215d42c690a48433061c3a28bbf0e5a17140cd84f7182a2fdc602855d070a2ffc2cc83632156429c8b88a3517423daa104cc05179e21949188bfe837317140c39451177e0d8c4db41a986be2d52080c6ad0e8604040d4867d0c6e186c30e84770b0d06a62e292870f3e061c0808bcf180a30543a186ad1816176c38881b917fe06a4202863b081a4c1427694d90a961b240b38b3e8353061c5df8bf72462140c43282f9235221ec0d441b9982a302c5e78c0507ea2facb62850107aa189498285750b2a42da080c5c5250e1e7c0c3941d17ee27ec20483f723e203146028c15177e24b43a1835f16aa03f457d810118162ffc9bd884d0e22228c0d4410199b204020d4c7430e6615743a587590c4a0d048e484770649061e1b28379134504e634b8138827f113409f415d8b3243020aac0fd15f604b20a0c68f04f204ba09fc68f025d04ee347812f04f6318a09cc73f04560d4a08fc0b5035d043e516835d1a25040e082828c81ff166490f40fba1fe11d44a740f7846203dc5b489cc81ef2da41b980c881ab2d9c1b1899c81a707ac80c40b983d60ebc03140af88a2006c1eb80a1057d02260448aa68157112460d4079872a2f02006c723001a095c2e6400d8e461d9c2df800d027a15140558107101e07ac057400d8b7e19fc668858b09da1c8c3b38079025a1d1c2a381eb075e00b4407820d1b5e0a1c25588891f5a3ad41368d5307de003422f845b07da104c509407999a216fc37e80ab020e01b403c858b0b2e13b439184f70a3e1d9c0f58daf0172154414492d7075e402c7a282cb1f5a40841f7800d01f62164940834b118e26544c5914325cd02e62df80ab03d614d4057c67f0ece0ebc1a8820d09660c3471240ab812e02660f5802c80f316fc083880e80db2714b60806d2da625841b089c480db1e7c156404d809a32a40364075a702153a036c37506c62b52029c10f0a764b0a026c18b18fa07ac65e83511f5500a64a3836314d500364ea89bb02fe24fa004d00903d640240cd81031f2a003483e81b9038607147e28f1920e203fc014905705a60acc19b80090f921f743fa82191a0e27b48348f5920a20c6c00282388013066c0818f95001a41f40e181b91f8a071483880090052415c026907902e23c64159851f28d635bca7e9076809b0cdc78c82b30a3e0564292813920ea1f843ef87f90f9651ac0268d6f046641dc30484148053003483e81c5038600a411a80090a3e014c036939b20f101b600481031f2a149483a83fb001a41f40e281c30052512489695210da5014e01482a90012040c7ca800d20fa06e47e281c31e32071401d83fb0336106402990790a4a41d42188435085e41dc83f90731ade00bca3587c92a72569c83482511d1a41443ea82d880a7003483e81c503860fec0dc8fc51e3241c421e8439086641dc83990750782549c1fe4029801a41f40e2907107f608fc8c788d28013003483e81b91f8a070c78c807902063e5407f81c520e2066c00490790c521f7c3e5802920ee35bca72943928d602e483a90570552123c21d800d20fa06e47e2819b02063e5407f800920f218a43ef87cb03863c6401490771ade071483880792872415ca3582a920fe4c8c23b90508053003483e819b03723f14004805320f100260818f95001a41f40dc81c520e2070c78c83fb033605c404c800901e200a2004c19b001a41f40dc81c3013205c47e281031f2a0fec83b8009008e204c298952d0af64444767806d20e611741dc875b24262b72036c53108ae1e143e48db71eb10026006907d038641dc6b781031f2a06e478c819b20ea087420b841d00120572006c1031f2a0fec0cd8e27001a41e40b8806d1f8a03fc03a8f190082038c52a81c1102601c483b907120ea10e4293907329fe) (ReplayFast.packedGroup 6 0x3fe12580ab007a09cc15f80ff18610afe3878ad9007909ce1398c68849702ac0cecc3518ba00f428f865310b60abc3a192872ade1722055c03d02be02ac5378c5d253221ac3f38c5d02be29bc2d88bbd13960da40d840ab833a02ac634419d833a057c01e870f243e22bc15f419d98be0de44e140ab807a02ac0af84590b26157428f90c329964122055c03d0aba116405593a10b2e060438791c7243e30ba0c0c27318bd02ae2c996be807b116401e818129464854917819d18be31a45388e15015627320cec1eb03f6116442e418198a2312c0c08c3b0abe15d401e8c531382067408380fd04ad06769d081eb2089060601e8e6318a500f601e865318a2528c90a922f14de317461a8597126e2b5a01ec6770d5e1c3c1be94a30e8a485491787970b2e0e041bf892512462edc62b969100520fe40c08c3124461cd422493f909da22f445d88b50dd220ec402887b22c60ce401e95b125d2119c125842d099206721bfd2c9117e1eac1bf83bfa1c629921bfd2c911821eb445f87ab117621ec3878c23175e17541a395b1098a572c1df437d86f227020ced2e9017e155c099819d0aa20fdc24e427388b238541398c36822716848e34063962608e40318b11162a16642738b1b0aba1cccb4785d3069e28ec4388b1f228648c40808b0b016a2c32060c1790b05018e0318b1f01822c740f6811283f7170c0c5800c83db1d14a2885c30131044e03181fb163d018e58a8113161a1dec03185c126fe0df4a2a8af9255e234c58d834703da42121bec77b11a6044c58680630b8240940f6c59d1625018e11c877b14760ec40f5802d00c5044e0608b1d162a044c58d83ff119a1eac2d3869927be5bc41e08b0e8227030458e867f022607b4587411396362c541ff88c910f65bfc57c40c1962a030458f837903f50306060837d15e9030658d872f0e1e2c4c47f84e10b3a08e40898a3b06fe2c5c3399293103e22d458690cb0b8245ec15780c12dc90dfe11c8b1b0e5e2c4c93c8b0f0b3a0f5489c8b0b06fe435c55543d596360ffc8bd8b0d28020aba1e0c58b16150df61be8238874300141b88363147d0e2e4e189bd23ca26fa1aec3c916e22caa1aacfad032a3d121a9c0d506870d7c4e5433784f2581212dcd9b21ea09dc14f911504b60e8a19ac05b2d090c36808900f0b9e405215cc72f26364d5c52640e781ce0ae2174c00504dd0b9633f879f28150b4e17282d319be30f433f877906be03f45be42e599ba0b941748b7d01fa095c2c842e986be30f2172cb6119c10b4e1b28c3c859729b450a40c1881a0302162c6650cba039c0a142b3901e0acc121419f80b2067a0f3c70f03cd0afe2cc802885671e7c24d894282ab0d449ad938f0b160aec151400b8016055209dc00b027502be00580ae8563002c1eb42ad80160e8214dc00b0c7d07e600581f88513002c5f4428780162dfa140c00b18e509b60058e1a84d3002c6e4425f80160ba2128c00b1a79012e005804a848b002c2fd4237801633ba11ac00b0b5108ce0058454841b002ca96420980162d3a101c00b15f907be0058afa831f002ca6b418d80162bc20b6c00b15dd04d60058aea80e3002c573405d80162a6a02dc00b150d01660058a8480af002c2a940478016447a013c00b004d010e00580708083089cb06402b801614540938ce880331da43a281af0b2100561b183751599004680289331ffd002e53c805700b2016c0088203002a002c02c80570082010c02d805d00560c3c449890e802b04d402c805703e228741ec892d008e0104021801503ba0c3c00c8029121624342ae81ef120a05b40c6890880230174008401788c600a200ac017002a063a09ac1350015080e0058043008200ac0ee41cd8d4204ba00cc041008600620d6c00d0b9506a6875877c82fb1ce444841738e5e33b20b6c935120500660ee830f120d002e02c805703e205cc1c0816d11f21d9c02c8057008e006402d805d11ca002c346817d21de4c2cb698a750eee23cc37688f711b6087402882fb0472250438c88f482fb05b447c879f0c59014613b829f054a0b14028400b8c5a23940b9805900ae0104021805b00ba23dc1aa834702fa1e3c7828011001505f647b816d11f2095c24d88eb01fa0ac20b9c017002a29e40c7804100860834ade88d080071574001416d86ca23aa080c59b23410306982844122a2097c3a386a92c9604044ed816700e205b426095cd018224520b6c10113b6059c98287470d52592c220915104be13640384101a60a13b49b884ed09ea1c04379930522a2097c3a386a92c9601940b9816d02e206a425d84c125c2196c543823702862ba40be81ad28a204042c6821d202506b625d865b173a1e820d4c4ed0de64c14a0e86c90d8205f6912858d2091057e10c83a9187d05060d4810f030e17140d486ad0f3602d410c876902820d1c34191f7057605f480c8e79036e397a0a0c1870b8a06a49d086ad0f361e5437e8219016a0d1c1c0823901ee366c0a082ff02fa48ec0af894106ca28b20bed471255e36ea0a0c9bb055e08ac82d94710746080c10d886d02bd02d62e280b50f3e082205ac5c513f624d48f887690d5a113410c8141027e1a0c19a80f7016a4b44b08842f078a0f5c1ed8afb03a607343b885910aa6045205ac0f70b8a27ec49a8219089a1ab43b48141027e098c34183350536)) (q (ReplayFast.packedGroup 6 0x1bc0518161018e1da44698e4882c3011403780a32956076407086ad11a63f4c0ca8af71ed1031ea8094ab089a536c00280e103e24ea40b48d3880df377c03740a38d4a011405194db000a4e3c0ec80e1018e1da46df8e491cfe07c41ac833d0ca2512a063d4db2a021a3c002816100fa0384229819f089e2bdc0028303048a0c9c10b92ae80df028c002804503b2408c69f806f03bd028e02281d90386408c05180c7058e3352063d4db2a021a3c00280a302c2031c0e18d3f1bbe4e3c07e819f021207a42e18e1883d3070c2e387872091058694582c12b89028e65588d280df03f4a6d80e12a0250ec0b08b21032601bc05194ab2a12234a037c06f0ae208220ecc0452a0201f407081e9038207640e981cb075a0114a8081e90382536c002868f05860b3414f8d3f063634ba0f4d1ad034d072e05a83c2835712b414782c503ed066637b87010a9d01160228d2302d208120c9c6fb09da07a208bc1971dd101160f981eb03e6045c0718d710332064c8f988631e66066c0e18c6f03823da49d480451eba355c1dd86cf0905064e6b881f3022e0664071819323e6218c75181cb033607040e18c6f275201146ab86cf0355066679d81991d55072e0f581f283573b2c76f83bb1da9069635e826508da0bc20d0c1a10089037606e8b34813f113439383eb2442069404f87010a3a4b442698b4d29b606acb7e90f90a6207f204fc3eb013e0194968928d0445027e343872707d650bc91088d503965a9c04f856f0445027e1f5868724421c9ca17809f039710fc26a8042813f488431e83eb0d0e5a9c46a8215034a1c9ca178043013e0a6c0d5c6872d4e536c22682db0fca2d320d2c1a50b161a1c39383eb285e235422685070a160f9c96884d30d462d34a6d81ab097a07e45d58c7f013e45f410a80130632009c2038837025a1e1c3a441ab80ca04a45fe90f8834b0fac44b419d8a7606ba04cd4bd039500a604c8029034a06740f58084833b00a40ce806d0356320411dd2b91186058ca9d92a68357069c63e8db0834b07ac04a419da5ae02549b380e3176a06740d281a11df5067677f81ab1ef9046e03687690e8a095c014819d055201341e484ed04be062c1388107035e0c04181839d15422bb41398f3903323f4c75483550476144408d42739f5a1e4c5ed8dd884e3097c106c7451035034603280d0823713b407e92b91186046c2c9820d0ae632dc28491fb046a181c6a7420d81fa14742fa83df0095046e106811b0a35097e12b825e80eb13b428b92d7021201d212fc689033b06741bc806c81330264036419d84ae01b412f825700da07ac016806d06c60674917425f809a2cea12bc5c300da0de41b1842b18d101b6b55806c8147097c13b868f1ac60a7c051821700850956a5182b280db01b4510424ba53e223a114c9c104520d945054229817628343cf849b069908762b0823884170f7c1584185822a009a0c0c26323b5057eb62940c80f701ec138818481ff16c42c440cd83ca077c07180cc817f08744da821d06962622055c2e90b7500f6055818104ae2efc1148c5304e6092c01e82550aba02fc61b815f14e207ac10592c3208102fe01e8257015608a4629824b04aa15741398181177e131c07f80bf055e588c53840bf868e15743a081370bae21cc402887b017e1b843ac422984ae02aca51824b03021abc538874504521e72139c257049602ac1398c53294629c42cf8c5e84e716942d08a7102be30da0c0c03d0f3e06042df94a30156092c22c8e15186e29c462f8447183627320c0c03d0156095412581810b8a1e7c6298a7118be1574a029230830300f405582550496095c0c08c5284af1e7c01e42558f3e31e208fc98b1382047c4df424b807a02ac0cec79f18d102aeb5a819d0e8a1dac055881b0496528c114c4590ed207ac2c9818b208e08a46c4859f034e4b5c0f989c28157092c0ce85970b7e09540558c3484ab06742df859704964b2445a9163015630bc224858502f226f2125c19d294629bc96488bb117e201443d87ab0496165c2df83be8497528c537870f0e8a1da440d8a4b07024ba4b7f83730aae299c51f84ed035e153c17c82ce833b067462892c911821eb445f87ab117621ec3878921123e0aa4624824b17664ba41a395b10ac6159412b8a692cde09541bb82e70b3e133212bc19d18a24b2445d887b0e1e2eccad886252dfe4ba467a8347117a20d433b83a902be1ff461682af098e559c92783cf1cd23132125c19d1892314496488bf0f56165c12590e31859092e01e819d18a24b2445a91630b2e46f427087870ed20dcc5ae80fd025a080c1278ad0833b0de4b5a819d137a057c15985a51776272a0ced6b50226272a055cc2310e20de449b89c2807b00f4ab786ed04ae02aa07fc4c7113e21d42e8403d807a02aa073c51f0aba41149618f8e807b03fc01e851f0ed2116433f832b03d6039c5258029068e157480c8a392089039e0f586af0ed206740c5802d0496268c07393368497147c01689c50aba28a49619044833b1abc3b4922d01ce062c0f5819d061d039e33f831d01ce1b5a0cec1eb0a3e178496191df138a15742d2904081ff03fc01e8bbd18f2067461a824b14de194c62e923110ca21449628e631885092e2e293a0833b123c0ce40ff8ed602ae01e80ff0496317c0558c2f18ae044e387855d0225) (q (ReplayFast.packedGroup 6 0xa0c0ed802d02ea1f3c146806d047227cc082869d064e4dbc13880131bea029412381a92d8a2852039c7670d1a016c01c812f04f209ec93b96d30f3e0eb403986cf2b020a7423b80e50dfa0a0c16e81e080e71d9c346805b007204bc13c827b24ee5b4c3cf83ad00e6039437e8083051a051c08285ef064e4d6cb6640838e8e0eb446980cd0a761524041806d13e609b40dd80ba81070eb4469808281cb1d9c346805b007204bc13c827b00e249dcb69879f075a234c07e82ab00de04b40118097074a020e16182c701ae0b04198864b04560aba003c7671bb20a7425080068073199402d96d301fa1d9c01c879f049e0b5416b828f0d760eb45c995852956085c02e81e103b600b42a3853f000e04b202ec79f075a234c95794c702a6367a01cc7cf04ba199402d96d301fa1d9c3cf824f05aa0b5c14786bb11a60eb45c981f51a2201fca5586fd0bde00e4016854323de27ca02dc663088a4e3c02e86fd0df61cb43a2825d00b6162c226805908a2113c23988f1028e343446983ad03b2020c2f7811500722a4c0ba85971bea13f416580a4810704145a881da80b7017412e868d0e8e096c3a286632da64e3c2c789f7075a020c28a81270252142c02d808d01ca3434145950103b610a4ad540e58e8a1b2c13486cf16a2076422185432b55020e9c786fd0b1e3304331866f0d1a1d9c193815526de099c9cb94ef0d550176331866f271e03f434687670556017404184511a1a0a942c7821b09da06bc185800709423474a1194ef0a39017634680fd0cc61d9c15581670cde4e3c0378071078e113c09692a30b1e473c18a8007063232b410b814f0ae6010c10680e51a1a017425040e58cc603b4072420d8d1a03f43318767055619bcb69938f0d963a0c145826082cf009400e806e82c32dac0208c7a81571c8434280aa8247107c61240d382ce0ada03cc83f19f20e1c03c408981120c94524838716d502260208088817f08343d040bba13a09cc7908499213502ae17b95510bfd02062ee869311150106055834b060e0104040879f06a20d7c00281fd1346157471c8e3d0f76139c4e140ab80820c1c04080050bbe08a2020c3070102001403680d30e5e01043ab88a32196027415f931a80830d7c31283070102001406980410d261a6405582af260a27ca055c3070102001403680d30e2a02ac11489a30aba4b3a020c3070102001403680d3024601042ae80ba80830c1c040800501a601b409196c50c4a02fc0cd87150a3e010404e89a3057e0abc98d82fb0c4e232423281610ffe06cc18941238e5e1c548688225114626b48658be480830c1c040800501a61cbc98287c30efa232440280d30e5e0c1c0408005013a268c02091d281a70c1c0408005198d0206040837100d90206a9580810f3e0d2c0694081860e0d44040812303d60c1c1af89cf020e0d2c18e901482470204539812301030d2c19c85ab06e20e5415c9281119a1eac464887b0e5e1c543ac8557060e07ac04085d5031613140d6835106190ce61b882b281ff1d8c07f433386ea0dbc056432b958a2b4a192c389072a28fa18ec59f18c1084e1098c190dea4efa112c38f068e0892126c1dd21be093218dc8630b9e355a178cf671eca173c7b542ef807a018a12ec3012b8a0844192825d074503fe17f839909ce205c07f84e70c9d0ba60f783248133134c04c40c98b2603242c8429b974e0a6c0ca8fb10b9e3ed2173c50b1aed0b7eb62819085bb1f3c01c41918e261cbc2ce819109ca160417c8ca306820c9c422963e84af095c4ad400d8b96170400642cf82f229a2103c1fb22d100ce10380328307194c563818315a90b1e2bc8fd4858b3efc0cb8ec885873eec0cb8ec481af194c2dc80d685832f5c4138c010b362f7215fc59d1b410ac64d8836317710aa639796c506ad0a7e273834e85373d342e78f48851f1acc35f812e84d70c9413583a28507071c2f7425f965e097a11bc1270a1e08da140c1a7145109de07482ba813b0e9c1c7809c81ab0dc406a427589da0a0a0d9c3dd03662182139c49709223c7a138ccc307e107363b481cc84db4084443902484bf2ce42cc8b32822f045c7ee4259872e2d6212bc0c91b4a25ac1b38adc84ab095411c41418b16504a064c58b15b902b600189a10f7a0352001c257015a264c06489890e8201b4073898f028208e4ab7874301aa266c001899482830324073898f0d3a01b44c4898b132a09d40a0898d01aa17cc1b289912426267a0a0c765015a264c91888690c4226649fe823081cf44343a181408193262403682b3015a264c09b81eb01ce0352056c74504b2263c12b80c9133e22544ca80ad00da264406a96c52d41095e3cf825684b316fc3a2945104af03244cf404d83fa0132117c1b5008900a648d8028836b06d40f54143819e1a8c0a142158ed20caa104c38d15b90816346825883b31d9c0ec41a58d8a0bba0c9c6f3032503ce07981a482771c0409d40338cea00ca0fec257006107e602b828083ef1a0c13641e98cde18520ecc68d05b906463b184ce82ef0ccc4894161801e553c4e3414f8dea08ba0a4cfd9032a3db2086c5d906d205dc62e40c78292053c27a810d050502b635087690e46514433f81910019028e0f58dde80df07bc00581af05be01c2022c04503b201bc0d388890ed236fc72480ad072a34a2037c04503b2) (ReplayFast.packedGroup 6 0x28d400684a10f9e017400d80639472094202ec7cf2da61a343b38072801b00e402d8051000e0b6c9d2800d0ece540428680a7003600b407e81dd05d6034a028c00d00b6014402e80632a0201bc0f0887d03c501be02e802c80c701740288039000e018c549802d171201c46548631070a097a031c05d005a00e49c7805b0b1e049c02e8051001a001ca1d83d080bb0144006805b00724e3c2c780070d1a1d9c68e945501de018c02e8169024e449c0f88d0501c60a340a64063aa02466c743818e8047008c138801280bb014402d8039271e163c34680631a0a0a7402e821b00460bf400940639a3a4e3c2c796d30ece55c435d832727c60c8c16494ef029d017601c86312da61e7c346818d0f9e234cb4b80d90589014602d8039271e163c02887090a0e17bc01c938f00b6163c02887091982141c00680630942074402e406380b600e49c7858f00a2141c00696d30eba01e2028c00d00b600e4b6980fd0ece018c37e830300ea014403781f500f303bc000829a80df5b4c250808d00dd014637e938f0d1a1d9c185805119520eb203ac0630dfa00e43b38075298e05a48938dd880eb016c01c938f0b1e515495793e31a3a5b4c5e594ef00df1d9c3cf83f280c7003402d8039271e163cb6980fd0ece3304096878900c606dc0de82831cce17bc035d4551a3a016c9c7858f0d1a2d44a6385151a1a0634682961327060f32031c0ef2da61e2402e806301de001ca80800103ba50ec14d40638c620eb202ed38f0b1e5b4c34687670f9e0174146938d0d76341202ec013020a2dd4a398abe801b07ac01c938f00b6001c34687670316017416d8a3509420aec65486a50d4602f41d8800c80bb062c01c805d195207ac00385cb151a3ed202ec1eb000e043402e85cb151a41042ae8363059e312202ecca90073001c00281eb00ba00e42dd80630f3e4112031c007000a017401c85bb0aea062c0f5805b0d1a1e7c1b38215146a477a01cc005031607ac083805b000e41047da857505b639340869501014e010400d814b061200e202ec00503d6041c003818b00ba3ed41b883630742167c5af405d800a0434020855d170e290202dc05b219e0f24003806306c62d0467a855900b9018e02d806f03d6001403a88f1000e433c1e4807905a60d8c0318c4900d6318203cc05b00de07ac002807511e2001c86783c906c6018c57185d310e621c443788492286432c64c8c7b18aa311cb03947c80eb016c03781eb19520012037d0cf0792016c003806f00ea1574b628363187501d600390cf0aea0f2402d8363005a4104038c42b15c501be02d80d500de001c867857500e223c446983ad204101ce14686bb031901c6038842a80df016c867806e80e300b402d406f87920d8c02e8559188501760038c5080b7016c02080ad11e208e400396d30f3e4e3c2c5806d00ba286450182d300d70e4c94d405d800e016c02080ad2da61e7c1f2938f0b160d74036805d00b6010405696d30f3e01b4003938f0b160d740c88df480bb27d414f8a0080b7272c02d835f0159016e02d8ca91465016e0038a0900da28542cc876700b627bc131823907260d4c9c7858b06ba335a02dc007142a20745044039947e05ec5214007807207b4003803e8073001c01c803f815a01041a14039800e00140f5810700722a2420181212bcd00e60f58351075e0224805400d83d617341c89024800f001c0f596d30d1a1e7c01c83370c62016c00686fd0606025c1d9818900f200b41aa803f25ae0a2202dd6d30f3e001c3b38401007d003601c86310d1a0cdcb69879f000e4e3c07e876700e204b40c5803f00b6136426986cf0d92135c0a1858f053a4b5400682e7042e01ac02181290d55016e00380390c625b4c3cf87670d1a0cdc03883b3031600a403c80fd025a07ac9c786a300b6163c226813f00ba04f44ba935b0105017611096790301016e3b3807101fa0034156826d024e014c08a4039ada61e7c003938f01fa1d9c02e805b08021a8c1f482052b2200e4096826b0e8e085c10d82930c8205ac322403983d6025c016803880bb4e3c3b386fb09ea13b42798167004e02842c7405b800e5b4c3cf803f872217340f583af00f2409201cc1eb01fa1d9c37e8097075e07d403c8355005201d4059826c800f5b4c9c7868d0ece016c01c812f24ee09ec13c879f000e00fc14c81cf172209ac1818111012e011ca55805d005a56aa02ed45500b9011e2e082ac800f1a3402d8767007204bc13c827b00e25b4c9c780fd000e17045e9804709a61b3c36484d70b1e0a7496a8217008615cc094814510fe1532023c05b000e1704b69921d0ece1a3401c812f04f209ec93b879f075a234c07e915b055a051c1818073063e077c1368105152601b2003c7670d1a016c01c812f24ee5b4c3cf83ad01fa001c03786fd0e8e01cc041936f26b6304c0239365050a4baca768b9081074fa41428e2480e73474a2a92af0bde48ec5a88a9880df001c039868d00b61d9c01c812f04f209ec038938f01fa01bc0968097005a03bc0df858b0c0e0f84b468e92800f01cc3b3868d00b600e4097827904f601c493b96d30f3e0eb4469819b01fa1b3cac0829d042e11dc04182ab00de04b40ea80070e1a025c580842681075b4c36492d500b600e493b868d0ece04bc13d9581098a165c3cf83ad11a61bf439685470a66)))) (q (q (ReplayFast.packedGroup 6 0x1df48bd869b055e08e402f82291396157439780650e1e49f202fc2331b5e0aca024c9c30b3a019402489c70e2e4a4c9a288b50452432c8bd82af081a272c05e80a513c901260248cd900be027a05fc06506ee255402fc0bd1395012603289bf0092017a05ec0bd017e005446387a900ca435c94989c6817f0ffc4de877b09a6270c5f2869b047201ec72b40bd8e5e019402f89be80eb01d41b28c5081770c0c18081ef078a08d205cca39212102de1818e66815b503443891430f52092a055c4e70202219442881e726f61f5c59b400b8b861d143b484ed035e002c101840714b6130a01cc03906f226ea054c07b209101a657b806902d215f2053c04d283200ca038c37906c601c2010ccfd06f626ba00ec01d004202a2047c27f011d000600080be814b0004064409d8002090a00cc0010031025e0008230812b000407b408d8002190a044c001021d020e000852881030004511407f8002585a03dc0010f4101e60008a3080eb000468440738002343a038c00118a501be0008a1680d700044b44067800226da032c0011399017600089fe80b700045164055800227c2028c00113bd01360008590808b00046024041800231a201fc00119fd00e60008c26806f000451340338002164a00dc085012a066c00d803301fa018406387452a1201946ae879c8067252c042819b034e00cc04a92d7094236bc8124033929602140cd81a7012a4b5c250893b129602140cd81a7012a4b5c2508085033600dc01986af01a2033a019c79d0e8a00ca01bd509006708a42d2806c8037252c042819b034e025496b84a1002b00040568231006d003602291ec800f000456e400380fe556c9ad82508003001c33f8003000200fc00d80150d462d3402680510ebe00e4019800d0b3a000c000804080a31d9c081404d800600e401f8001002a2d34019801b001a2e242ce804186ea0caa01cc003008200ca00ac033001a00e4867800306ea0d8c1e480010186005201cc033000600e4020c3750002060a01cc033001a000c000836306ea005400089271595006e019800d00360134001800100825b1401c404180060f2439780010082000c000835700710136001800d007e006c026800100a20dd4560405180065a5c000834706ea433c569839b2666167453181971dad0136001800106ea2b5201fc00d000600b40f580ef0066006c0018001007e01061ba8ad2807f000c86783c9020e000416f803986ea2b3a019c0030002006c1ba8ade80370d8c001400d801a0dd4001400d800600041b18ada800700040198039001a000c22c806d12be006c619879f112a2564159966722c621bc0af89668007003401c80330002259c02080030f3e1a8410382e4801b00cc006800112b900e601c80330002369201cc033000225aa019c001006600e4006803f045207eca04403f809a02b4020803f14650136026803f19a501360068229012e0f2a01fc333001a08a41b089c3009a00fc867812a809b1d9c01f80970ef60274092806d0b3a1e04464880511961b94434804d283619ec8de8a630dd213a42758175067e01440cd88e7055e01ec04040518ef606b405c82b2809b0d844d1403f8066000401cd5d3137d00ce2b482cb00720acc01f80330d161e7c0008208807f5b1403691dd02e6273a01cc0390ad201b416584f700020b8410c82a91be900e62b4806d0596599c432886910f623341ff80392dfe26e201cc00d045201b4b33916310de5b14a0685df056500ce165803900da00cc01f804d09ee0b92026c4f71be900fe3bd809d016d00ce036803909ca13dc000803f0b3a589c43488cd015a01040198761056245ec0558c0e807f02b401c806d0066010401f8a250f3e13dc5cc403f86c2058201cc03909ee31dc12c858f13ba1dd43cf82a913c100e602089dc801b0034003809c8037095c4ab400d801a000438e8054801b006c036800d0dca21a4273817d0e7248c41a7806d000215742ac812313960504a4e402383560b4200dc00d00da168c39c8781119a1eac50a96f300d90036000800712d60d844e74007800219fc3cf8208800300e4006806d000e00fc00d8001015a01045048a33246221a413e86e480030034036803f0036001c1f2826f000234749cd805b0d1a4e3cadd82290b1e48c404b886922c63304466886f0046174c2ea855d098e28cc4f78561066a08e200dc001001a016c3b38a152d2e0104056938f1b3e163c5a894c7038e141c0938dd927c601aa000c00d00da016c003868d0ece006ca808039007e013450c8a15140601042ae80ad01fa4e3cb6995bb0b1e00045f1809713ce330420086a3014e015c3c1961300d2019c16d812d0c82008c0f4816c809b00340368039007e001c1f2805b003654041149231009a21a451988cd0dca15841c0919504710136036800704de4a4201fc007001a0f94036805b077227744f089d50aba0a7a00dc01b0b2e00e4003800d04520f94036805b0c6208e41b584e7007e27744f0855d069d00fe27391bd10d223342b08cd280371a3402d856b000e0034114806d0036272c4dd89c30e6648c4434879f0c62233410e89ce8037003401f80390c6208e41c2801b075a409201cc00d195200fa00dc007001a32a4137400d8036001c0068031009a16ec2e581eb18fa3ed200dc007001a00c40c5400d800e00e49c78051274a) (ReplayFast.packedGroup 6 0xeb481440258066013405380a100ad0076012801c8083063c01fc68301ea4384033403ba0921864308875d014d00be037801783fa00ec08d80170ca601740228041007e00bc039405d8236165c00b836d176e315c02e8c4a80df194c1bc808080db2e0c041904880c30fcc003405381d6014a02fc09502220a34082832680a71aec36281a50576080414c8295089e0ba404a4049805a008a01dc18b004500be2d8817f09ce1ccc17f80ff026e0e6497e8803109e0cea014c317006900461de8010801307ac8bf81b71035000602980330046079422c8053001213dc02f89fb095200047cf8fd5214e42840ac8029213214542408f6b01ba3b82014c04903ca038c9d483cf15ee053c19380948003000401884f70092079407180530052173c7cd852300aa2bdc178402980623f447ce909f2752420c01485a30b3220f2014c157007613dc0cd8055045a3d9c3ef81690a2a449c84b906d005e108c06f802880bf0004197805e8013013402940018092002401181e501c6147c1e4800109ee3e8402a8af71ed900260248009004620040f24009804615340cc851f00a6066c0f2800125e242bc8548fd91f4205640d0803b045a428c3ed87df103212a43df845908f611ac06b8ee50132158c03b800917e6036c171809a80bf01ec857405380a6027402481e5045e002a029c19b004500a612991728047008c03692d703d6025407e80530052002c02f8033009a018403781a702a2046c8fa8475004101be02f804d006600a4029809501fa07ac011806d25ae0274042806f09da47d40d780a707562f2405d406f860a0252030c05f012a01b4011802900a607ac96b809d00de0214030804d0066025407e84ed23ea06bc0538e7b0176023c1da406f80be0134019800b0052014c04a80fd03d6008c03692d7034e26bc2dd839109da47d40d7854b08fe02ec04381d680bf002c036802303d64b5c04e81f3034e0f4a014c1eb013a017c1e9800b00521bec029809501fa07ac01192d7014e2ac43c483ae80bf008c014805303d601b496b81a70016017c0f986ab006611bc23f82968053002c03681eb013a02140d386fb0dfa014c04a80fd00464b5c02f81f30d5600cc23a80210052046c88080fb0195014e04a80fd0046014c036c1eb0ed201b41c88de280db01bc269806c80df1da4011839f18fa370c1c8866b047636b2036c0330145008e036809500b602740f58049061e01bc03c8769034e1a84340815b00460236003807f80fe01641088cf080ff1224105812e80f30ebc024406f80663622036c09d03d601346c4406b875212c2033c6830db1019623d803280bf069c02681f280bb05e40d892c10181007e347801e80b713c405b4055833606ca028c7010325007e00f80ae80871a0415e403981ce361a00dc01b03be1a845e8879d28761bf401c816526b60d449b788df008500e6350879d0dfa006c0ef8bd128760c9c01c401b80360272024c01b03be0272023cf69032a3f4a01ec6a3018a011a00ac0150c822e4a01cc005001500de27a80590275005696a92a304364f9c31e83e304f607dc122400f8d06001a005c01500da001c01c800b00aa02343b48079001e00f4114874500ca01bc2cd80370aae5b1402e84ed035e019c17c83010606012440d83490a9e0fdc0998a07100e20ec02f82b3294607240e982390d3a04e486a805b00a25564205405f833607ac02f87988093003c04680650092170c03f403780da01e403387450ed21cd42f9834700ba0ad40d7805106020c0c34790d700b200dc38892e911561a840e6824f110a09ec11c95bf074a016a01ec06d000e00e40058055011a01e4007855d0e66168401e805b00d600dc38880930c4a5874113806705fe0e0c1a389452921024e01c807900da01ac01b87110bb6002c02a85a10e66157400787650eaa22948a1806f0896139ca10835b113501ae01c807900160154003855d0b4200f4b31805a807b1ccc46e803725aa189439e8853110a1b7cb39400b8072003c005836100d5002e0468769007a0acc200803900f2003c04681870be601741a380b50b8a1ab404982290016025a049c03300de01b403c851f0aba024c2cc80b8812701b4037803302b900f60078039007a066c0f5803900da003c1c3808d00de066c2cf805e807b066c01e408d8072023203fc2b303d6017a032c385070e095202fc17f0316083a024c039001e170c159803d80fe4c3201cc365001f01b44e580390566003c2ae809300ca02b44e14039801e024c02f8049139e01940c380b5037226ea007c0930092273c02f86ad0ed2003c03282292a121d142df8381007200f40c38219016a100401989bb259222ec43d92e92dfe56c42ab89bf023e18941a49263256604d40058345023a0904109403d8092273c02f9137007316fca848769007a00e42698223059a3d8a049c0650e1e272a02fc9cb137a01244e78769001e0194387805f137619dc964811305de22f445d8229107220d443d87450566265c2e183cf13465bfc97489bf023e155c13a83070162498a02fc05f0e6a268a02fc065137a003c4e1859b0d02017c4df838b116628dc2728865114a271c424861280bf01944e18049139e02ac11487450ed213dc1b9811e809301944e58049137a02fc21089ba8093272c032804913764b2445a90cb0126272c397877b2636)) (q (ReplayFast.packedGroup 6 0x16000800308c2025418381b503d65154b4b8007033606dc8ca88d315d242bc7b690a9210e3e840bb90610a4603e402a82492d8a2042001c001000601ec0038005209256243188044800b001c72b80448007001c04a80030d4200040198681022200643b4828d020a042c07e82ab031602d4016801700be0c8451c935b2d9a1e2401d40038d421da40008003020a003c146400380021f3c3508769012a03f4001868301160aac3a280630d42025407e876900021f3c001868305561d14146810b031600b481f8f4b208e015c7c54003812a00040018d028003001c341800d002a07ac00280fd0046007c0268001089e0f7c27792bf012100060118007002a07ac002800d00020704aac81ef0bdd000600f8023000e00540f5800528aa347400d86830022003400088d30d4207345e8969708a211bc88d8ae92b8a004a000c01f009a00440108023044600540f580051a3a0004015801d03de1044a0d840e8003007c0268023002a07ac00386830022142423781cd004a55640e181bb0001009600a81eb000a001c00d94550d060044010801f004611bc097869f047e57140e6804d0a0a1204111800d0052009c0df814700490076003801503d60014006802b003a004a015c023002a07ac003868300221144aac81cd257e070c0dd91f30001004e00f804d004600540f58005004200340f7802703f2004c0ce93a4805307bc0c2401f803e004401080230446001c00a81eb000a515400d8683001a0a8c9f380e929564ea4025844f039a01844698046804b0cbc706401f801a150400a81eb000a001c00695710046008434180110d76007c097844f04a1008e00a81eb000a001c3418011001a008c07782a32ae20c9c01986fd097e01748b5801500ba005c00694230d9e0c6a011c007002a07aca2a8d1d00360084341818f04ee54040b186a1075a03bc0f2401b8042001c1278015001a07ac68e9455000a00a4228844f03de006c0c7816f064d006e00a81eb000a0084003824f0052114422781ef0d4a004411182ed004a1a0c00682a1004608440f8819f02c6045402d86fb006e0134b32801a8053005400886a5000e0bb4010868304ee3a0a011c00705da00540f58021049e038c078806b00a100860068021004600cc6df81951b09008e0118661002a001c00882ed03d600960e181c505b1008e3b48015000e008c01082ed2dae01eca2a8d1d0cc25744ac18b01033246c2010c769001a234c1d68d7b032a36c200ac015004204c200ac00d002a009401981f2804b001c00a8683002200940978021005207fc028402580421a94019802a802b008401680230022088c01286a51d2e0052012c02100520044006802503e601ec021402580220084014807b065900860148007005a008c0028683002200343b486a1039a005c012802f08a2113c0f78031062201342378019065201fc0108d2b2a3613c46a04031801a34fa017c00d006634fa014c007005a003417a82ed00521da4350802f006609940f9402f800e1a0c011800505da00a4350876905e6003405a824d26c6391a015c8d3075a408a014c007001a51744698354804b004400686a11a7e0cb4019401b865e31ba00ac00d075a234c64040118cde1994336800d002a004400d8007012a5a5c69c83b71105006e00a800d0036128401694db03c2008a00dc015002219bc336824f11a600b400d40158cde1994336800d0062001407e800704f2005469f84a10522019469c80251a8e564200ac66d0cde003401880050cca001cb4b8d39038a06f413d8279005207f42f7832306060a140158089002a4d74038855d10c50056a2a8d1d274a560cb468c85002900ae181827b0cca19b432e8033009a02ec03f9583029d00a6003866f0cda0fca008c01100f6199432e800d06aa011c0f5969728aa00cc026800517a20c9c19181a301fa4e941818301014e17d428e804f043e0f7c0c64011829200360068023005a07ac006c029000a004418b800d01fa00e40158847025900ae380850704790046014800d006a020c00280fd0066013434081270a0e00e401787690d4207f4096830100b200f4186800700560a64008403d801a001402680390a0e00bc3b4803522d61b3c0328066805f0034014803500f600bc03680650c7100e601c800d005200d403d803d00ca01b4017403d807201ec014863880731bf4002800d009a049c0148035003250ec1e88789007218e201ac02d005300a434094c702d2449c0068005038e01340938515196a4f1404640298066003600694c7015200343b48029006a225404e92d7050100d6024943b005200340168038805300340168023005250ecb51950101c201f40e54029805a008c00280fd03fa1da400694a30e8a04240348035060201bc01496a3007a52aa014c00d005a008c0fe800501fa1da43a2810900d200d4180802900a602cc1538539000e1a843b486832722080411b406f804600143a28769006a0c040148053016603f415386a102321b0c0769391040209940e58539046d01a6011800501fa1a843b4800d1c5a003c079811901da0804945826503960a1c590405180f6383a018c1eb0091003601892d7013a07ac00640319a4600c40b48051224e001402e87690e8a019e6ec800680bb01ec6ad403180d200c408b80890aba01c202bc52300ea5b1402a404591a6) (q (ReplayFast.packedGroup 2 0x4001800500121bf400381690bdd001e0038003000a07c40789127000200243a186fd2d2e515468e86a10ed202543419591051a1904082930e800b000c04a800502e2560c68e945500f6449c9ca803f000d0016002800302d2025468e945500f6071c8938041000d0016006807b00090036001917f0001) (ReplayFast.packedGroup 0 0xb012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35453 : (runProg 6 (evenMask 217) (s35453,get4 s35453 0) p35453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35453 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7429 u16 16),(R u1 Z9 1)⟩,⟨Z859,(R Z4867 u78 78),Z859,Z859⟩,⟨Z1790,(R (R Z5487 u91 91) u109 109),Z1790,Z1790⟩,⟨Z2608,Z6402,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z3784,Z7699,(R u65 Z207 65)⟩,⟨(R Z1070 u93 93),Z5011,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6694 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4068 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R Z5216 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R Z5801 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6928 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R Z4779 u78 78),Z618,Z618⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z6146,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7190 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7456 u16 16),(R u65 Z31 65)⟩,⟨Z914,(R (R Z4887 u78 78) u112 112),Z914,Z914⟩,⟨(R u4 Z1828 4),(R (R Z5525 u93 93) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,(R Z6478 u46 46),Z2663,Z2663⟩⟩,⟨⟨Z264,Z3854,Z7784,Z264⟩,⟨Z1125,(R Z5041 u112 112),Z1125,Z1125⟩,⟨Z2001,(R Z5714 u124 124),Z2001,Z2001⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6755,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z464,(R Z4387 u93 93),Z464,Z464⟩,⟨Z1334,(R Z5255 u124 124),Z1334,Z1334⟩,⟨Z2194,(R Z5852 u112 112),Z2194,Z2194⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z718,(R Z4798 u78 78),Z718,Z718⟩,⟨Z1569,Z5403,Z1569,Z1569⟩,⟨Z2406,Z6214,Z2406,Z2406⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7264 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7480 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z4943,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5546 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u124 124),Z6574,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z317,Z3879,(R Z7843 u46 46),Z317⟩,⟨Z1161,(R (R Z5088 u91 91) u93 93),Z1161,Z1161⟩,⟨Z2028,(R Z5737 u112 112),Z2028,Z2028⟩,⟨(R u120 Z2897 120),(R (R Z6792 u16 16) u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z519,(R Z4740 u78 78),Z519,Z519⟩,⟨Z1394,(R Z5311 u124 124),Z1394,Z1394⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R Z7070 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z739,(R (R Z4817 u78 78) u93 93),Z739,Z739⟩,⟨(R u1 Z1663 1),(R (R Z5430 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2445,Z6282,Z2445,Z2445⟩,⟨Z3375,(R Z7339 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,(R Z7604 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R Z4965 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R (R Z5565 u93 93) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2743 117),(R Z6638 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3987 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1184 32),(R Z5135 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,(R Z5767 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6853,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4761 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5333 u93 93) u112 112),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2258,Z6070,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z755,(R Z4848 u78 78),Z755,Z755⟩,⟨Z1744,(R (R Z5465 u91 91) u109 109),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6338 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,(R (R Z7394 u46 46) u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,(R (R Z7433 u16 16) u64 64),(R u1 Z14 1)⟩,⟨Z885,(R (R Z4873 u78 78) u124 124),Z885,Z885⟩,⟨Z1803,(R Z5494 u91 91),Z1803,Z1803⟩,⟨Z2613,Z6422,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3797,(R Z7708 u46 46),(R u65 Z214 65)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨Z1973,Z5667,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z6702,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4092 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1291,(R Z5221 u91 91),Z1291,Z1291⟩,⟨Z2173,(R Z5814 u124 124),Z2173,Z2173⟩,⟨(R u121 Z2944 121),(R Z6940 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4784 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R Z5383 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2321,Z6162,Z2321,Z2321⟩,⟨Z3244,(R Z7197 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z932,(R Z4893 u78 78),Z932,Z932⟩,⟨(R u4 Z1836 4),(R Z5531 u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z6498,Z2669,Z2669⟩⟩,⟨⟨Z277,Z3861,(R Z7790 u64 64),Z277⟩,⟨Z1129,(R Z5058 u91 91),Z1129,Z1129⟩,⟨Z2010,(R Z5718 u112 112),Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z6770,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z482,(R Z4403 u93 93),Z482,Z482⟩,⟨Z1338,Z5267,Z1338,Z1338⟩,⟨Z2210,Z5868,Z2210,Z2210⟩,⟨(R u121 Z2981 121),Z7020,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z722,(R (R Z4803 u78 78) u91 91),Z722,Z722⟩,⟨Z1599,(R Z5416 u124 124),Z1599,Z1599⟩,⟨Z2410,(R Z6230 u64 64),Z2410,Z2410⟩,⟨Z3331,(R Z7295 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3710,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z4951,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R Z5551 u93 93) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R Z6588 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1166,(R Z5101 u91 91),Z1166,Z1166⟩,⟨Z2034,(R Z5753 u109 109),Z2034,Z2034⟩,⟨(R u120 Z2902 120),Z6820,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4746 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1404,(R Z5317 u91 91),Z1404,Z1404⟩,⟨Z2235,(R Z6014 u46 46),Z2235,Z2235⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7077 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z743,(R (R Z4821 u78 78) u93 93),Z743,Z743⟩,⟨(R u65 Z1698 65),(R (R Z5447 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6298 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3385,(R Z7349 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3739,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z4970 u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,(R (R Z5570 u93 93) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6654,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3994 u78 78) u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1209,Z5163,Z1209,Z1209⟩,⟨(R u57 Z2100 57),(R Z5773 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),(R Z6874 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4766 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1507 30),(R Z5338 u93 93),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2264,(R Z6086 u46 46),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4852 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1752,(R (R Z5470 u91 91) u124 124),Z1752,Z1752⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6348 u16 16) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R Z7402 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R Z7439 u16 16),(R u65 Z20 65)⟩,⟨Z895,(R (R Z4877 u78 78) u109 109),Z895,Z895⟩,⟨Z1814,(R Z5501 u91 91),Z1814,Z1814⟩,⟨Z2639,(R Z6434 u46 46),Z2639,Z2639⟩⟩,⟨⟨Z228,Z3806,(R Z7727 u46 46),Z228⟩,⟨Z1105,(R Z5026 u124 124),Z1105,Z1105⟩,⟨Z1982,(R Z5691 u112 112),Z1982,Z1982⟩,⟨Z2806,(R Z6716 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),Z4120,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R Z5226 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2178,(R (R Z5822 u109 109) u112 112),Z2178,Z2178⟩,⟨(R u57 Z2948 57),(R Z6944 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4789 u78 78),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u32 Z1561 32),(R Z5391 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6178,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3256,Z7221,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,(R (R Z7464 u16 16) u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R (R Z4901 u78 78) u124 124),Z941,Z941⟩,⟨(R u68 Z1851 68),(R (R Z5535 u93 93) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z6514,Z2681,Z2681⟩⟩,⟨⟨Z289,Z3866,Z7797,Z289⟩,⟨Z1137,(R Z5074 u93 93),Z1137,Z1137⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u117 Z2848 117),(R Z6781 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z492 u78 78),Z4619,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1346,(R Z5282 u124 124),Z1346,Z1346⟩,⟨Z2220,Z5962,Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z7042,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4807 u78 78) u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5421 u91 91) u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2414,Z6260,Z2414,Z2414⟩,⟨Z3351,(R Z7302 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R Z7511 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R Z4956 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R (R Z5556 u93 93) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z333,(R Z3976 u78 78),Z333,Z333⟩,⟨Z1175,(R Z5106 u93 93),Z1175,Z1175⟩,⟨(R Z2053 u56 56),(R Z5758 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2906 120),Z6830,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4752 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5321 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨Z3068,Z7096,Z3068,Z3068⟩⟩,⟨⟨Z747,(R Z4839 u78 78),Z747,Z747⟩,⟨Z1720,(R Z5453 u91 91),Z1720,Z1720⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6314 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,Z7365,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3759,(R Z7659 u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1030 53),(R Z4977 u93 93),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1957,(R Z5576 u93 93),Z1957,Z1957⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4025 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1218 120),Z5186,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),(R Z6886 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4770 u78 78) u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5355 u109 109),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2270,(R Z6110 u16 16),Z2270,Z2270⟩,⟨Z3205,(R Z7163 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4857 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1762,(R (R Z5474 u91 91) u112 112),Z1762,Z1762⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3498,(R Z7414 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7443 u16 16) u64 64),(R u65 Z26 65)⟩,⟨Z905,(R (R Z4882 u78 78) u109 109),Z905,Z905⟩,⟨Z1818,(R Z5508 u91 91),Z1818,Z1818⟩,⟨Z2649,Z6462,Z2649,Z2649⟩⟩,⟨⟨Z250,Z3833,Z7773,Z250⟩,⟨Z1118,(R (R Z5033 u109 109) u124 124),Z1118,Z1118⟩,⟨Z1995,(R Z5706 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2820 53),(R Z6733 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z447,(R Z4258 u93 93),Z447,Z447⟩,⟨Z1322,(R Z5230 u93 93),Z1322,Z1322⟩,⟨Z2183,(R Z5837 u109 109),Z2183,Z2183⟩,⟨(R u57 Z2952 57),(R Z6981 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4793 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1565,(R Z5397 u112 112),Z1565,Z1565⟩,⟨Z2402,Z6202,Z2402,Z2402⟩,⟨Z3260,(R Z7247 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R (R Z7475 u16 16) u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),(R Z4922 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5541 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2698 120),(R Z6529 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z303,Z3875,Z7810,Z303⟩,⟨Z1156,(R Z5081 u112 112),Z1156,Z1156⟩,⟨Z2023,(R (R Z5729 u109 109) u124 124),Z2023,Z2023⟩,⟨(R u120 Z2893 120),(R Z6788 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z514,(R Z4734 u78 78),Z514,Z514⟩,⟨Z1363,(R Z5291 u109 109),Z1363,Z1363⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z7059,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z735,(R (R Z4812 u78 78) u91 91),Z735,Z735⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5425 u91 91) u93 93),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2418,Z6272,Z2418,Z2418⟩,⟨Z3357,Z7321,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,Z7582,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z4960 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R (R Z5560 u93 93) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z6626 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3983 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R Z5110 u93 93),Z1179,Z1179⟩,⟨(R u120 Z2066 120),(R Z5762 u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2910 120),(R Z6838 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4757 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1450 30),(R Z5328 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨(R Z3075 u64 64),(R Z7117 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z751,(R Z4843 u78 78),Z751,Z751⟩,⟨Z1735,(R (R Z5461 u91 91) u124 124),Z1735,Z1735⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6326 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3422,(R Z7369 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3776,(R Z7681 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),Z5003,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R (R Z5584 u93 93) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R Z6686 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4044 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5208 u91 91) u93 93),Z1235,Z1235⟩,⟨Z2145,(R (R Z5789 u109 109) u112 112),Z2145,Z2145⟩,⟨(R u121 Z2936 121),Z6904,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,(R Z4775 u78 78),Z603,Z603⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5370 u124 124),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6126,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R Z3209 u94 94),(R Z7173 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4862 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1782,Z1782⟩,⟨Z2602,(R Z6386 u46 46),Z2602,Z2602⟩,⟨Z3505,(R Z7425 u16 16),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R (R Z7430 u16 16) u46 46),(R u1 Z10 1)⟩,⟨Z864,(R (R Z4868 u78 78) u109 109),Z864,Z864⟩,⟨Z1796,(R (R Z5488 u91 91) u112 112),Z1796,Z1796⟩,⟨Z2609,Z6406,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3787,Z7700,(R u65 Z208 65)⟩,⟨Z1076,(R Z5013 u109 109),Z1076,Z1076⟩,⟨Z1969,(R Z5664 u109 109),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6697 u46 46) u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5217 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z5802,Z2166,Z2166⟩,⟨(R u121 Z2941 121),(R Z6934 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R (R Z4781 u78 78) u124 124),Z619,Z619⟩,⟨(R u32 Z1554 32),Z5377,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2318 u46 46),(R Z6154 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7191 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7457 u16 16) u46 46),(R u65 Z32 65)⟩,⟨Z915,(R (R Z4888 u78 78) u112 112),Z915,Z915⟩,⟨(R u4 Z1831 4),(R Z5527 u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6482,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3858,(R Z7786 u64 64),Z270⟩,⟨(R Z1126 u94 94),Z5045,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2004,Z5715,Z2004,Z2004⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6760 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z466,(R (R Z4393 u93 93) u112 112),Z466,Z466⟩,⟨(R Z1335 u94 94),Z5259,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R u121 Z2978 121),Z7006,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z719,(R (R (R Z4799 u78 78) u91 91) u93 93),Z719,Z719⟩,⟨Z1570,(R Z5405 u124 124),Z1570,Z1570⟩,⟨Z2407,(R Z6218 u46 46),Z2407,Z2407⟩,⟨Z3319,(R Z7282 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R Z7481 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z4944 u109 109),Z970,Z970⟩,⟨Z1865,(R (R Z5548 u93 93) u124 124),Z1865,Z1865⟩,⟨(R u53 Z2721 53),Z6578,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,Z3880,(R (R Z7845 u46 46) u64 64),Z321⟩,⟨Z1163,(R Z5090 u91 91),Z1163,Z1163⟩,⟨Z2029,Z5746,Z2029,Z2029⟩,⟨(R u120 Z2899 120),Z6798,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z523,(R Z4741 u78 78),Z523,Z523⟩,⟨(R u32 Z1395 32),(R (R Z5313 u91 91) u93 93),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R u121 Z3036 121),(R Z7071 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z740,(R (R (R Z4818 u78 78) u93 93) u109 109),Z740,Z740⟩,⟨(R u1 Z1666 1),(R Z5443 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2446,Z6284,Z2446,Z2446⟩,⟨Z3376,Z7340,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R Z7622 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R Z4967 u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1946 u46 46),(R (R Z5566 u93 93) u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2744 117),Z6642,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3988 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1193 32),Z5148,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),(R Z5768 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6854,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4762 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5334 u93 93),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7138,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z756,(R Z4849 u78 78),Z756,Z756⟩,⟨Z1746,(R (R Z5466 u91 91) u112 112),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6340 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,(R Z7396 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R Z7435 u16 16),(R u1 Z15 1)⟩,⟨Z887,(R Z4874 u78 78),Z887,Z887⟩,⟨Z1805,(R Z5497 u91 91),Z1805,Z1805⟩,⟨Z2623,Z6426,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3799,(R Z7722 u64 64),(R u65 Z218 65)⟩,⟨(R u30 Z1090 30),Z5020,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1974,(R Z5669 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z6706 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4104,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1299 30),(R Z5223 u93 93),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2175,(R Z5815 u124 124),Z2175,Z2175⟩,⟨(R u121 Z2945 121),(R Z6941 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u93 93) u109 109),(R (R Z4785 u78 78) u93 93),(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z648 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1558 32),(R Z5387 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2391,(R Z6166 u64 64),Z2391,Z2391⟩,⟨Z3245,(R (R Z7198 u16 16) u46 46),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R Z7461 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,(R (R Z4895 u78 78) u124 124),Z935,Z935⟩,⟨(R u4 Z1837 4),(R Z5532 u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z6502,Z2670,Z2670⟩⟩,⟨⟨(R Z279 u78 78),Z3862,(R Z7791 u46 46),(R Z279 u78 78)⟩,⟨Z1134,(R Z5059 u93 93),Z1134,Z1134⟩,⟨Z2012,Z5719,Z2012,Z2012⟩,⟨(R u117 Z2845 117),(R Z6775 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4520,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1339 u94 94),Z5268,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,(R Z5895 u16 16),Z2212,Z2212⟩,⟨(R u121 Z2982 121),(R Z7026 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z723,(R (R Z4804 u78 78) u91 91),Z723,Z723⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z5417,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2411,(R Z6234 u16 16),Z2411,Z2411⟩,⟨Z3337,(R Z7296 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3713,(R (R Z7487 u16 16) u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R (R Z4952 u91 91) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R Z5552 u93 93) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6594,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z329,Z3884,Z329,Z329⟩,⟨Z1167,(R Z5103 u93 93),Z1167,Z1167⟩,⟨Z2041,(R Z5754 u112 112),Z2041,Z2041⟩,⟨(R u120 Z2903 120),(R Z6825 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z541,(R (R Z4748 u78 78) u124 124),Z541,Z541⟩,⟨(R u32 Z1407 32),(R Z5318 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z3060,(R (R Z7078 u16 16) u46 46),Z3060,Z3060⟩⟩,⟨⟨Z744,(R (R (R Z4823 u78 78) u93 93) u124 124),Z744,Z744⟩,⟨(R u65 Z1700 65),(R Z5449 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6302 u16 16),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3386,Z7350,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3741,Z7652,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R (R Z4972 u93 93) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,(R (R Z5571 u93 93) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R Z6658 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3996 u78 78) u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R Z5167 u109 109),Z1211,Z1211⟩,⟨(R u57 Z2102 57),(R Z5776 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6878 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4767 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1508 30),(R Z5339 u93 93),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2265,Z6090,Z2265,Z2265⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4853 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1755,(R Z5471 u91 91),Z1755,Z1755⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3489,(R Z7409 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7440 u16 16) u46 46),(R u65 Z21 65)⟩,⟨Z897,(R (R Z4878 u78 78) u109 109),Z897,Z897⟩,⟨Z1815,(R Z5502 u91 91),Z1815,Z1815⟩,⟨Z2645,Z6442,Z2645,Z2645⟩⟩,⟨⟨Z243,Z3808,(R (R Z7729 u46 46) u64 64),Z243⟩,⟨Z1108,Z5028,Z1108,Z1108⟩,⟨Z1984,(R Z5692 u112 112),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6718,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4196 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1312,(R (R Z5227 u93 93) u109 109),Z1312,Z1312⟩,⟨Z2179,(R Z5830 u109 109),Z2179,Z2179⟩,⟨(R u57 Z2949 57),(R (R Z6945 u16 16) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z657,(R Z4790 u78 78),Z657,Z657⟩,⟨(R u32 Z1562 32),(R Z5392 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6182,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3257,(R Z7226 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R Z7466 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R (R Z4902 u78 78) u124 124),Z942,Z942⟩,⟨(R u68 Z1853 68),(R Z5537 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2687 u56 56),(R Z6517 u46 46),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z291,Z3868,Z7803,Z291⟩,⟨Z1146,Z5076,Z1146,Z1146⟩,⟨Z2018,Z5724,Z2018,Z2018⟩,⟨(R u120 Z2890 120),(R Z6782 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z493,(R Z4683 u124 124),Z493,Z493⟩,⟨Z1347,Z5284,Z1347,Z1347⟩,⟨Z2221,Z5966,Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R Z7049 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z732,(R (R Z4808 u78 78) u91 91),Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5422 u91 91) u93 93),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2415,Z6262,Z2415,Z2415⟩,⟨Z3352,(R (R Z7303 u16 16) u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R Z7518 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z4957 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z5557 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),(R Z6614 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,(R Z3977 u78 78),Z334,Z334⟩,⟨Z1176,(R (R Z5107 u93 93) u109 109),Z1176,Z1176⟩,⟨(R u120 Z2059 120),Z5759,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2907 120),Z6834,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z546,(R (R Z4753 u78 78) u91 91),Z546,Z546⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5324 u91 91) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z3072,Z7109,Z3072,Z3072⟩⟩,⟨⟨Z748,(R Z4840 u78 78),Z748,Z748⟩,⟨Z1726,(R Z5455 u91 91),Z1726,Z1726⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6316 u16 16),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3415,(R Z7366 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z175,Z3760,(R Z7666 u64 64),Z175⟩,⟨(R u53 Z1032 53),(R Z4978 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,(R (R Z5578 u93 93) u124 124),Z1959,Z1959⟩,⟨(R u53 Z2758 53),(R Z6674 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4028 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1221 120),(R Z5191 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2123 121),Z5782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4772 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5356 u112 112),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2272,Z6114,Z2272,Z2272⟩,⟨(R Z3206 u94 94),(R Z7167 u46 46),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4858 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5476 u91 91),Z1763,Z1763⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3500,(R Z7418 u16 16),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7453 u16 16),(R u65 Z28 65)⟩,⟨Z908,(R (R Z4883 u78 78) u112 112),Z908,Z908⟩,⟨(R u4 Z1822 4),(R Z5522 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z6466,Z2660,Z2660⟩⟩,⟨⟨Z251,Z3835,Z7776,Z251⟩,⟨Z1121,(R Z5034 u109 109),Z1121,Z1121⟩,⟨Z1998,Z5707,Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6737,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z459,(R Z4285 u112 112),Z459,Z459⟩,⟨Z1328,(R (R Z5232 u93 93) u124 124),Z1328,Z1328⟩,⟨Z2185,(R Z5841 u112 112),Z2185,Z2185⟩,⟨(R u57 Z2954 57),Z6985,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z705,(R Z4794 u78 78),Z705,Z705⟩,⟨Z1566,(R Z5398 u112 112),Z1566,Z1566⟩,⟨Z2403,Z6206,Z2403,Z2403⟩,⟨Z3261,Z7259,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R Z7477 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4923 u93 93),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5542 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2699 120),(R Z6530 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z304,Z3876,Z7824,Z304⟩,⟨Z1157,Z5083,Z1157,Z1157⟩,⟨Z2024,(R Z5730 u109 109),Z2024,Z2024⟩,⟨(R u120 Z2894 120),(R (R Z6789 u16 16) u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z515,(R (R Z4736 u78 78) u91 91),Z515,Z515⟩,⟨Z1364,(R Z5296 u112 112),Z1364,Z1364⟩,⟨Z2225,Z5982,Z2225,Z2225⟩,⟨(R u57 Z3012 57),(R Z7064 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z736,(R (R Z4814 u78 78) u93 93),Z736,Z736⟩,⟨(R u32 Z1611 32),(R (R Z5426 u91 91) u93 93),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2420,Z6274,Z2420,Z2420⟩,⟨Z3359,Z7323,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R Z7587 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z4961 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R (R Z5561 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R Z6628 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3984 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,(R (R Z5112 u93 93) u124 124),Z1180,Z1180⟩,⟨(R u120 Z2068 120),(R Z5763 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2911 120),Z6850,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4758 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1453 30),(R Z5330 u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨(R Z3077 u64 64),Z7119,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z752,(R Z4844 u78 78),Z752,Z752⟩,⟨Z1738,(R Z5462 u91 91),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6330 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z7384 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3778,(R (R Z7684 u46 46) u64 64),(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),(R Z5004 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,(R (R Z5585 u93 93) u124 124),Z1965,Z1965⟩,⟨(R u53 Z2763 53),(R Z6688 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4046 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5211 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5795 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6908,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,(R (R Z4776 u78 78) u109 109),Z609,Z609⟩,⟨(R u30 Z1518 30),Z5373,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2292 u124 124),Z6136,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4863 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5483 u91 91) u109 109),Z1787,Z1787⟩,⟨Z2605,Z6390,Z2605,Z2605⟩,⟨Z3540,(R Z7426 u16 16),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z7431 u16 16),(R u1 Z12 1)⟩,⟨Z877,(R (R Z4869 u78 78) u112 112),Z877,Z877⟩,⟨Z1799,(R (R Z5492 u91 91) u112 112),Z1799,Z1799⟩,⟨Z2610,Z6414,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z212 65),Z3789,Z7702,(R u65 Z212 65)⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨Z1970,(R Z5665 u112 112),Z1970,Z1970⟩,⟨(R u117 Z2784 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4080,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5219 u91 91) u124 124),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2167,(R Z5804 u124 124),Z2167,Z2167⟩,⟨(R u121 Z2942 121),(R Z6935 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z620,(R Z4782 u78 78),Z620,Z620⟩,⟨(R u32 Z1555 32),(R Z5379 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2319 u46 46),(R Z6156 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3237,(R Z7193 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R Z7458 u16 16),(R u65 Z33 65)⟩,⟨Z916,(R (R Z4891 u78 78) u124 124),Z916,Z916⟩,⟨(R u4 Z1833 4),(R (R Z5529 u93 93) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z6486,Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3859,(R Z7787 u46 46),(R Z275 u78 78)⟩,⟨(R Z1127 u94 94),(R Z5055 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2007,Z5716,Z2007,Z2007⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6764 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z469,(R (R Z4395 u93 93) u112 112),Z469,Z469⟩,⟨(R Z1336 u94 94),(R Z5260 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2198,(R Z5860 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z7009,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z720,(R (R Z4801 u78 78) u91 91),Z720,Z720⟩,⟨Z1571,Z5406,Z1571,Z1571⟩,⟨Z2408,Z6222,Z2408,Z2408⟩,⟨Z3323,(R (R Z7289 u46 46) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R (R Z7482 u16 16) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R Z4945 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5549 u93 93),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6580,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,Z3881,(R Z7847 u64 64),Z322⟩,⟨Z1164,(R (R Z5094 u91 91) u109 109),Z1164,Z1164⟩,⟨Z2030,(R Z5751 u124 124),Z2030,Z2030⟩,⟨(R u120 Z2900 120),Z6809,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z526,(R (R Z4743 u78 78) u109 109),Z526,Z526⟩,⟨Z1398,(R Z5315 u91 91),Z1398,Z1398⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z7073 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z741,(R (R (R Z4819 u78 78) u93 93) u112 112),Z741,Z741⟩,⟨(R u65 Z1689 65),(R Z5445 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2447,Z6286,Z2447,Z2447⟩,⟨Z3382,(R Z7342 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R Z7631 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4968 u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R (R Z5567 u93 93) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3992 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1196 32),(R Z5154 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2089 57),(R Z5769 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),(R Z6855 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4763 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5335 u93 93),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7139,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z757,(R Z4850 u78 78),Z757,Z757⟩,⟨Z1749,(R Z5467 u91 91),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6342 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,(R Z7399 u16 16),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R Z7436 u16 16),(R u1 Z17 1)⟩,⟨Z888,(R Z4875 u78 78),Z888,Z888⟩,⟨Z1808,(R Z5498 u91 91),Z1808,Z1808⟩,⟨Z2634,Z6428,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R Z7723 u46 46),(R u65 Z219 65)⟩,⟨(R u30 Z1093 30),(R Z5021 u109 109),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z6708 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4112 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1300 30),(R Z5224 u93 93),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2176,Z5816,Z2176,Z2176⟩,⟨Z2946,(R (R Z6942 u16 16) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R Z4787 u78 78),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1559 32),Z5389,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2395 u109 109) u112 112),Z6170,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3246,(R Z7199 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R Z7462 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,(R Z4896 u78 78),Z938,Z938⟩,⟨(R u4 Z1838 4),(R Z5533 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,Z6510,Z2675,Z2675⟩⟩,⟨⟨(R Z280 u78 78),Z3863,(R (R Z7793 u46 46) u64 64),(R Z280 u78 78)⟩,⟨Z1135,Z5072,Z1135,Z1135⟩,⟨Z2013,Z5720,Z2013,Z2013⟩,⟨(R u117 Z2846 117),Z6777,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4551,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1340 u94 94),(R Z5274 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2216,Z5954,Z2216,Z2216⟩,⟨Z2999,(R Z7035 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R (R Z4805 u78 78) u91 91) u109 109),Z724,Z724⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R Z5419 u91 91) u93 93),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2412,(R Z6236 u16 16),Z2412,Z2412⟩,⟨Z3339,(R Z7298 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,Z7503,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4954 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z5553 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6602,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,Z3885,Z330,Z330⟩,⟨Z1169,(R Z5104 u93 93),Z1169,Z1169⟩,⟨Z2045,Z5755,Z2045,Z2045⟩,⟨(R u120 Z2904 120),Z6826,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4749 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,(R (R Z5319 u91 91) u109 109),Z1418,Z1418⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨Z3062,(R Z7079 u16 16),Z3062,Z3062⟩⟩,⟨⟨Z745,(R (R Z4824 u78 78) u93 93),Z745,Z745⟩,⟨Z1706,(R (R Z5451 u91 91) u124 124),Z1706,Z1706⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6305 u16 16),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3390,(R Z7352 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3756,Z7655,(R u68 Z172 68)⟩,⟨Z1023,(R Z4974 u93 93),Z1023,Z1023⟩,⟨Z1954,(R Z5572 u93 93),Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6662,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4008 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1212 120),(R Z5176 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2930 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4768 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1510 30),Z5353,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2266,Z6094,Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7144 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4854 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1760,(R Z5472 u91 91),Z1760,Z1760⟩,⟨Z2576,Z6354,Z2576,Z2576⟩,⟨Z3493,(R Z7411 u16 16),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7441 u16 16),(R u65 Z24 65)⟩,⟨Z899,(R (R (R Z4880 u78 78) u109 109) u124 124),Z899,Z899⟩,⟨Z1816,(R (R Z5506 u91 91) u124 124),Z1816,Z1816⟩,⟨Z2647,(R Z6446 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z248,Z3823,(R Z7731 u64 64),Z248⟩,⟨Z1114,(R (R Z5029 u109 109) u112 112),Z1114,Z1114⟩,⟨Z1985,(R Z5699 u124 124),Z1985,Z1985⟩,⟨(R u53 Z2818 53),Z6722,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4198 u93 93),Z436,Z436⟩,⟨Z1316,(R (R Z5228 u93 93) u112 112),Z1316,Z1316⟩,⟨Z2180,(R Z5831 u109 109),Z2180,Z2180⟩,⟨(R u57 Z2950 57),Z6952,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4791 u78 78) u109 109),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 Z1563 32),(R (R Z5394 u109 109) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6186,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3258,(R Z7237 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R Z7472 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z944,(R Z4903 u78 78),Z944,Z944⟩,⟨(R u68 Z1854 68),(R (R Z5539 u93 93) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2689 u56 56),(R Z6518 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z301,Z3873,Z7806,Z301⟩,⟨Z1151,Z5078,Z1151,Z1151⟩,⟨Z2021,(R (R Z5725 u109 109) u112 112),Z2021,Z2021⟩,⟨(R u120 Z2891 120),(R Z6784 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z500,Z4705,Z500,Z500⟩,⟨Z1349,(R (R Z5285 u109 109) u112 112),Z1349,Z1349⟩,⟨Z2222,(R Z5970 u16 16),Z2222,Z2222⟩,⟨(R u57 Z3003 57),(R Z7053 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z733,(R (R (R Z4810 u78 78) u91 91) u124 124),Z733,Z733⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R (R Z5423 u91 91) u93 93) u109 109),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2416,Z6266,Z2416,Z2416⟩,⟨Z3353,(R Z7304 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3722,(R Z7542 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R (R Z4958 u91 91) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z5558 u93 93),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6618,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3981 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R (R Z5108 u93 93) u112 112),Z1177,Z1177⟩,⟨Z2060,Z5760,Z2060,Z2060⟩,⟨(R u120 Z2908 120),(R Z6835 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4754 u78 78) u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5325 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R Z3073 u64 64),(R Z7114 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z749,(R (R Z4841 u78 78) u109 109),Z749,Z749⟩,⟨Z1729,(R (R Z5456 u91 91) u109 109),Z1729,Z1729⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6318 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3762,(R Z7672 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z4997,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z5579 u93 93),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6678,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,(R Z4032 u78 78),Z384,Z384⟩,⟨(R u120 Z1224 120),(R Z5194 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),(R Z5787 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z6897 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4773 u78 78),Z599,Z599⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5357,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6118,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3207 u94 94),(R (R Z7169 u46 46) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4859 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R (R Z5478 u91 91) u124 124),Z1764,Z1764⟩,⟨Z2600,Z6378,Z2600,Z2600⟩,⟨Z3501,(R Z7421 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7454 u16 16),(R u65 Z29 65)⟩,⟨Z911,(R (R Z4884 u78 78) u112 112),Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z5523 u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z6470,Z2661,Z2661⟩⟩,⟨⟨Z254,Z3837,Z7779,Z254⟩,⟨(R Z1123 u94 94),(R Z5035 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1999,(R Z5709 u109 109),Z1999,Z1999⟩,⟨(R u53 Z2822 53),Z6746,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R Z4287 u112 112),Z461,Z461⟩,⟨Z1329,(R Z5233 u93 93),Z1329,Z1329⟩,⟨Z2186,(R (R Z5844 u112 112) u124 124),Z2186,Z2186⟩,⟨(R u57 Z2955 57),(R Z6991 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,(R (R Z4796 u78 78) u124 124),Z716,Z716⟩,⟨Z1567,(R Z5401 u112 112),Z1567,Z1567⟩,⟨Z2404,Z6210,Z2404,Z2404⟩,⟨Z3263,Z7260,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R (R Z7478 u16 16) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4937 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5543 u93 93) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2704 120),(R Z6531 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z306,Z3877,Z7835,Z306⟩,⟨Z1158,(R Z5085 u124 124),Z1158,Z1158⟩,⟨Z2026,(R Z5731 u109 109),Z2026,Z2026⟩,⟨(R u120 Z2895 120),(R Z6790 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z517,(R (R Z4737 u78 78) u93 93),Z517,Z517⟩,⟨Z1366,(R Z5297 u112 112),Z1366,Z1366⟩,⟨Z2226,Z5986,Z2226,Z2226⟩,⟨(R u57 Z3013 57),Z7066,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z737,(R (R Z4815 u78 78) u93 93),Z737,Z737⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R (R Z5428 u91 91) u93 93) u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2421,(R Z6278 u46 46),Z2421,Z2421⟩,⟨Z3372,Z7332,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,Z7599,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z4963 u91 91) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R (R (R Z5563 u93 93) u109 109) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3985 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1181,(R Z5113 u93 93),Z1181,Z1181⟩,⟨(R u120 Z2072 120),(R (R Z5765 u109 109) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2914 57),Z6851,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4759 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5331 u93 93),Z1473,Z1473⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨(R Z3078 u64 64),(R Z7124 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4846 u78 78) u124 124),Z753,Z753⟩,⟨Z1741,(R Z5463 u91 91),Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6334 u16 16) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7388 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,(R Z7686 u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z5005 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z5586 u93 93),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6690 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4048 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R Z5213 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R (R Z5799 u112 112) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),(R Z6917 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z612,(R (R Z4777 u78 78) u112 112),Z612,Z612⟩,⟨(R u30 Z1519 30),(R Z5374 u109 109),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6138,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3232 u64 64),Z7179,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4865 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1788,Z1788⟩,⟨Z2606,Z6394,Z2606,Z2606⟩,⟨Z3550,(R Z7427 u16 16),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R Z7432 u16 16),(R u1 Z13 1)⟩,⟨Z882,(R Z4871 u78 78),Z882,Z882⟩,⟨Z1802,(R (R Z5493 u91 91) u112 112),Z1802,Z1802⟩,⟨Z2611,Z6418,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R Z7704 u64 64),(R u65 Z213 65)⟩,⟨(R u30 Z1087 30),(R Z5018 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4088,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5220 u91 91),Z1288,Z1288⟩,⟨Z2169,(R Z5808 u124 124),Z2169,Z2169⟩,⟨(R u121 Z2943 121),(R Z6937 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z621,(R Z4783 u78 78),Z621,Z621⟩,⟨(R u32 Z1556 32),(R Z5382 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2320 u46 46),Z6158,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3243,(R Z7196 u16 16),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7459 u16 16),(R u65 Z34 65)⟩,⟨Z917,(R Z4892 u78 78),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5530 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z6492 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z276 u78 78),Z3860,Z7788,(R Z276 u78 78)⟩,⟨(R Z1128 u94 94),Z5057,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2008,(R Z5717 u109 109),Z2008,Z2008⟩,⟨(R u117 Z2843 117),Z6768,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z476,(R Z4401 u93 93),Z476,Z476⟩,⟨(R Z1337 u94 94),(R Z5261 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,(R Z5867 u124 124),Z2207,Z2207⟩,⟨(R u121 Z2980 121),Z7017,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z721,(R (R Z4802 u78 78) u91 91),Z721,Z721⟩,⟨Z1572,(R Z5409 u124 124),Z1572,Z1572⟩,⟨Z2409,Z6226,Z2409,Z2409⟩,⟨Z3327,(R Z7291 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R (R Z7483 u16 16) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R Z4949 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R Z5550 u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R Z6586 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z327,Z3882,(R (R Z7850 u46 46) u64 64),Z327⟩,⟨Z1165,(R (R Z5095 u91 91) u112 112),Z1165,Z1165⟩,⟨Z2032,Z5752,Z2032,Z2032⟩,⟨(R u120 Z2901 120),Z6818,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z532,(R (R Z4744 u78 78) u112 112),Z532,Z532⟩,⟨(R u32 Z1401 32),(R Z5316 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z7076 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,(R (R Z4820 u78 78) u93 93),Z742,Z742⟩,⟨(R u65 Z1692 65),(R (R Z5446 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6294 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3384,Z7344,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,(R Z7639 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z4969 u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),(R (R (R Z5569 u93 93) u112 112) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6652 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3993 u78 78) u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u56 56),Z5159,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),(R Z5772 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z6870 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4765 u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u30 Z1505 30),(R (R Z5337 u93 93) u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2263,Z6080,Z2263,Z2263⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7140,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4851 u78 78) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1750,(R Z5468 u91 91),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6346 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R Z7400 u16 16),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z7438 u16 16),(R u1 Z18 1)⟩,⟨Z890,(R (R (R Z4876 u78 78) u109 109) u112 112),Z890,Z890⟩,⟨Z1813,(R (R Z5500 u91 91) u124 124),Z1813,Z1813⟩,⟨Z2635,Z6430,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3805,(R Z7726 u64 64),Z225⟩,⟨Z1103,(R Z5022 u112 112),Z1103,Z1103⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨(R u117 Z2789 117),(R Z6710 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4118,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5225 u93 93),Z1302,Z1302⟩,⟨Z2177,(R (R Z5821 u109 109) u112 112),Z2177,Z2177⟩,⟨(R u57 Z2947 57),(R Z6943 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4788 u78 78),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1560 32),(R (R Z5390 u109 109) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6174 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3247,(R (R Z7201 u16 16) u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R Z7463 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R Z4897 u78 78),Z940,Z940⟩,⟨(R u68 Z1848 68),(R (R Z5534 u93 93) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6512,Z2680,Z2680⟩⟩,⟨⟨Z281,Z3864,(R Z7795 u64 64),Z281⟩,⟨Z1136,(R Z5073 u91 91),Z1136,Z1136⟩,⟨Z2014,(R Z5722 u124 124),Z2014,Z2014⟩,⟨(R u117 Z2847 117),(R Z6779 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z491 u78 78),Z4604,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1344,(R Z5277 u109 109),Z1344,Z1344⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u57 Z3000 57),(R Z7038 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z725,(R (R (R Z4806 u78 78) u91 91) u112 112),Z725,Z725⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5420 u91 91) u93 93),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2413,Z6246,Z2413,Z2413⟩,⟨Z3341,(R Z7301 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R Z7508 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4955 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z5554 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,⟨Z1172,(R Z5105 u93 93),Z1172,Z1172⟩,⟨Z2052,Z5756,Z2052,Z2052⟩,⟨(R u120 Z2905 120),(R Z6828 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4750 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5320 u91 91) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨Z3067,(R (R Z7081 u16 16) u64 64),Z3067,Z3067⟩⟩,⟨⟨Z746,(R (R Z4825 u78 78) u93 93),Z746,Z746⟩,⟨Z1712,(R Z5452 u91 91),Z1712,Z1712⟩,⟨Z2459,(R Z6306 u16 16),Z2459,Z2459⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3758,Z7657,(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R (R Z4976 u93 93) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1955,(R Z5575 u93 93),Z1955,Z1955⟩,⟨(R u117 Z2751 117),Z6664,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4016 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1215 120),Z5182,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2117 121),(R Z5780 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2931 121),(R Z6882 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4769 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5354,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2267,Z6102,Z2267,Z2267⟩,⟨Z3196,(R Z7159 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4856 u78 78) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1761,(R (R Z5473 u91 91) u109 109),Z1761,Z1761⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3495,(R Z7412 u16 16),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7442 u16 16),(R u65 Z25 65)⟩,⟨Z901,(R (R Z4881 u78 78) u109 109),Z901,Z901⟩,⟨Z1817,(R (R Z5507 u91 91) u124 124),Z1817,Z1817⟩,⟨Z2648,Z6450,Z2648,Z2648⟩⟩,⟨⟨Z249,Z3830,Z7771,Z249⟩,⟨Z1115,(R Z5031 u109 109),Z1115,Z1115⟩,⟨Z1986,Z5701,Z1986,Z1986⟩,⟨(R u53 Z2819 53),(R Z6727 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,Z4220,Z440,Z440⟩,⟨Z1317,(R Z5229 u93 93),Z1317,Z1317⟩,⟨Z2181,(R (R Z5836 u109 109) u124 124),Z2181,Z2181⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4792 u78 78) u112 112),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1564,(R Z5396 u109 109),Z1564,Z1564⟩,⟨Z2401,Z6190,Z2401,Z2401⟩,⟨Z3259,Z7242,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7474 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4905,Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z5540 u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2693 120),Z6526,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z302,Z3874,(R Z7808 u46 46),Z302⟩,⟨Z1153,(R Z5080 u109 109),Z1153,Z1153⟩,⟨Z2022,(R Z5727 u109 109),Z2022,Z2022⟩,⟨(R u120 Z2892 120),(R Z6787 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z512,Z4707,Z512,Z512⟩,⟨Z1358,(R Z5287 u109 109),Z1358,Z1358⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z7057,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z734,(R (R Z4811 u78 78) u91 91),Z734,Z734⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2417,Z6270,Z2417,Z2417⟩,⟨Z3355,(R (R Z7306 u16 16) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7577 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R Z4959 u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),(R (R (R Z5559 u93 93) u109 109) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2738 117),Z6622,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3982 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R Z5109 u93 93),Z1178,Z1178⟩,⟨(R u120 Z2062 120),(R (R Z5761 u109 109) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2909 120),Z6836,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4756 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5326 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,(R Z6042 u16 16),Z2242,Z2242⟩,⟨(R Z3074 u64 64),Z7115,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4842 u78 78) u112 112),Z750,Z750⟩,⟨Z1734,(R (R Z5457 u91 91) u112 112),Z1734,Z1734⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6322 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3418,Z7368,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3763,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z4999 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,(R Z5580 u93 93),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6682,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R (R Z4040 u78 78) u124 124),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5205 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨(R u121 Z2935 121),(R Z6902 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,(R Z4774 u78 78),Z602,Z602⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5360 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2290 u112 112),Z6122,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3208 u94 94),(R Z7171 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4861 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5479 u91 91),Z1765,Z1765⟩,⟨Z2601,Z6382,Z2601,Z2601⟩,⟨Z3503,(R Z7423 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7455 u16 16),(R u65 Z30 65)⟩,⟨Z913,(R (R (R Z4886 u78 78) u112 112) u124 124),Z913,Z913⟩,⟨(R u4 Z1827 4),(R (R Z5524 u93 93) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,Z6474,Z2662,Z2662⟩⟩,⟨⟨Z258,Z3840,Z7782,Z258⟩,⟨(R Z1124 u94 94),(R (R Z5039 u112 112) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2000,(R Z5710 u112 112),Z2000,Z2000⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6749 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z462,(R Z4385 u93 93),Z462,Z462⟩,⟨Z1330,(R Z5234 u93 93),Z1330,Z1330⟩,⟨Z2189,(R (R Z5851 u112 112) u124 124),Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z7002,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z717,(R Z4797 u78 78),Z717,Z717⟩,⟨Z1568,(R Z5402 u112 112),Z1568,Z1568⟩,⟨Z2405,Z6212,Z2405,Z2405⟩,⟨(R u120 Z3292 120),Z7262,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,(R (R Z7479 u16 16) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4938 u93 93),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5544 u93 93) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2705 120),Z6570,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z316,Z3878,(R Z7841 u64 64),Z316⟩,⟨Z1160,Z5087,Z1160,Z1160⟩,⟨Z2027,(R (R Z5735 u112 112) u124 124),Z2027,Z2027⟩,⟨(R u120 Z2896 120),(R Z6791 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z518,(R Z4739 u78 78),Z518,Z518⟩,⟨Z1367,Z5306,Z1367,Z1367⟩,⟨Z2228,Z5994,Z2228,Z2228⟩,⟨(R u57 Z3014 57),(R Z7069 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z738,(R (R Z4816 u78 78) u93 93),Z738,Z738⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5429 u91 91) u93 93),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2444,(R Z6280 u46 46),Z2444,Z2444⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,Z7602,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z4964 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1940,(R (R Z5564 u93 93) u109 109),Z1940,Z1940⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3986 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R Z5114 u93 93),Z1182,Z1182⟩,⟨(R Z2078 u112 112),(R Z5766 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2917 57),(R Z6852 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4760 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5332 u93 93) u109 109),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2254,Z6066,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7125,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z754,(R Z4847 u78 78),Z754,Z754⟩,⟨Z1743,(R Z5464 u91 91),Z1743,Z1743⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6336 u16 16) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R Z7392 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3782,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z5009 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6692 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4064 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5214 u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),(R Z5800 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z6923,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z615,(R Z4778 u78 78),Z615,Z615⟩,⟨(R u30 Z1520 30),(R Z5375 u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6142,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7189 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4866 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,(R (R Z5486 u91 91) u109 109),Z1789,Z1789⟩,⟨Z2607,(R Z6398 u64 64),Z2607,Z2607⟩,⟨Z3566,(R Z7428 u16 16),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35453 ok35453)
