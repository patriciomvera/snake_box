import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7231952435987167510576) (lf 90117)) (node (lf 127005338443943) (lf 954876379626373198) (lf 127005338443943) (lf 127005338443943)) (node (lf 55530505150531) (lf 1144026463994478636) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 1022418281623388198) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646745) (lf 3424613) (lf 1153035867104346182) (lf 1646745)) (node (lf 105015240155307) (lf 10603937820) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197963) (lf 1135006070466150452) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 140754334384208) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 8925921308) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 963872580610506780) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 113257214591054) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7674638246268285353998) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 112159112134700) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107771) (lf 95668115734574) (lf 8389107771) (lf 8389107771)) (node (lf 977398781112287384) (lf 1044959917515800588) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 7969840199041750106134) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3293509) (lf 7969876242132420296752) (lf 1138823)) (node (lf 7046832169) (lf 1035944471454072916) (lf 7046832169) (lf 7046832169)) (node (lf 8412670172896167501956) (lf 125351842578476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108541313192) (lf 1022431476434206768) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 6442811420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 125351037239350) (lf 13758931085) (lf 13758931085)) (node (lf 958547) (lf 8559955859918876213260) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 6442680327) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 963883575726948380) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 1144030862041153620) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 6493947549655459119124) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 95666572099630) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 113260301779022) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114521759) (lf 140752723230734) (lf 17114521759) (lf 17114521759)) (node (lf 3277077) (lf 1153022670011826202) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3244369) (lf 7969849224932702535736) (lf 1155205)) (node (lf 3959791659) (lf 125351037239301) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 954858784957300782) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 140749837197368) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 97318457376912) (lf 1035923578652311580) (lf 97318457376912) (lf 97318457376912)) (node (lf 16040714439) (lf 1026922976333529146) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 7969786150348663422988) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 139646432673797) (lf 1237015) (lf 1237015)) (node (lf 466969) (lf 1035945568885194780) (lf 466969) (lf 466969)) (node (lf 12618104419557713788950) (lf 1035953265466703962) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 8560081965106489327636) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509797393) (lf 102263507337270) (lf 6509797393) (lf 6509797393)) (node (lf 69823216705583) (lf 125354929684580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1022418280549646358) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3293529) (lf 1153035866433257532) (lf 335897)) (node (lf 59926403915789) (lf 126452897808486) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 1135006070465806388) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 972881979761164350) (lf 8389501029) (lf 8389501029))) (node (node (lf 139279) (lf 3506559) (lf 139279) (lf 139279)) (node (lf 29140480991253) (lf 1144013269854748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 963882476886474828) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410071) (lf 10603986951) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 125351842578460) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 138001326563388) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059068) (lf 1153040261795479572) (lf 17249059068) (lf 17249059068))) (node (node (lf 125906229436579) (lf 954865384510095418) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107697) (lf 98963563118636) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 1022431474957811738) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 6936768496512700645414) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 1153022671488221232) (lf 548871)) (node (lf 1035920284480454790) (lf 1026933971449659397) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 116555749425196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161893) (lf 936839988602601510) (lf 7584161893) (lf 7584161893))) (node (node (lf 1006739467) (lf 3359079) (lf 1153040265822011472) (lf 1006739467)) (node (lf 131403519221927) (lf 10604118044) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1035926877858742324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 140753059471464) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 102263507337244) (lf 1812127763) (lf 1812127763)) (node (lf 134702322458773) (lf 1035930175722176540) (lf 134702322458773) (lf 134702322458773)) (node (lf 963886882651390098) (lf 1135020364117311566) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781975) (lf 7674674275065304383502) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008776339) (lf 125353251864620) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064438813) (lf 10603986998) (lf 33539064438813) (lf 33539064438813)) (node (lf 119311240331416) (lf 1022401787338113038) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244301) (lf 1153030366324899862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3227975) (lf 7969930285327948841008) (lf 1204363)) (node (lf 12416524455) (lf 117656670388310) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 837765192095285294) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 140752723509296) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 138546786959388) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 139646433230902) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 125351036682247) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1135020364117164060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368533) (lf 1026938369496318038) (lf 14564368533) (lf 14564368533)) (node (lf 1711436586065756268) (lf 8559982885914686996500) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4093878285) (lf 95666572230702) (lf 4093878285) (lf 4093878285)) (node (lf 16912982202) (lf 1035944473131794516) (lf 16912982202) (lf 16912982202)) (node (lf 17047404702) (lf 1022407285298987028) (lf 17047404702) (lf 17047404702)) (node (lf 3211543) (lf 1153024869035114522) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1153030368606601272) (lf 1105927)) (node (lf 3959775243) (lf 126452897726560) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 95665028546606) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 882808887701962812) (lf 1958091) (lf 1958091))) (node (node (lf 9961593105863934074886) (lf 3375485) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 98959670804508) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1144016568389992506) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7010591487311040937996) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238889312262) (lf 95668115922990) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716906541208) (lf 6443188252) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384967) (lf 139646433362010) (lf 14564384967) (lf 14564384967)) (node (lf 14093884496544902529086) (lf 7231952420594004721684) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 117656670355510) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 139648580960368) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 1022431474689376278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 7010591500505180471332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7969930293024530235454) (lf 1187975)) (node (lf 1433647) (lf 139646903238768) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9297996781644673400884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 1022435875822960708) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 126452897726469) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 116553870131228) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199888) (lf 1035940071327137868) (lf 114912791199888) (lf 114912791199888)) (node (lf 16443547861) (lf 7674512145478718750734) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972893717) (lf 126454441500774) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 138546787516444) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 1022401787203895308) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 1153011674626949142) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 1026922978548154426) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441185969646010416) (lf 6442893356) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407277777095) (lf 1022408385884373028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 7674674288259443916838) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 7674692308155511570480) (lf 286739)) (node (lf 2751782949) (lf 1135020364721520718) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 6443188268) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161833) (lf 828759095103651888) (lf 7584161833) (lf 7584161833))) (node (node (lf 1812062219) (lf 3539303) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904807) (lf 98959536521244) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432139) (lf 954875276826345526) (lf 14027432139) (lf 14027432139)) (node (lf 16040714415) (lf 5682263784414951669772) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 113258623778844) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 927853678659469340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 963886874932985940) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693418338862825528) (lf 1153025967741452302) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 102265185853586) (lf 138547391594540) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094074909) (lf 102265185370170) (lf 4094074909) (lf 4094074909)) (node (lf 12765696388194831515674) (lf 1022418280012775438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 1153012774407028762) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1153049059767681072) (lf 1597587)) (node (lf 15637749925) (lf 117656670568534) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 837765194645454894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 837765192095219740) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 918836585008037946) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 7969687071156861091852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 7516422149) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813353) (lf 116554675683356) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295802005) (lf 1144031961552781398) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050675347516) (lf 1153011674492731412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014032031887) (lf 918833288956182580) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 10604118106) (lf 4228341815) (lf 4228341815)) (node (lf 193520556769360) (lf 1022420479438716948) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326231) (lf 1153030366593335322) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3359063) (lf 1153040264211398712) (lf 581639)) (node (lf 12550758563) (lf 139647037456480) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 1144009971320225838) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 1022431477239513148) (lf 2056363) (lf 2056363))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550840499) (lf 954862082686615580) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 7822347340931912024140) (lf 62128917192783) (lf 62128917192783)) (node (lf 1024117) (lf 7674692288364302270476) (lf 1024117) (lf 1024117))) (node (node (lf 711652314142883974) (lf 102265185689658) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 138546787336220) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 1144039658134208608) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 8560136008302017871892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476983971) (lf 126452763508790) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044446) (lf 954858784151683116) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108474179749) (lf 140754333909014) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 7674701308757696561188) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187973) (lf 3318163) (lf 1153030369411907652) (lf 1187973)) (node (lf 26941189316623) (lf 95668115193884) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107537483) (lf 927840485727911988) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 1022431477910601798) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 10604306460) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 125351036895260) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 8486529206778466173004) (lf 5839167571) (lf 5839167571)) (node (lf 1040503) (lf 1153006176531857422) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 138549069406332) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 10603642924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 1022418279878557708) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 8560036930209727168534) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 1135009369739460666) (lf 56628540153895) (lf 56628540153895)) (node (lf 97322144410151951708749891) (lf 1135009369000722476) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 1153024869840420902) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7674701315354766327856) (lf 1138821)) (node (lf 3288670245) (lf 116557158809684) (lf 3288670245) (lf 3288670245)) (node (lf 7822338331541218279556) (lf 125351037239340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542600) (lf 1130506872374657072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403029131) (lf 3457387) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 113254932512796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 117654187327542) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 6936642381429482881036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 117656804573212) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 1026932871938015260) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486623764) (lf 1026937269984690260) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 1153040261392826382) (lf 1024123) (lf 1024123))) (node (node (lf 1946378261) (lf 918829990421299246) (lf 1946378261) (lf 1946378261)) (node (lf 8389107741) (lf 954875281792467020) (lf 8389107741) (lf 8389107741)) (node (lf 2064588) (lf 936826794463068174) (lf 2064588) (lf 2064588)) (node (lf 3326223) (lf 6936804518712649908250) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3440975) (lf 7969840217733447778360) (lf 106501)) (node (lf 8560118009301034123428) (lf 125353251864666) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 918829987938271278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1022431476971077688) (lf 614443) (lf 614443))) (node (node (lf 79174300680324) (lf 3408249) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318457376912) (lf 963865983540641820) (lf 97318457376912) (lf 97318457376912)) (node (lf 16040730831) (lf 963872581281824826) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 1153012773467504652) (lf 2007219) (lf 2007219))) (node (node (lf 954846693886673028) (lf 138546786828293) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639465) (lf 1144030862041055260) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 126450683084890) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549821) (lf 7010555462912068419604) (lf 16980549821) (lf 16980549821))) (node (node (lf 10671546511) (lf 1026919677798285319) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 10604118112) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 1022431474555158548) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 1153049058291286042) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3178841) (lf 1153025970828460092) (lf 1630343)) (node (lf 33538393350181) (lf 1135032459349426276) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 954862082686631988) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1044959920737026108) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600842271574581174406) (lf 3383707) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550824083) (lf 1026919677798285340) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 7896161338824648720460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 7674701295563557027852) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191810515078) (lf 117658348478550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178115550791936065562) (lf 7516979228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118211661586583) (lf 139646433362016) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718399) (lf 1153029266679037972) (lf 17114718399) (lf 17114718399))) (node (node (lf 55528894341157) (lf 138547525812278) (lf 55528894341157) (lf 55528894341157)) (node (lf 516157) (lf 1135002771930857516) (lf 516157) (lf 516157)) (node (lf 9003056068993060733092) (lf 1022420479841370138) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391789) (lf 1153035864822644772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3473761) (lf 8560262135479863541828) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 112160789856284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 98962489688116) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 1044959922079203408) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 98964972404764) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 139646432886812) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839151171) (lf 954876378217087054) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 7674593210272011567118) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 95666571690028) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 10603986988) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 1022424876948422668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 1026932874152804428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 112156226453548) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 936838890701586468) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473719) (lf 8560226090190170095654) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 7674674293757002055728) (lf 286725)) (node (lf 127005338427555) (lf 963883578881130574) (lf 127005338427555) (lf 127005338427555)) (node (lf 55530505183301) (lf 113256140750892) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274597) (lf 846767996055027750) (lf 7047274597) (lf 7047274597))) (node (node (lf 1646761) (lf 3457381) (lf 1153040265150922822) (lf 1646761)) (node (lf 97318524510351) (lf 10603986972) (lf 97318524510351) (lf 97318524510351)) (node (lf 927853687049044106) (lf 1144013269855109172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 3624108039) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 102260621656092) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1026933971449806926) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7969786151448175050766) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707979) (lf 113258623778860) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504365) (lf 98966650142772) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311374647448) (lf 140752723214348) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 1153024868766679062) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3342661) (lf 8560172052492199690288) (lf 1204359)) (node (lf 7046897705) (lf 116557158940756) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 138546787516460) (lf 1630279) (lf 1630279)) (node (lf 128108407095464) (lf 1022435874480783408) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 125351036813340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 126450683084854) (lf 15906480269) (lf 15906480269)) (node (lf 958515) (lf 1153002877862707212) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 9060483100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 113255738097692) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 1144030862041284692) (lf 14295916693) (lf 14295916693)) (node (lf 2089211) (lf 6789095454835348815892) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 1026916381478387758) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 963886879093735508) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114456223) (lf 140754333843470) (lf 17114456223) (lf 17114456223)) (node (lf 3293461) (lf 7010609509406131847194) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3342673) (lf 8560145035292481929272) (lf 1220741)) (node (lf 3154468899) (lf 125353251864672) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 963865984212058158) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879645328) (lf 95665028186140) (lf 11879645328) (lf 11879645328)) (node (lf 13893165199) (lf 1035930175722487866) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 8560081960708442816524) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 139646903238684) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716906541208) (lf 117655261069340) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511405016791359471638) (lf 125351842578522) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529086) (lf 1153018271562596372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 794653) (lf 112159112134710) (lf 794653) (lf 794653)) (node (lf 69823216672815) (lf 1135032461027147876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 846759199962005526) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3342681) (lf 8560262131081817030716) (lf 598041)) (node (lf 59927477723149) (lf 1135033558861054054) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564335817) (lf 1144013269854765108) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 1044959920871243838) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 102258474139676) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199944) (lf 112156629221452) (lf 114912791199944) (lf 114912791199944)) (node (lf 16980549861) (lf 8560262104693537964044) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 10604306528) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 1144039658134208540) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 1153049057888632852) (lf 17249059068) (lf 17249059068))) (node (node (lf 810740302977712260) (lf 963872583764852794) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 499769) (lf 1135006070465789996) (lf 499769) (lf 499769)) (node (lf 108203214782563847118798918) (lf 1022435873004388378) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 8560081975002093977638) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 7010609521500759752752) (lf 155659)) (node (lf 1035923583082487942) (lf 1026933973664432206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115941660810297348) (lf 117653784674348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 1022431475763118118) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812045835) (lf 3408231) (lf 1153049061915164752) (lf 1812045835)) (node (lf 105015240155279) (lf 138549069316124) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 1135006070466281524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 6493893502061884063756) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 102258473926663) (lf 3422740499) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 102262098051100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 1144027563506270286) (lf 1744981) (lf 1744981)) (node (lf 7852597337) (lf 7969822180245194080270) (lf 7852597337) (lf 7852597337))) (node (node (lf 102815008776331) (lf 7516553221) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 10604118070) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558312547387064394) (lf 1022407284896333838) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260685) (lf 1153035863883120662) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8560226095687728234544) (lf 1335435)) (node (lf 15637749927) (lf 117656670437462) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 95663954509870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 140749300523056) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 139646432804892) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920481182758551622) (lf 1035953265466703926) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811091) (lf 6789095450437302304780) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 125353386082332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 1144027563506122780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 1035945568885276758) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 1153006176934510612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87421577519247) (lf 1135002772535476270) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198964) (lf 116558836662356) (lf 138551150198964) (lf 138551150198964)) (node (lf 17047339166) (lf 1022413882368851988) (lf 17047339166) (lf 17047339166)) (node (lf 3227927) (lf 1153025968546758682) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3473749) (lf 7969930289725995352120) (lf 122887)) (node (lf 11745452195) (lf 8926396512) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 1035923578652721198) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022424880169648188) (lf 1958059) (lf 1958059))) (node (node (lf 96216999387275) (lf 3391869) (lf 96216999387275) (lf 96216999387275)) (node (lf 3557187619) (lf 837768490630152220) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412365) (lf 1026922977138868282) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 7674674273965792755724) (lf 1728691) (lf 1728691))) (node (node (lf 87421443301523) (lf 10604290102) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416516248) (lf 125351037190172) (lf 12416516248) (lf 12416516248)) (node (lf 16577667287) (lf 1035953265466703968) (lf 16577667287) (lf 16577667287)) (node (lf 17249067255) (lf 7969822183543728963604) (lf 17249067255) (lf 17249067255))) (node (node (lf 11208532131) (lf 8926265398) (lf 11208532131) (lf 11208532131)) (node (lf 140200551768223) (lf 1144052854421438588) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132901) (lf 1022435872735952918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 8560118002699601379364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3473755) (lf 1153035866567475262) (lf 1253511)) (node (lf 26941189349415) (lf 1144052852743716988) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1044959921273897028) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 10603429893) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299797) (lf 117653515976732) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912791167120) (lf 112157703012428) (lf 114912791167120) (lf 114912791167120)) (node (lf 16443547829) (lf 1153002877996924942) (lf 16443547829) (lf 16443547829))) (node (node (lf 466969) (lf 10604290160) (lf 466969) (lf 466969)) (node (lf 105015911211163) (lf 139646433361948) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 1022407284762116108) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 6494001593950499291158) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682362613892) (lf 102263507779642) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1597507) (lf 918836583665713196) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1022413883442593828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 8560118003799113007142) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 7969840213335401267248) (lf 548883)) (node (lf 3288670247) (lf 1135020364855738446) (lf 3288670247) (lf 3288670247)) (node (lf 125908377182403) (lf 126450683035692) (lf 125908377182403) (lf 125908377182403)) (node (lf 108807456308923179341512744) (lf 846773493613166640) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885902347) (lf 3342697) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 3624239132) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980293) (lf 112156629106742) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712428351662) (lf 6051198665889813790732) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403094675) (lf 113258757996572) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 954875276826345500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 8412679184486756958292) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 1153029266276384782) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 102265185853578) (lf 810743599364210734) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389107765) (lf 102265185501242) (lf 8389107765) (lf 8389107765)) (node (lf 16980287693) (lf 846754801915494414) (lf 16980287693) (lf 16980287693)) (node (lf 3244303) (lf 6789194537325686030362) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3440973) (lf 7010609525898806263864) (lf 1597603)) (node (lf 12416589993) (lf 117656804786262) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 9371783754641110941742) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 1022421581366280248) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 918829986595848220) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 927843784262795322) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023669) (lf 8559982881516640485388) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 8926396444) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 1026937269984591900) (lf 3825655861) (lf 3825655861)) (node (lf 16443416725) (lf 8486529212276024311894) (lf 16443416725) (lf 16443416725)) (node (lf 17249050869) (lf 1153012774004375572) (lf 17249050869) (lf 17249050869))) (node (node (lf 10671579279) (lf 954862085975212084) (lf 10671579279) (lf 10671579279)) (node (lf 4228341807) (lf 139648580960346) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1022424877485293588) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 8560226083593100328986) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171591) (lf 3424599) (lf 1153049060304551992) (lf 1171591)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 1135002771931398190) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 972880880249536572) (lf 1663147) (lf 1663147))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170915) (lf 963869282075574300) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 927853679867445324) (lf 62127843418185) (lf 62127843418185)) (node (lf 958565) (lf 7969840193544191967244) (lf 958565) (lf 958565))) (node (node (lf 7895918115861830975622) (lf 113260301951054) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 139646433181724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415255) (lf 126451354222688) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249067199) (lf 1153024868632461332) (lf 17249067199) (lf 17249067199))) (node (node (lf 12013854883) (lf 8926396470) (lf 12013854883) (lf 12013854883)) (node (lf 139650795946142) (lf 963865983540641836) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 1022413882771505178) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 1153025969217847332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3375457) (lf 7969930296323065118788) (lf 1253509)) (node (lf 34637904994319) (lf 98966650126364) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 7896161325630509187124) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 1022435875957178438) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 2953019397) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 126450682740764) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 1035940071998275660) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 7674584203072756809742) (lf 974951) (lf 974951))) (node (node (lf 12416393367) (lf 139648581017726) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 102265185058860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 846753702403866636) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 1153012774138593302) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199971) (lf 1144016568860000314) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 1144016568389681196) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1022424878559035428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359031) (lf 7674701309857208188966) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7969849220534656024624) (lf 1204357)) (node (lf 3825541157) (lf 116557293027412) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 7516979244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542568) (lf 1022421580829409328) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 116553870049308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513101) (lf 117655261069366) (lf 15906513101) (lf 15906513101)) (node (lf 13577312605488510795824) (lf 7231790286609372577804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 8926216220) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 112157702848540) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308434414017740820) (lf 1035944469373648980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 1153049057485979662) (lf 1040507) (lf 1040507))) (node (node (lf 1946378253) (lf 927837189676056622) (lf 1946378253) (lf 1946378253)) (node (lf 33538661785629) (lf 112160790020172) (lf 33538661785629) (lf 33538661785629)) (node (lf 16913170636) (lf 1022431474152505358) (lf 16913170636) (lf 16913170636)) (node (lf 3178773) (lf 7010591495007622332442) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3457359) (lf 8560136028093227171896) (lf 172037)) (node (lf 1400875) (lf 7516930053) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 927837187193028654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 972878681226281016) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3424633) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879694504) (lf 95663551791132) (lf 11879694504) (lf 11879694504)) (node (lf 14027448463) (lf 963872582355566650) (lf 14027448463) (lf 14027448463)) (node (lf 2023651) (lf 6789194529629104635916) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 138547391594524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466997) (lf 117653784674332) (lf 466997) (lf 466997)) (node (lf 65426915254343) (lf 7516979290) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980484285) (lf 7231916391796985692180) (lf 16980484285) (lf 16980484285))) (node (node (lf 12819095703) (lf 98964972896308) (lf 12819095703) (lf 12819095703)) (node (lf 8523341871) (lf 138549069316192) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1022435872601735188) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 7674593222366639472676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335877) (lf 3211609) (lf 1153029269363392572) (lf 335877)) (node (lf 26941055082509) (lf 1144039658604183652) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 963869282075590708) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 140750105829436) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 837768498751226002) (lf 1035926877187244060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553901283135817486237712) (lf 954875278705459276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566549) (lf 1153025967607234572) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 10604290138) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 138546787385372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577650887) (lf 1144052852273938528) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099734106302) (lf 1153030366190682132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 139646903238710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325425) (lf 1144009971319816236) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 1130506870898262042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 8560262117887677497380) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3490145) (lf 1153040265016705092) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 113260301500444) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980291) (lf 98963563429940) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 140751447810128) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 98959536390151) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 918836583665713180) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 963883576398102606) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 8560036925811680657422) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 98964972404780) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 10604118060) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764553) (lf 1022425976460066828) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 1153018271696814102) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 112159112429644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 112156629106732) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1022435873675477028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 1153035864956862502) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 7969822198936891752496) (lf 548869)) (node (lf 783718705347707014) (lf 113258623877198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042086981) (lf 116554273030188) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161895) (lf 1022424878693253158) (lf 7584161895) (lf 7584161895))) (node (node (lf 7379454317793767374980) (lf 3506533) (lf 1153049061244076102) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 125354929586204) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 8486529193584326639668) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 140751984681048) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 9060139036) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 102261024309276) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 1035941170838765646) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 8560081961807954444302) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224881745549475850) (lf 8926265388) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 33539064504349) (lf 98966650486836) (lf 33539064504349) (lf 33539064504349)) (node (lf 977398781112287384) (lf 1022398488803180558) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178765) (lf 7674701301061115166742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3162439) (lf 1153029268558086192) (lf 1335431)) (node (lf 11342766245) (lf 1135023663256404052) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 139646433361964) (lf 47834058006599) (lf 47834058006599)) (node (lf 909421) (lf 1044959919931719728) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 126450682658844) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 7516979254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 6493929530858903093260) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 125351036682245) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 113256140750876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368581) (lf 117654187360342) (lf 14564368581) (lf 14564368581)) (node (lf 2056379) (lf 6936669407425293664276) (lf 2056379) (lf 2056379))) (node (node (lf 1946329101) (lf 1035923580733145134) (lf 1946329101) (lf 1946329101)) (node (lf 12685099188) (lf 116558836531284) (lf 12685099188) (lf 12685099188)) (node (lf 17047404750) (lf 1022399588717477908) (lf 17047404750) (lf 17047404750)) (node (lf 3326229) (lf 7674692296060883664922) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3375445) (lf 1153025970560024632) (lf 1351813)) (node (lf 3959808043) (lf 126450683084805) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 963865985285799982) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 855787289937690684) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1135002771930857500) (lf 1466419) (lf 1466419)) (node (lf 16040714383) (lf 102262098362426) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 1153018271025725452) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 139647037456412) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416614568) (lf 1135024762163740700) (lf 12416614568) (lf 12416614568)) (node (lf 14564384979) (lf 126451354222682) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884832141374) (lf 6936804515414115024916) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 794649) (lf 113258623778870) (lf 794649) (lf 794649)) (node (lf 105015911243935) (lf 126454441312358) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 1022424877619511318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 1153018272636338212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3359067) (lf 1153040264479834172) (lf 598057)) (node (lf 90673421238059478307651620) (lf 138547391594608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 837768493180338228) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1022425980218163268) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 10604306437) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 112155286749212) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 112157702963276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 1153040261258608652) (lf 16980549845) (lf 16980549845))) (node (node (lf 204821) (lf 125354929856612) (lf 204821) (lf 204821)) (node (lf 103916399648923) (lf 126451354222620) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 2105598) (lf 6493947550754970746902) (lf 2105598) (lf 2105598))) (node (node (lf 1026913085091496068) (lf 102263507648570) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 499761) (lf 102258474139692) (lf 499761) (lf 499761)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522863) (lf 1153018272770555942) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7231970450385677025328) (lf 286731)) (node (lf 1035923583015338118) (lf 113258624057422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904068) (lf 117654187327532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047258153) (lf 1022435873809694758) (lf 7047258153) (lf 7047258153))) (node (node (lf 2885787659) (lf 3424615) (lf 1153049062452035672) (lf 2885787659)) (node (lf 131404458762415) (lf 139648580960284) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124497688531386436) (lf 102261024309302) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 7674485122781442850828) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570224147) (lf 102263641554972) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 1135009369000722460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 8486529207877977800782) (lf 48933972369477) (lf 48933972369477)) (node (lf 7047159865) (lf 1153022669206519822) (lf 7047159865) (lf 7047159865))) (node (node (lf 837756402512576650) (lf 8926396460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860061) (lf 138549069316150) (lf 68723570860061) (lf 68723570860061)) (node (lf 1558312547387064346) (lf 1022408384407977998) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326221) (lf 1153049058022850582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1153035865627951152) (lf 1597579)) (node (lf 11879653541) (lf 1026938371710943318) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 95665028251694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 140754334122032) (lf 909411) (lf 909411))) (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 810743593928343580) (lf 7583703087) (lf 7583703087)) (node (lf 100949364581849158054887438) (lf 139646433361974) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 6936669403027247153164) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 126450682527749) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 963886874261880860) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 117655261151318) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756220) (lf 6789140490831622602772) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 105014032031895) (lf 1144009971790233646) (lf 105014032031895) (lf 105014032031895)) (node (lf 16912982196) (lf 1144030864188883028) (lf 16912982196) (lf 16912982196)) (node (lf 139652339712158) (lf 1022418280415428628) (lf 139652339712158) (lf 139652339712158)) (node (lf 3277079) (lf 1153029267081691162) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3490133) (lf 1153035866164822072) (lf 188423)) (node (lf 12550791339) (lf 138547391594592) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 95665028595758) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 891816086956720188) (lf 1859787) (lf 1859787))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959873587) (lf 918833285130780700) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1135009369001164858) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 1153022669072302092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 10604306486) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 126450683035676) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384919) (lf 125351842578528) (lf 14564384919) (lf 14564384919)) (node (lf 141304358953151) (lf 8560117993903508357140) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11476967587) (lf 9060483126) (lf 11476967587) (lf 11476967587)) (node (lf 105015844126878) (lf 95661135872044) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705812644037) (lf 1044959918186889238) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211559) (lf 1153022670682914852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3490139) (lf 1153040264614051902) (lf 1384583)) (node (lf 26941189349391) (lf 1144052852877934716) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 7822338320538517733428) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 140752723673156) (lf 16980484325) (lf 16980484325))) (node (node (lf 401425) (lf 10604290076) (lf 401425) (lf 401425)) (node (lf 93091568025198314593337380) (lf 6040240156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912656949392) (lf 1135019264605683788) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443416757) (lf 1153003977508569102) (lf 16443416757) (lf 16443416757))) (node (node (lf 729113) (lf 10604306544) (lf 729113) (lf 729113)) (node (lf 102816351084699) (lf 1144052852273938460) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288983) (lf 1022408384273760268) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 102263641997370) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 102261024309292) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 1022418281489170468) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424565) (lf 1153022670817132582) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 8560136023695180660784) (lf 548899)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 117111747322053) (lf 7516930092) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608659657) (lf 1022420481317765168) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5033385995) (lf 3359083) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 102258474057756) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980237) (lf 113256140750902) (lf 13758980237) (lf 13758980237)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 116553869918215) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 963882476215304220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 963886876006727764) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693418338057388088) (lf 1153030365788028942) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 102264984453258) (lf 95666437537838) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094009373) (lf 1144016570537721914) (lf 4094009373) (lf 4094009373)) (node (lf 1736908) (lf 1022424877082640398) (lf 1736908) (lf 1736908)) (node (lf 3260687) (lf 6936768489915630878746) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7231970454783723536440) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1135024762768031830) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 7600977388355065577518) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 1022424879901212728) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583703081) (lf 927837185984806940) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 927843785336537146) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 1153006176397639692) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 7516422151) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655849) (lf 1035944469373550620) (lf 3825655849) (lf 3825655849)) (node (lf 9002984002601856041108) (lf 1144031961552912470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249050861) (lf 6789194534027151147028) (lf 17249050861) (lf 17249050861))) (node (node (lf 12819095707) (lf 98964972716084) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 125354929586272) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 1130511268542185492) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 1153035864151556122) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3473751) (lf 7674701321951836094524) (lf 1237127)) (node (lf 26941055131661) (lf 1035953267681312868) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 1144009971320356910) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 1022435875286089788) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 98962086723612) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 8412643151291691417676) (lf 62128917192781) (lf 62128917192781)) (node (lf 958549) (lf 8560136003903971360780) (lf 958549) (lf 958549))) (node (node (lf 963853893275631750) (lf 113260301967438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 125351037239324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430134471) (lf 1135033558256894048) (lf 14430134471) (lf 14430134471)) (node (lf 17114783983) (lf 7674701299961603538964) (lf 17114783983) (lf 17114783983))) (node (node (lf 1351717) (lf 9060614198) (lf 1351717) (lf 1351717)) (node (lf 4228358201) (lf 95663551791148) (lf 4228358201) (lf 4228358201)) (node (lf 9003074085041039229092) (lf 1022418280818081818) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326247) (lf 7674728330355460833316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384581) (lf 3408225) (lf 8560226106682844512324) (lf 1384581)) (node (lf 34637770743823) (lf 10603642908) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107521091) (lf 954862083492184116) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1044959921408114758) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 8925839388) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 7516635164) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 1144026463994773580) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 1153011674090078222) (lf 974935) (lf 974935))) (node (node (lf 14563877015) (lf 139648581034110) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 112160789856300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 1022420478901846028) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 6936768487716607623190) (lf 3547567) (lf 3547567))) (node (node (lf 56628540137507) (lf 927853682350473292) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624713411) (lf 927853678659469356) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 936838889090973732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 1153025969352065062) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8560145030894435418160) (lf 1335429)) (node (lf 7046766629) (lf 1026937272199315540) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 138546787385388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 1022424879364341808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 117653515894812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432077) (lf 6443188278) (lf 14027432077) (lf 14027432077)) (node (lf 13577312604388730732592) (lf 7305577262904345001996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 9060433948) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1144026463994478620) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368595) (lf 116555749523540) (lf 14564368595) (lf 14564368595)) (node (lf 1007707) (lf 6789077440436839301140) (lf 1007707) (lf 1007707))) (node (node (lf 4093878299) (lf 927837189810274350) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810925) (lf 112160790151244) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114521807) (lf 1022435872199081998) (lf 17114521807) (lf 17114521807)) (node (lf 3195157) (lf 7231952423892539605018) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3178833) (lf 1153024871048380472) (lf 303109)) (node (lf 3154485291) (lf 8926396506) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 927837188266770478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 1022435875017654328) (lf 1958125) (lf 1958125))) (node (node (lf 112159649513604) (lf 3449251) (lf 112159649513604) (lf 112159649513604)) (node (lf 97318457376912) (lf 95663954444316) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967695) (lf 102261024571450) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023635) (lf 6936768482219049484300) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 138546786828295) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 117654187327516) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 138546787385434) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131196) (lf 7674638249566820237332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819095695) (lf 1135006071070359604) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148527) (lf 139648580960352) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1044959918052671508) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 6789194542823244169252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3227993) (lf 1153030368875036732) (lf 335889)) (node (lf 33538393350157) (lf 1144039658738401380) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 98962086740020) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 140754334220348) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 98963563118620) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 9298113888429124780108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566517) (lf 1153029266142167052) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 10604306522) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 139646433230876) (lf 105016045559987) (lf 105016045559987)) (node (lf 14430036119) (lf 9298194966416557129828) (lf 14430036119) (lf 14430036119)) (node (lf 17249059068) (lf 1153035863748902932) (lf 17249059068) (lf 17249059068))) (node (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516153) (lf 837768490630152236) (lf 516153) (lf 516153)) (node (lf 1892455) (lf 1022424877887946778) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 1153049058962374692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3514795) (lf 1153049061109858372) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 116558836432924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1026919677798645812) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 140752723771472) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 98965106622492) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 927843783054671900) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 963883577471844430) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 8925921324) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 139648580960300) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764505) (lf 1022431474018287628) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 7674674279463350894614) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1135019265209892940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 112157702848556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1044959919126413348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 6936804530807277813808) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8560118009296671146032) (lf 90119)) (node (lf 8486285992611741450374) (lf 113258623926350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 116554675683372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274537) (lf 1022425978204897318) (lf 7047274537) (lf 7047274537))) (node (node (lf 1138699) (lf 3539301) (lf 8560262142076933308496) (lf 1138699)) (node (lf 97318524477583) (lf 126454441230364) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921869) (lf 1026919678603984948) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 140752723837016) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 102258473926661) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 1026922976333217820) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 113257214640206) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 1153018271159943182) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368996933625331722) (lf 9060483116) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 68723570860085) (lf 102265185058870) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311374549144) (lf 1022399588314824718) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 1153029266813255702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3211591) (lf 1153030368069730352) (lf 1597575)) (node (lf 11879653543) (lf 1144030862511161428) (lf 11879653543) (lf 11879653543)) (node (lf 56630151012419) (lf 810743596881182766) (lf 56630151012419) (lf 56630151012419)) (node (lf 893027) (lf 140749300326448) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3539313) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 7516553244) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 138546787385398) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1153003977374351372) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 125353251864604) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 113257214492700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449557) (lf 117655261102166) (lf 16443449557) (lf 16443449557)) (node (lf 2072701) (lf 7674539170375017906196) (lf 2072701) (lf 2072701))) (node (node (lf 4093878293) (lf 95666438012974) (lf 4093878293) (lf 4093878293)) (node (lf 138551150198964) (lf 1026937273877037140) (lf 138551150198964) (lf 138551150198964)) (node (lf 14362984606) (lf 1022401787740766228) (lf 14362984606) (lf 14362984606)) (node (lf 3162391) (lf 7969840201240773361690) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3391829) (lf 1153029269094957112) (lf 1613957)) (node (lf 3959775267) (lf 126452763508832) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 95663954804782) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 1022421581634715708) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 1144009971319816220) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 1135009369001033786) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 6936804511016068513804) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 10604306476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 1144031961552699420) (lf 12416614552) (lf 12416614552)) (node (lf 119311441748119) (lf 138546787516506) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832075838) (lf 7010591491709087449108) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1297089471120080912) (lf 116557158711350) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 140200551866543) (lf 138549069316208) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 6936804524210208047140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 1153049060572987452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 138547525812336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 837768494254080052) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1022431477776384068) (lf 8389501005) (lf 8389501005))) (node (node (lf 139277) (lf 125353386082309) (lf 139277) (lf 139277)) (node (lf 31339638464533) (lf 113254932594716) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 1026932871938179148) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549813) (lf 1153049057351761932) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 126454441484390) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 1144040757645852700) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 1022399588180606988) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105596) (lf 1153006177068728342) (lf 2105596) (lf 2105596))) (node (node (lf 8412526037914533249156) (lf 102263641866298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 466993) (lf 112155286749228) (lf 466993) (lf 466993)) (node (lf 108203214782563297027211302) (lf 140752723329050) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 7010591501604692099110) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7305757426680649449520) (lf 548875)) (node (lf 1384489) (lf 113258758275150) (lf 1384489) (lf 1384489)) (node (lf 117111747289283) (lf 117655261069356) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161865) (lf 1044959919260631078) (lf 7584161865) (lf 7584161865))) (node (node (lf 5033271307) (lf 3457383) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 95660598984732) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386380) (lf 1144016568389681206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718383) (lf 1152999579327774732) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422773267) (lf 113254932381701) (lf 3422773267) (lf 3422773267)) (node (lf 9002857885867424759956) (lf 1144016568389681180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 1035941171509903438) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693418338862825560) (lf 1153024868229808142) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 86871821664394) (lf 9060614188) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094074925) (lf 139648580960310) (lf 4094074925) (lf 4094074925)) (node (lf 1558312547386998810) (lf 1022413881966198798) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162383) (lf 8560036932408750424090) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1153040263674527792) (lf 1335443)) (node (lf 12416524453) (lf 1026938369496236039) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1144009971319881774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 846777891659677752) (lf 909387) (lf 909387))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 95661135872028) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758551566) (lf 7822338323837052616762) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987))) (node (node (lf 83418980840614172431630340) (lf 126452897726492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 116554273030172) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 1135024762163822678) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065690684) (lf 7231862348601457147924) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10671579287) (lf 98964972421172) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 10603987034) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 846758100450377748) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 8560181047596826542106) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3539285) (lf 8560262128882793775160) (lf 319495)) (node (lf 11745452171) (lf 139646903238752) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 1135002771931267118) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 936852083230507068) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691405347) (lf 927840484519739420) (lf 3691405347) (lf 3691405347)) (node (lf 53331750412361) (lf 1144016568390123578) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 7010609501709550452748) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 102265185673274) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 7516930076) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1135032458745249888) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067247) (lf 1153022669609173012) (lf 17249067247) (lf 17249067247))) (node (node (lf 12013838499) (lf 125353251864630) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 918829986595848236) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 140752723296278) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227943) (lf 1153024869706203172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3539291) (lf 8560181070686570725444) (lf 1646727)) (node (lf 34637904994343) (lf 10603560988) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996995) (lf 918833286473154612) (lf 5167996995) (lf 5167996995)) (node (lf 15906676941) (lf 140754334285892) (lf 15906676941) (lf 15906676941))) (node (node (lf 663569) (lf 10603429895) (lf 663569) (lf 663569)) (node (lf 93091568025198314593337364) (lf 6442893340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1144026463994642508) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8559982882616152113166) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 138549069389948) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 95668115193900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287332425) (lf 1022413881831981068) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 7674593214670058078230) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 1135009369605242938) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033746499) (lf 102262098051116) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 846766896543399972) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473717) (lf 7969840207837843128358) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424579) (lf 1153024870511509552) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 963886877416013908) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 138546787336236) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608659625) (lf 846773495223779376) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9597722763) (lf 3391851) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 112155286667292) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432133) (lf 116554675683382) (lf 14027432133) (lf 14027432133)) (node (lf 13577312605488510992464) (lf 6789068428839538032652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 117656670355484) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 112156629106716) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308436063486623812) (lf 116554675732564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693417238545760312) (lf 1153035863346249742) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 837756402512576650) (lf 837765197128482862) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107757) (lf 927853684028194892) (lf 8389107757) (lf 8389107757)) (node (lf 2064596) (lf 1022425976594284558) (lf 2064596) (lf 2064596)) (node (lf 3293455) (lf 1153018271965249562) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7674692312553558081592) (lf 1089541)) (node (lf 15637881001) (lf 8926265434) (lf 15637881001) (lf 15637881001)) (node (lf 7896134315035445444742) (lf 7822338317239982850094) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 1022425979412856888) (lf 1007659) (lf 1007659))) (node (node (lf 112709673787531) (lf 3375481) (lf 112709673787531) (lf 112709673787531)) (node (lf 91882494582086001678942224) (lf 954858784151683100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 954865382027067450) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 1153011673955860492) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 9060614172) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466999) (lf 116555749425180) (lf 466999) (lf 466999)) (node (lf 1761367) (lf 125351037239386) (lf 1761367) (lf 1761367)) (node (lf 17249050813) (lf 6936768486617095995412) (lf 17249050813) (lf 17249050813))) (node (node (lf 105014031999119) (lf 1026919680013271092) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 126454441230432) (lf 4228309039) (lf 4228309039)) (node (lf 811075) (lf 1022425976996937748) (lf 811075) (lf 811075)) (node (lf 3244315) (lf 1153040262198132762) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3490135) (lf 7969849227131725791292) (lf 1368199)) (node (lf 24741897609229) (lf 125353251962980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 927840484519755828) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1044938474623098940) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 98962489376796) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 9371873843126332932172) (lf 62128917192777) (lf 62128917192777)) (node (lf 958517) (lf 1153024868095590412) (lf 958517) (lf 958517))) (node (node (lf 963857191877664902) (lf 116558836834388) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124558541550600218) (lf 126450683084828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14430134423) (lf 138546787516512) (lf 14430134423) (lf 14430134423)) (node (lf 17114783935) (lf 1153025968144105492) (lf 17114783935) (lf 17114783935))) (node (node (lf 55528894308389) (lf 138547391594550) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358193) (lf 95663954444332) (lf 4228358193) (lf 4228358193)) (node (lf 8707908163813707907236) (lf 846761398985261082) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 7969876235535350530084) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3440993) (lf 1153035866970128452) (lf 1646725)) (node (lf 34637770711055) (lf 102265185058844) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107521035) (lf 963869282746941492) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 1022435876628267088) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 9060057116) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 138546787041308) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 954876377143345230) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 7305658328797149446158) (lf 974903) (lf 974903))) (node (node (lf 12416393365) (lf 95666437472300) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 116558836432940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 1130506869958737932) (lf 6510288921) (lf 6510288921)) (node (lf 3383707) (lf 7231916392896497319958) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 112159112298572) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 954875276826345516) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1022431475628900388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 1153030367398641702) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1153025970023153712) (lf 1597573)) (node (lf 3825606697) (lf 1026937269984591879) (lf 3825606697) (lf 3825606697)) (node (lf 8412670172895966150788) (lf 139646433230892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1049465172316979368) (lf 936845486160740400) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 6040158236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 7516930102) (lf 15906480325) (lf 15906480325)) (node (lf 974965) (lf 7674512144379207122956) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 8926265372) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 954876376337989660) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 1135023662652194900) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1153003977911222292) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 963865986829303854) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 113260301647950) (lf 68723570810909) (lf 68723570810909)) (node (lf 14430101663) (lf 1044959917650018318) (lf 14430101663) (lf 14430101663)) (node (lf 3227925) (lf 7674674281662374150170) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3211601) (lf 7674701319752812838968) (lf 565253)) (node (lf 3020251171) (lf 138547391594586) (lf 3020251171) (lf 3020251171)) (node (lf 1646665) (lf 9371873826633658515502) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 1044959920468590648) (lf 1941731) (lf 1941731))) (node (node (lf 112159850864772) (lf 3473785) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879694480) (lf 1026916379263352860) (lf 11879694480) (lf 11879694480)) (node (lf 13893197967) (lf 102262098313274) (lf 13893197967) (lf 13893197967)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813060) (lf 138547525812252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466985) (lf 1026938369496236060) (lf 466985) (lf 466985)) (node (lf 12618104419557713788998) (lf 139646433230938) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 7969786154746709934100) (lf 2089087) (lf 2089087))) (node (node (lf 855771350710796430) (lf 1144013270325116980) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 1035953269224816740) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 140752723279892) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 6936768495413189017636) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3277145) (lf 7969930291925018607676) (lf 598033)) (node (lf 33538124849165) (lf 126452763590758) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 98962489393204) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 1022424880303865918) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 1135006070465789980) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461164236816) (lf 9371900864724097204300) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852564533) (lf 1153030365653811212) (lf 7852564533) (lf 7852564533))) (node (node (lf 204823) (lf 10604290144) (lf 204823) (lf 204823)) (node (lf 105016045559979) (lf 1035953265466703900) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577650839) (lf 1144039658134306916) (lf 16577650839) (lf 16577650839)) (node (lf 17249059068) (lf 8560262109091584475156) (lf 17249059068) (lf 17249059068))) (node (node (lf 88255274414891845003001860) (lf 927843786745823290) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516145) (lf 98962489376812) (lf 516145) (lf 516145)) (node (lf 65427989127239) (lf 1022425977399590938) (lf 65427989127239) (lf 65427989127239)) (node (lf 3522861) (lf 6789194543922755797030) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3391845) (lf 8560226107782356140102) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 117658348077084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893198019) (lf 98963563479092) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 140751448006736) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845489248256140) (lf 3624108037) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447573) (lf 954865381221548060) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 113256140849230) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 6936768483318561112078) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 102263507337260) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 95668115603502) (lf 4094124061) (lf 4094124061)) (node (lf 119311374647496) (lf 1022435872064864268) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 1153022669743390742) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553286) (lf 1144026464464650316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 1135019264605519916) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 140752723410980) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7010591507102250238000) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474e120837d23114746163832f0649204e40986b1102a22ca8e7c7e31005430e86186b0a39b084470751b9a372019a8e5c067237202d28e4cfcd0b8a411a8e3d0bd1015219643288d910e616c23c7c8a51105031602588c50f1e03128e2c04b01891df645a877d00cd470e26e91a3a346019a8e0c881117a233a8dfc17301090a161428206a37b21643d3c8c50f4d46ee447886a9157233445586b090ab071c42a87aa933f09c429e899e8f3b231c3ce51b9a35a1dea8dbc103028943f60ba81508f0f43f43c347f7917a1fda5f1c391072a2f8a456c8bd115a1ac23f5c8cd0fd5217645a885ca36b1eec8d9c8c50f1d46c60e391af90ba215645a87be8bc71bfc29f88550bc546b64638786a3571e1c46387a8a35301343d48144a34f0ffc28b477f80ce1dfc42f51a3a3461df28d2c85d234722d442051a185ba0d0a8cfc7250751467602982a28f8b22d43e24a5d94b62974042509381ee0212436d09307d11d260bd808483271bec27b858d10da21f440288e106ae18c43a44191832600a40c8519ba12e1b6c3148728a333020427551978cd20e5c397519585b20b5c23d514f8e461a3c8a74807900e205443751938e461c14343875aa1731c7c1df915e848f42e443241db8482091c0ed5169a2d21d6a429c8bd10a5464607e8084a31f2054403518d8ff2223e452888ea2131c7c1df910891af235c3fe87438e361d0c3548352a31742f446451898e3e0ec4884518781fa13b48c2c0830585460e3648654a303197c892517f919a21d241bc8d9106d179e2da85e6a2fb1be433d8740a27310a42f1487b90f644e28bdc61b22f308cc1a6517788c202128bac4f70b151ece46287b2a2e71dfc0335171846218828b7c4f70a8145b62f8861e8eef1ddc3eb516b90ce1d028b4c6bf06dd226633a87408c77226431d47718ee2232a885c4cd0d35219e38e88d711b61ddc3b888c910ce442c314872ea2571c7423886672255459e1268654a2cb0b5c16c847b0ca9458e46c8864a2731c742c7858d0c5e44e23a3c71b0e8d458646588cd1019457e37e874490f71c6446b88db0eee1dc4464886722bd1dce3b9887aa2bf163c2c686290d421ca28aec11902b1160e33a86fd0e8115fe2b385408a0315fc0408582857f1404281803485770afc03d82baa2b721943bb889d0d351206341871b0dfa0f0c3a1447f890211fc01a51598e361ca48abc7e522ab1c6c37c867b0e85454e11a861ea2a316f434484350e1217f28a7c3c70eb5453611582250ba9452e2de85c1040d22563bb88950c7545263b9886ca28f199c8a2c71b22861ca4857c8c90eee219446b90aea28711cc340871b0d3e1a843a084e90b1545064668866a25b196c33a912d0e8111ee23e847b006913a62748866a27f00c40c7513d8d9a0fee05383fb024200d289dc2b30d3144e63538740a26f16fc2e08034a26b1bec3a04835914a20d2899c6992263232c466889ea25f424444e512d88e21c6c895c8db0ee2219c46b877711921ca4350858aa25319d4893c71b0e854496159869aa24719bc32a51218b761b8c33685d4a23f232488ec77711ae1d027abcf57034a3b6a88dc1d304194466068824d078a0a7a88bc24d053d4456154869a8fcb441446b47758eea1f92889c3e10649223645e888ca223091413c510f847a0aa413c4347868e18ea2f3c4290bcd215644788a510a9443631d886b114a2262885c71d0b161a843965109859a0d4a3a0c71b0e81441e432910591b223223f1c8a50fc5440e102868b04111dfe44d877e8bd70fcc21c428980ae17ac1448206862b011411281cb03cd0c2e18586b90629440602b8227050a081287fc79d21fb231c3de50fb822e0454366405b80ba016c04580aea1f30b441b750f78a8a152c36650f5808605dc04250f38be2116c2ad50f1839607940f190ef8dd60c3a876c1cb03c943ae187830b0dd608c430f50e9861e1bb42e6841ca1cf01641fb8479086d43960bd846721c1438e34484790ca9156e02b855aa1c3015c1148084a1bf044c09b50dd822605dc09b455b841200cc21d45558ab6155436650db88ae12d427550d98ea60f441e9836b0d160a7286bc05908b60212869c04121a543562de87230e0a1b32869c113060204da868c4650c4102e602080b88f87231c3e150cd80ae4332867c22500ae072c10450cd841200740424001801e001c000806708561de4412c8c510491cc63bb88c90e61432e38c87fd100a1ddc3b988c910da16342c786a10c521cc2864c7210cda1b8c39e50c788ca0212862d0c50e6223243bb87fd11520d4c31a86b0a18b189c31586b106a6430e45688bd10014306088813ca17f13c42b3853ea17b23643fe50bba15616c285cc8d910e513a63b888da89c7138c03e84e8a16f132c236848ea16b070c5b250b385a20c4a2e9c5bb0ba542c63d588b50f2542be38d868108e61d04353858aa15b1dd440950aba12221ca854c4110069429e2dd84170bb5429636e8669073a1caa84ec3550d464272851c8db0fff23343ff50a185920d4a84fc4cb0b6142761ab862b0e55225e38d886510ce1ddc3b888c911b61ca43128740868f233444b4345868e01fc1a2509b8ada1bd484cc6d706761c4a84bc71d09e6162a84ac2a70d060eec1f487432127202c848c8d911ad423e23684290955186e03c807f0585186630c80830c35) (ReplayFast.packedGroup 6 0x8ac102525f82ee0d0a92ec2f5026d496e8a0858aa4b30e7c3955257880e49564048066a4a7231c387925190a222da927c24d0545488e3369222a49b027c069524b8ee222e2924c11902e60542923c17b0b0d49160bd8588a48708dc30e52418da6180c388523f910221a291ec6d10ae2425445c8712a4771dec3e981f8a4730a7c150824b041148de29f885310d148d60bb8136a46709341b752318c7e1b3206dc09f01b548be2dd84170a6a48b687d8136a2bf180c331915ea32f465c84b522b8cd21caa84ad1410ee24252914c76b0f21489e3d3876ea44b1ba42e952238dc6174a910c09f01a9487e28b8885909a221290ec6670e51486e33786e9082e174a45ec4cb1179486636892178cce47f4883872881b303dc06c5215907621aa909c6710e7948462b885b0a41f15242c351ff8ee616c28fec4f7239711c42c551b78b2610728cdc4730b15465e28b884910d145d636a85710e1d45a6238858ea2bf10142e3515d8ada1c3a89cc2350c4120e641c88530a7d443e11e863aa20b0fcc21d50f18ad21c3a84bc471212d43660da90d8a1d300e48e550c5808e43a2850c22f0691427638c90c48143014c05045e38b6a178a0c9c71f0325425638c919aa11f011487848d98e324272466c71b2129231e37f9138918b1c8c8b448bd8cfa423a45dc5b523fd22d60d38eac91671c7c85048b1809a46da142c057050922be38d910483b700f40ed48a98e3a45d2452c719232d228e0b98342913719e488748898e36457a43fc0f905850d5e38f83568b8f16cc2e3412b807604aa0eec03d03b9077e01e81de881300fc2044407807e101a205c03f081502ce01c80b2815f00e405740b1807202c205ac0390169051e0268146828b01340a24149809a05220a1c04d028504be01d812e8187012c06140c78096031a064c04b019107ee02781fa83fb013c0fe41f9809e07e2098c03b0261103601f840c83ff013c0ff412d807604b2216c051085910be028842e88570144215443180a210c23a2c71b0e8917962da85e48fb323343ec4831919a20c2423c8cd108d21f6466887e8f0323643c0485191b22222415c8d910a11fce46c87f2802f226c00b481f9136207a3e8c89b0fa11f1e44d87c68f17226c3c5479591361e52414c89b10551db645a876c903b22d440e47cf916a1f3a3d5c8b50f551e7e45a879e902b22d441447fb902a1fea3f8c8150fe11f7e40a87de90af21f442b484d90fa213231dc8a50c75224e45288a287e322f41f84881917a22ea3f6c8bd0fd9212645e8848904722f444048099012208a438c8091125218e404886290872024421482f901220ba3f3c8710fcd1f4e43887d28f9321c43e4476b918e1daa40dc8c710351ed646387b48147231405147cb918a1f2a358c8b30d61205e45886b08f0722bc358478191521ac21f8c81707e1019e3c180668ef71e0403347798ef6019a3b7c77900cd005e3b780168edb1db400b476b8ed6005a1a9c71f06a50d6e38f835a86ab1c7c1aa43598e3e0d62394c7190e511cbe38c872e8b1f1c742c7458b8e3a162a2c6c71d0b19164638e85908b9316cc2e4514d80a647f287ec05521f9446e02b911a8513089c144510380ae440a8a5c0f9017144662dd914c8bd701642f550f98d224462879c05522b943b639290f8a1bf089487650dd80864372869c22b21e5430602190dea14b05dc8694eb7813202e2102c0570409081e02b82068413015c104420d80ae083221dc059087510e602c8438886f016421b443d80b210f23adc7230eb5082e02b820a83cb01140f243778e4a0dda05ec04101790ff62df83fc827b010c09e4139808604e209bc043026d035e02980d681b7014c06d45fd8b7a17f2629c0432181054e02a815282ab01540aa415980aa05620abc05502ad036602980d881a7014c06940d580a6035205dc041017502fe02080be8277010c09d415180aa054209fc043027d17562dd85d48bb316ec2ec45fb8b7a17ea2fcc5bd0bf117de2de85f68beb16f42fa41e3808a078a0f5c04503d5079e02281e683d301140f4441b808e106a20cc0470831107e023841e883b011c20e4421808e10821b7c72506dd0dc6392837086e71c941b943758e4a0dd23b4c7192149175e2dd85d68bb716ec2ed473d8e421cf2259c0530965097602b914a84b3097412c8eb681471da400b40a181a60284051865497b3314c15682b317b1314e62982a71845483621d85bf07f21b32905c64f04a60944904c6cd0a0b14142838034a40f41842d79064a40b193c32680a9226d480e7f08ffd063a3dd2900d03d07ce405a8ffc67b0bc912ce07b84b323fb028c06a51fb80a6015c14e51f98cca076413251f788da132c25751f59e2209c47fa51f3a3de0f9c8f8cf9703363b128f7cf4f03323e828f6c4ff0a6947ae0bd8342a3d30084011818ea3cf2eec0e18a8a8e631c64398517f8b6a19fc38091e691af0f0446b48cba2fe232a8f3c1f70bc9235e34187fd8e32235a3bbc7770ff9479636c86610e571c6439551e39d5a3c928f0c7ef0fbb22943ee51df877225f28eec473212d3f9e0fb8fe6a3b709148c4472d8e321cb2850c2452141441627b858c91af1cac88288d69077229441d4ead8332069475647318e621ff28ecc8d5215a0fa28abc71922ae1caa8ebc2c905d947568c691d091070bb444188a50fdd)) (q (ReplayFast.packedGroup 6 0x224c4398a8f0b620acc385869ca86719d432e84d50d2d50c61208352a85f1b44562542d8bfe486aa15c3b9155d50a633a94278de21d02a12d41711bd508e16890b3061a05dc09c54218ba214d243ec87d113d4d9e9b388dca5a7196c969541f8c121724a0e87108b8f18242e3541d90fa22e2a0dd091224d50661c6872ea82f224c34c54158dfa2abaa09c6dd070e1caaa08d12f0e814b8639292e0a81f1b6c39450b5a16a354aa06c27703f1502e0aa9409823a046c3665407812e03cc05c5405905e1e62a01d3ef0edd500628993ff820604ba9fec63d0c9212929fdc4a3092a19529fcc2d704a20dd29fbc5e103f54fd63df81c6a7e7039c01c816502621e843c59173000e02c29f8c17304520d223eac5e103f610c441787d4a7df1e9c0a153ed807203ac3b7454f8bda153c21d53eb81ce00e402681030ef21e749f353e9834a02d29f3c1a502594f96082819902594f8e37585daa7c320bc3d847e78a260fb420342b78ef61f9c15b4c8f87760ecc1db8c8ea7af4f5c31053df81fa13b29eec49d09d94f6e07d84eaa7b3020c9ebc07f0b0d4c4603f9310a7ab050c00881f8a7a720243d253d188ce18829e7c17b06954f363d388b0a797020c03d84ea818b024406253c9823243f29e3c5290b1144ce32d9132a78b111c3be53c381060b029e0c65b277f1b741c9872aa77b086c01e804d02c245ca9ddc23725e114ae0b481030a7a051a28fc51f0a561b329dac15d020604b49da91c4a773047c04c836503294ede16a8348a76b1e7c3c953b38ba210729d8c11f0d994ebe081812ca75b073c0f34309846200bc87d83092757173c0f353a98a9e16129d3c22504094e962e88622a74704ac00580aea74315440aa539f8bda187a9cec5370b014e6e0898138a73304140cf812ca72f12d42ae8436a72b026405d53938b9a188a9c8c0a5031d4e3e3e487a2a71b0c740e481fca71702248e280b1271346b43c8538782564cc40a240c78112031a9c2c52902714e0e275938180f2161a9bfc109030e05143d587b6a6fb1734295841ca6f7025c07980d48e87424485e8742a6f31c7c352863b1006237c3a146a58d4a1ab49bbd12726eb428c1a9537381f602ea899d1330e514cbe23f932ea6e308bc0f2536f858e0cbc176536d82be4d5408487930f5605129b5c1c903be07f42e185dd0c3d45de0239176a387113c2d780ef238536d601d803f1b694da62e88420a6cf220438853658dea15b429f53638dda0afc29a53618c4a449a9afd0c311654d763c088b6a13b0b3484e51c1a382171a9adc6a906a54d660848142a6af05dc17f834ca6ab02448e25021889e11248104f2f807600fc01e8f2ea6a7113c73c535182ee0c4a9a7c08101060d2a9a6c6030ad234629a3c07b268d4d2e03d807906994d260b9834aa68f01e41a5510588aa44129a2c88111b94d0e1bd838f07222a529a0c28b01ea0ae299fc02d0171460e392824d0d22460c1ba533d85a24a461ba929106e14cee0bc813ea6731f94397533785b20dd299ac7e50e594cce2788518a6631e743d4532f8d121952996c099031d4cae04f818ea65303cc05f53278d06449a992c6e707460b4439e864306e94c8e3709321865e0b1c98fc12905dd4c7610e9172a6370f1c126914f0d7e0dda98cc6d10e594c5e36d922aa62b1e2c3d0531386fe0e545f7531180f20b02987c24d06ed4c361fc8508a61704a428d53098d063132918d2310e794c1e3788744a5570f1c9555305a4160dba981c32f058e0e3c97253018cce1cba97fc11902a54bf6353862f0b154bee19782c7064d4be637892d8a5ef1bb436652f580f204e2979c6890e1210d42fa52f188ce188a977c1d90dbe1722976c38711654bae3418746a5d31b6c39652af8dce1cf2956d2ad255e1cf2973c62b0e554b960ec82eca597199c9654c218cc219a461052e389e61632970c2d1241643b296fc7710e554b7619b8712a5b70d9436652d98e521f943a252d7a4160dd296ac6330b15064e0bf8192a5a71b4439452598dba4962968c66907420992967c17102a14b360fb8278a59719a45fe52c98e0207dc8bf918da31a0c92963c2d106e1443e342910ea58b094c1b952c38bfe17da960c8810e254afe3c088c8a57b1df43c952bb810601fc2c4457f89e215fa95cc6d124394ade88391fca56b0b341aa4c8b82ea055a1cfc39f19160e14666439f873e0e3463352b38fe21ac2958c4790b4d4abe31e864311894ab635986b90eb6192c1b752ab8d1e093446252a980fa106a953c2a707d14a96376830ea5470e6439752a180f213b294fc2d1061d4a761b08190a53701e42c4529986fa09041ab52978d22195294ac88110014a4e16886cca52309341e9528f8e4e1d9a8d1c4510446468c26d528da29223843a252838de24a0a945c8db0ee21ca2944c6610db21ca2943c25104a60afa942c09b017142562799094a5071b4493f52818cd20e5c395527f912e162c314862f223e1ca293dc6e11159425636d9095112e162c46d927aa4fb42442c5927b8c5e1d0293cc5ff084617d293bd1490b1949d62fa85fb0c7a1a2c937d11924de0812939c7e50e5549c60e781e2a4df072c2ea526d87e610da935d1ff11a5205e42b8816a4d31a1c382845908ce17d2933c8ad10d2162a932c6870e0a17f42fa822b0c45032e12780cb053d498e0a88562a4c3) (q (ReplayFast.packedGroup 6 0x39442d78e54a6a30d149a8834a9bd3087410b8de8aa0f00fc01e8df2aa0b11442268e66aa0753fc3bc550181ce03bc6be53a38f3a4e8aa7fc79d026153f60bb834aa9f714c4250841ea9f300ec01f8db2a9df53bc6ba81a51b6153be0d394eea9ef008403480baa93f0c04a4f54f584660d2aa79ce790b5e3a0aa78c09701ad53be0d48d64a9db0c4c1a254b788b252daa75cdbb0b5e36e2a74c17b08b21622a73c1991bb936966db853d1b495396a658e88a9c70204a7154cb8b7616f4a6554e381060d32a70c145237a15e2a6fc1130279532ea658b5f8c0a18245af549382e2524a3c3c787038d537619b8c5ea93f16ec2e0949ea9b716ec2de8b570c062d526a6cd4d1a9618246a94d4d8c0618146a654d9a17a1fa2a6bce391c6a122c6b854d5805202eaa69c15f0289534640f87ac9b8f01440268dc6a99f1aec36385bd0b7e158c25a84389d0f3a24743870d1c855336233861ea99716ec2de8b650c062d82a64c5bd0b820822a63c5bb0b7a1862a62c7530ec9530e1ac86390b2153060de94bf89764deaa5ec4f70b1952ee2dd85bf0a4a1072a5cc5bb0b7a490c8a9949ca96f16f42df8549087552d63ff8352a3ab1c041db917f03ee475247cc8f911fa0212a59ce870b5e39f2a58c49708ba106aa57c1b5032152560219494a707168c2d08463270552b60bb813ea9571174a54c0fb093213b2a53c8db0ffe0d52a4dc3b52935389671f83e71c4952966f685c51c694f7607d93dca94703ec27254a18f961dbaa4fc22f03cd527672183e71c51526e1dc8c8ca93308dc1a154958226026489b53498a524cea986c4730b1d45b62328da381fa13aa6d0c6750e8d287e22d916c8a3f013428f8eec8eff1dfc2bc455b8c7a190c14f451fa692013c77e93f11e1a014478a855b0be23c6c28f870d1e3126e617381371dd5147e0278efd1b42368c0288f150ab617cc28f94092741147e0288f15009e3bf42ad85f11e3617cc9a48a1f1b46368435c86e927e20c547868ef50e1a3c6428f852f1e2626e4775455b809e3bf40288f151b4636849868209005e074ca4a85590ab60552a4ac0511e2a013c77e930d041200bc9d08f192692287c37493f11e1a1c3478d845b0c3d4e860ba93a0a61b014478a808300fe4c3478c8551087600c40aa530d809e3bf41148f0d04564c32a49c111026d4d260288f150aba013c77e80511e2a524c0b981750ab63c349a48f18a927524c50f86ed009e3bf40288f151b463684a4c5493a926014478a845908aa020450f86ed0a6a13fc2818154a927020450f86ed00a23c546d18da10222524c78682f52929524e50f80511e2a116404180810dda524a8b6c22b22d93c461f9841c943f014478a855d143d28be40f885e943f013c77e80511e2a434c78d949b1e32287c04080830e1a0d2c7864a1fa9363c640288f15009e3bf48698f1b143e05540b98f10943f28bc01881111dd65274375841d1e26144c50f870d0b8a3c341818ef4a93b013c77e93f11e21526e0288f1502ea11642c249b985ce17144dc4a2f809e3bf40288f151b46368451781750aa21164a4cc155006250242f9843aa92f17cc1045493809e3bf40288f151b463684a498209005e074ca4ac55902a9524e78c804f1dfa014478a93498be24c363868f1a9e231c347864a2f809e3bf40288f151b4636847888559145e17cca04930d0d9915662ac85610d993c460278efd2926074c78893491e193c461f383dd1e0e44047885493844e08a4a48cf0707ce3c32a47c7bd0f3a04aa517cf19009e3bf40288f15220a3c4c86790d31dea176478d85c5143e15a4517455b810201fc2ad548d84520822a45c11102e20552a44c1cb03c54d9627b9364a4eb1afc35c85d307e649d2a43c2d704a20dba930c5fd24c217d2a42c5db0462174a61ac4d509a230d2a41c1792181171e36985c6a90313dc2c852c18772222419b92c111b951fe37e9126a23b447445b4ac5958a2b0aa3ec1b50b5551ee2de870925ed51e62508534a8ef1e543dc52af87464aba97bc4ff25ed51d645b8712a8e749cc3a0547183b24acaa37c4f7242151b62b683dd0e2549fe27b86fb24fd231e2da88c6a4231ca4883919a848f091c908546ba50244c489d54698dea15b4892c729158f492c3874ac5957a51a455c8ac5158e15b45478a710b462ad426891250b6151a65628ac728cf16845385465805e0812892c65f09a219dc43c88932249494e33b85b50c0a494aa31c17302ad214642888c8a8ab23444498696958b2b1455e54158c121c3a562d4150cea1d0446d877125a62b1446e888111be224c39f942f0eca51541d18a8f155a0acc32f833b0d3616bc38954558cea432455f860928a9518604c8372a1c716f4871545fa31e238c89350a78dd2429aa2ec6010ce644eaa2dc701066e4902a2cc89d28af4244a145455a2762a3aa29d1270c620d4aa28c7ed110222b4177850f0e25513e388944d91022282a25c2b304c9475e19d91d6a893048428454478e1217d289dc65f22750d4631a83511155511638685168f0718ec3c15443a68a449a959d36f058e4acaa20c2c70f0150bea178abca86b0ed41209376a85f50d4a17543fa33650f68a488d30e5d50ee883858ca8730cdc1d891d3238f471c1f454358daa2adc2c98ab3157650d4561543785660fa2a1ac4d50cba1a848e5886b22c6) (ReplayFast.packedGroup 6 0xc4a108ffd04363efc1119015254a4ecc80682151fc217c480783ed0bba14048478f7500ca01840808537085e20bc3d88144a54b50849d582d525494eae0178f3728423ff4111901504363efc10a8fe1041e079c9d5820928423ff410d8fbf044640542e8900d0b86008c00d802f00520afc28582151fc2019470a8e190be217bc80786cd07da047c2058f9510121e949f25421a842405410e8fbf005e083c0f1820f005e508480a82171fc2082410e8fbf0046006c014948f057e142c03280610202385470c82dd05aa04cc181947b1e6e17cc097900f0f361e8440f9585202605ec2c3807d08be118c806901107da101c242953b2b4956163d3908f1eea01840809548a843008c00d802f0052523c15f820f0062385470c95c31e6e5614807845b292e3f841088fbf2b8a1bb418185ed0a9e508430f55c5a3d6079c9d59420ab8704cc92f5585ab0a561e16e8344ab0b0494a47850b211e3dd4030820f020204bc3cd87a72b0a40349db954920254ede23080311c3205ecad9937d23d64edc189947b0ba2187aac2c10100c2523c285812f0f42207c8478f7500ca083c70c83ed2b76102c80985c302f656cc23391eb0c3e4edca3d548fa11e3dd41078031291e403c1a282dd05aa561cac28f372b860c4c9d9900d2b8a56ee1f6806500c256eca0085130b861e8440f840aab87561479b9587068a0b74a47900f211e3dd410780310dd656dc80695bb2b895616ac3834505aa083c0178e151c32045c18295850d9a3f84adec5ef041156ee29e806500c25004289879b0f421e94412881f10c656ec2bc5587805e523cade820f202a085c7f082090e120d14847821d1f7e0c0479b900f1eea561c80695c32b8b4f3c80955c38a7a144c3088d14ab0f083c1a5802f291e083c80a82171fc208242ee8345211e08747df83011e6e0b748078f7500ca018402e81010062020403c817b0832404c242853d2b7e3af40d2812b0f361e84412878b2b0e10baadfc029017128be5178578aa9f10bcaa7840aab7b083c80a82171fc2082488185f4ab6b128475e54978be20822a47c06100ba083c080802f0062385470c95bd202656fca4b8f37068a0d2c16e82d506260204ada9015042e3f8410485f30d9a141c09095c11f2a0664a4781c6ab6b423c7ba8061020200c49d9900d28021e6c8d987a729a601740188e151c3214dcada84370bda129caa086cd1dfe04849aa8f94a92f083c0178e151c3205dc87d83492b0a525c7f055c18b5e404422b84b5086d56fe1a286b70d66385470c83030dd63efc108821d1fc2287c80a55bd841e4f3aaddc065041e0fb4215842f080e1774265861f08ca4042adcc19f2b3156de230841cab6b116c21d55b382f656c62338586ab5f128405d55ad82f656ae2338584a11f56ac10782151fc2086c7df832d0222046c84755ab9ffa56a60b9820f06955646ac88efeab4f121424595a581763af2ad1c2091fc15686285851308324032acfc3f308aa1062acec49909c9566e22f8580ab33022c0585597888610aa42ac15f10aa0512acac237010954ee2458525201954160ae953b2a09564e04480df2389564614a900aa983039c0708ebd29823bfaac7c459086d5636a038efeab1708c486b497582224e824b9c97512e60212ac4c4630b0d561e00780b0ab0b08541088ffd06023efaac1c11327094f1602893c485b7006c0118084839f073c16d558180320084042557fa1f604e2181c30305e61b32abec1af27914e8e8d693a2aaf701e403e858709fe1622abcd40921f955de23184b50a9210daabac4a12ae7149420c557180a20fb492b556f88ca13b209dc13b05ea0c14366556d8d1217da9f2c16527c955ae17f90dc813b026c04e8654aad3118cab3c1752acb15342c055638ba2106a9d9c4612765558613b80c2aabf0894a44555d89524712aadc07b010602ec0168418aa2b00eca8a5559807605a42279514aaaf0fb42f0842ca49b06c4926555581fa0b0aaa9c46309d9554622083ed0856101caa7c81b104d22ce1bd83b3116555361e582048e870ed41208742851f1bf41dc832f10da449a141c283051e1952aa5c43f00fa20643f3848501754bfe0d792feaa9314f40a25547820a0b9c095554584b602ca8ccc07923314e9623093a4a35f071c8d785788b9f173c18a5543807a058c026845326394e160bc9384aa83130c21b553f842207240ef553d89864882a9dd331025954e64149173000a10aa87fc1c721fe04b2a9bc455098649b2863c0fd218d54d614382070056035aa99c03f089645caa98c45d092e54be29884189d23024406148b5916a3a440ce8e989d9f54bc1f183dd1d9d54be76383d91d91543ea8781a9033a35a2a96ce3307ba391a6e6c53d1b9954ae1ef83d91c294fa607393e89c670f8c1ec8e32aa53027c89b552781c24db2a92cde30b5e3782a91cb9507622e3a5c3c3b507722e1aa90c5af1c7936a66d48ded1c620ba46d6551f81c2366aa8ec5291b61546e1728167025554660ae95058206050a643c46327bd32162dd85bd190a181464351cdaa0a39ac2248e789bd337a48e68dfcaa2f05b40b28dbaaa2b45cca89c7a102595446079809701a5543e6ec819b1ae954369e6876eaa17039ca84c08b015d4f1e0bc93c6a36f46dc20d4db182e2044409c4da9aa1236c41718da8aa130b941738df09cab)))) (q (q (ReplayFast.packedGroup 6 0x156425384b71eea3bfc04493b48a2b3cdc2958fbf024e3af404782e1090a431408080612a2a10fc096879b0f4e00c480985152ae6403228ac43f020200c470a8e190882403c2a794091eea5614a6985372b65100e242843f0b86100c20d900c85c3431408080612a2a10fc09687a10f8e1e2c011801b0062385470c80b1001a022c0448f951dfe0464090811f1eea1b3417090130a9e403c221901101ee02140bd8ffd05ce077c2e1862285c304040309515087e04b4018955929a2404480784b70bda10e2047d0c5024e14ac7df8f370076018408080311c2e384c70a8e190a1642c480981690a261454287900d08c2107420c85cd090a125c80880eb089e45cc3bc877d21d21e848d6884104c2095c09580b105c2022c0478f950242047c36686ef0b5e1e0c26f867709b142c628581270a563efc79b84672162559c7ba50b182ba00ec08080e7216204ac16e82e71ffa57160bd9498a16301342338061020200c43cd87a10f4e45cc8589591201e1104221900d2022508624b8418a16357142c241279e6e5084093850b007601840808029006206640d28f951d7a0464ae18f75009a42c4ab290132aea4034ae59011089245cc3d695cfa9a6573629b8500ab9703ec05c55658a265684250900ca84314ac7df8f3700525084ab18f75033206947ca8ebd0242047cab290132b86572c227844b202240349b9c49726e5572e0ae804d0076018408091730f4204bc16e82e72b930d147fe55c381ba03bc9ca849d202155960ae804d007601840808029006255d48069565201e1104ae180bb00f203748b987ad2b8f161cae2c53729a5570e2208485093a55c4addc0ef2021559670a8e1902ba0404018854f0d9a149c2c4959102f61ea47fe879d05ce04baab1c1192a7706647ca542180fa10fc22d846508ce11848079011202640340b490b12a763dd2858c467202605a422d900f087e0404a1090b0aa7700ec030802902323e540cf8ebd280e02ec77f848501ca55c29f9c4670b114e7e2a995b2a18b00bcadd452ba73e14ac7ba81191f2a047479b8061005e00c40cc953b201a11849d985d12ac6431428581e7090a0b7437693f328f23af2a9dcf370a563dd408c8f95033205949cf80610202008c00d802f2a7655948088465010a05d480985132b76545407380e12b7b563475e55bb80a2013c80794971fc155962958f7502323e5479b80ef2b4a404c0ba84672ac95696077819902ca0404ad2553b9e6e14ac7ba81191f2a06640b2939f020201f403c80dd2a764044ab290132b4b144c2d790feaacb3cdc2958f7502323e540cc8165273e018408095650a1654542c380510aa2403aab2c52b2aca3dd2a9dc0dd00f201f408c8f9503320594030810101ee3bfc02595150a164ede289858920254e7e2958f751c2a386421f93b7201e4e7c806844b202643be0ba90eb8aa2161a295c0311c2a3864295900f273e4034875844b0892404cabb9010a1d714ac807845b1e6e00bc01890eb0a9e54ec03c95a503c6079416a90eeab4b00a4011801b005e385470c95b30a0a0c0c1a4553b82ba013401d80610036435cac887ad2a7645caac8c17b2b0b04040a094d3028614dc8699202aa77116c07780e120223bfc25b84eaa1d700bc80981e321d6170c79b8e191c2a14ac807939f201a144c0ae804d0076018401482dd28021e8440f9173081a037424280bb01ce3af2875ce191c2a14ac807939f201a116c79b815d009a050401d8061020200bc0f382dd05aa50043cd87a10f4e45cca9d90eb0be2480c0a1553b805e079c22d80311c2a386430f80ef01c217b48088eff060612dc2838436a6c700a4011801b005e4d8a9cfc45b0052008c00d802f00624ecc2e882bf03ce0b54376939f0d9914ae79b815d009a00ec03081010052008c00d802f00624edc29590132a76403423093b30ba2558c28582bf03ce0b74376812f28f21e8424b8ebd22e6552e0759010aa770574080802f07da144ca68940105ba079c2e1840b28422062a68c1010f3650863d395488a574edc2958f3708ce4314806948f2842188aa47c1410046006c01780dd010a05ec7fe9203063608140709590a843170c1f6815d009a050401d8061005e1dbc03388251012102420584850a165084a47820929470d2c901548f88ce17749ce842ea843119c0a0807902f63ff4901831b0412081480585dd052a10b477f84a70952139c80853b7888a110480990c5201914ae79b815d009a00ec030852b2026119c862900d07da4edca478067101250842e1840b0a161402a47c0e701de038475e90111dfe12ec9ed53b787da119c0268061020214dc0a393b70f521eb42ee881b105245cc21584a70c3e039c07785c31d7a404420484852945508679b852b25e2404a9dbc147254b4f8421750c588ce00bc01893b30ba2079c16a93b7218914ae0ae8101005e00c429587a90f3a4a9480693b30ba2142c0f393ab85ba04ba952c52b0f521e740ae833d2802170c16e81e6a16305740268061005211942309011201a4fb4aa58ebc80c350847fe8223202a086c7df82151fc2083c0178e151c320184ade830880c350847fe82151fc2083c01780610411423e8588142867b144c1f6852b29a2102a030c03128423ff410d8fbf0446405495293b3201a3cdc10a8fe1211e3dd42f8900f00c2404c19e95ba80c3) (ReplayFast.packedGroup 6 0x114c170803b00c20404018814b1d7a022c86c845d029a1de4a8a91ad0a5656820a6c023003600c4028804b201e3bfc25b80f7086e053404250d9a97e11a40479015024e404c22982e11e6e01840808031201a144ca8a8051201e115c9cb414b9e6e11a408c8f95033252fc0479015024e404c22982e100c204040148023003603ec86c900d0a265454028804b201e3bfc22b84b7010a052c06a50d981f64362a68c0ef01c2039c8088eff291e3af2a5fd5bb08d2039c75e948f01c23bfaa47c1b9297d4fbe2858513201a1154acf9565092e552c75e53cd88ae12dc21b539f8aba1732234c08f202a049c809845305c23cdc030810100623dd40268469273e40342899515279a14dc29e900f0b9b173422b95baa73f11a47ba808f202a049c809845305c23cdc080939f27de4f3609693cd0f354fbe22994d1273e0134a4793eea9a34e7c026803b00c2040422e901101de1dbc8b987a70f42051c095832f05ba538c7fe548f88a600ec03080312b42559424284971d7a404407385af27da4f144128789108202c426f800f0c0a10ba9f7c453009a00ec03081010062403c22a95651d7a039c38691731ffa1e849dad58702554e7e026803b00c2040401885370a7a403c22a84370b9a129c25a877d2a2a404442085672b42121426c539388624dae4178066a1b300a485850c58bba1784ad1452b890a02c2234cf75009a023c093901305c23cdc295900f0a7a11a2858c4990175287ead78ebc88d3405480984530052069428a8a1f1d7a11a403e95ae8a573dd4014852b00fa115c22a9011201a569c70b812720263cdc289804d011e405422982e10076018401791730ef21e8440d9401081a0b742e185c503ce3efa70bc0eb01ca56f2295cf75009a023c80a81272026114c1708f370a5614dc50fc03b00c200a40188199034a14547ca8ebd2022570cab285af0efd205e3868ffc8a573dd42958031009a023c80a81272026114c1708f37007601843d691730b9b10dc25a95412022039477f452b806210ec21b84a71eea01340479015024e404c22982e11e6e00ec0308101005e050c25a954120223bfc072876f23664d540648f9504d208147f083212016436480b412785c2023c80a8f3700760184080802f0062049c80784590a56404407784510b9a558c0d28f751d7a01343b791b30f4e05140a18537086e129c40b820504d20324ac64817a48e480a2e6c08f202a14ac808845101de049c80784590aca0b8479b803b00c200c42a48437094e17347ba81191f2a130c3c1ceff00964af49aa45cd81de00ec03081011c2e384c026876f22e654543d387a102561b840a2814309e21c0c29f82c7102d15668b987c1038d14ae093900f07e300c4abb412785c2023c80a8f3700c204040148051088e049c80884630a2a0fc47ba817505b60374a8a850b2ad10fc60148f37024e404428a846305c20404011801b005e0fc406e948f010a050c0bd87a91ffa1e7429543f1824e40440148f370a2a023c80a844700a20b8401d806102021dbc3d383f08a2b0694ae58ebc87e3050c0288061011e405422382e11e6e00ec8b987a1020204ac16e832f23d63ff2093c05100c2023c80a844705c23cdc01d80ef22e61e8401883f1010201e40bd8ffd024e40342ac81a50a2915661708f37020200bc295c12b05ba0b9c0f18fbe8a2b55d475e41279e6e00ec028808f202a111c03082e101de1de440d8029024d0fc679b803b00a2023c80a844700c20b840778779103600a41f882db08be4034093c3ed2b4e10240479015005e049a1f8c07d00a201840479015088e0b8479b80ef02020fc47ba956309f254521f8cf3705c2023c80a844701de014401d80610ede1e9c1f88141084600bc1a5920322060824a23858687e304040a142e182ca3cda093c5c30b8a07947df408f9e6e059404790c5024e14ac7df8f3700760184080802300360b84809846707e202142c380dd01e603ec29b8eff202214544588f75023215447ca900f0122110c95e955c8a2b1ea43ce812d09f3142c2c443f188ce431401d8061020200bc0ba817b1eea3ff4173812b0f361e848d987a70f961f1cac283dd201e402c1f884f9291e08148b98269052a3bfc0648425116113e6080846f82564fbc3cd43f19fc2480c9b542e1811e43140938f3700c204040188261025a1e6c3d087cb103e0b841f884850942403422595330fce1034203900f0b86005422d8a1f0c3e3f842ee81fb04d203840778eff202212dca7843f19e6e049c862808f00620984a6a82e180c2040406e80fb2ab24042130c50b0a26403423084a10831023e79b8127218a3af4047826105c2404c0b4846f020204b43d0806101ce0fc2237c061020210fc232954b2a290fc6a99939320190b86080803108ce4df480682e11eea0574096879b0f4e571c0ae80612b22403c22093ea85c3119c86280610202008c00d8175010a03740b29515088243ac80742619e6e385470c826102ba05a40b38f7520263ff49cf940884c33af40738ebd011e049c0808f37025a1e843c5879b0f4e43142958fbf007601840148023003600bc0188e131c2a3864a8a843f05c2121428a955908961114808900d201e106415f855928121b347ba811f1f2a525c0458fe1015e0724130801708de123441983f109f205122acce151c321afc2f6843b0872)) (q (ReplayFast.packedGroup 6 0xa4047807b0296034c13480d5094e018411782371f7e40540e487d48297045c0dc8f74802b045c7ba81111e6e04647ca8015094e066408b8f7502323e5402885cd02223cdc01d808f00c203843be87890f26052a00ac1171eea01442e681111e6e00ec03094a3002a10ac41280e10edd528e02885cd022e3dd40888f37007604647ca808f00f6018401494c1086210ac2f083ed202a403411882371f7e3ff4a5191730f42551c05c819f1d79528e047807b0052039406f94a2a983045c7ba81191f2a024402885cd02223cdc01d808f00f601840808029104e20943b5876f07da039406f900d294740448588ebc8b9b045c7ba81111e6e023c03f808302d2404c2a68586822f023c03f8083022e14dc2e681632841173608b808f010614dc03f85cd2843161c80953b1886e55b421d536d82424ec22e6c1170a6e023c04180310a7a403c21b84c1087650847ca811f02261734114822f046e17dc35994eca40702249b645cd9ffa045c29e900f0062023c0418537086e12d4808844f00c201342e694211f2a044c79b803b22e61eb40a081010286480c115870d2029508608b853d201e00c404780830a6e10dc25a9011089e550477f84a70b9a01340a0806102024d543c987ab0efa050c01e8fbf045e089490153b78c32429e33790a6a72f023c04180310a26568424b900ca6db037c05847af8cde175228ac3ed2b2d049ea038ebc822f0134030803102be045c7ca8121023e044c79b803b024e404407782e12a19049e08b8f9502263cdc0af810100521454a6987a90f3a04b428587af024e40323d7c50b011e01fc04193b687e311348b94127811e020c0189420822f0404a6987af0fa60fc477f81172022049c25d808f00f6018401480d704d2530480583dd1ffa08a41178fe11f7e0c84862c1c903f1049e08b9011009a057c08094d30f5a0fc477f87a90f3a023c0308127201a00fc8b98441201e12dc9e54127811e020c01884972a62106479b850b27c9045e026815f0202534c3d681170f5246b4047808300c200c407788550b5e404c2e8900d2aea149475e81270831174601f844922e5045e047807b00c200a4018819903363cdc75e8115022e56bc05d900d093a00fc80880ef0ba10fc608094d30f5a057c026808f00f60184014803101c20fc40cc819b1e6e3af408a81172b5e02ec806849d007e40442e8c2e122e50fc6070936d094e0404a6987ad0f2a1ea48d6815f009a023c03d808300c200c442a814b201e10dc2a490130b5e54cc808900d092e13920a5c09100f6020c86c901109ca1214058849d1d79023e03081010062023c0888f75009a057c2e89011218a3bfc07094a30296404c9cb80fb1d7a00e41f8900f29aa534c3d69173088254c480654d582f21e1a1f8c5d12022052c1f890128f0f14dc2c3414ba946431477f80e10ba2404404781111eea057c0898f95009a018408080310f0e403ca98900d007e112ca99876f0f5a46cc0a554bf894e10da3c3d0c51dfe038404781111eea057c0268061020255243d695330f0e4032a51d0c51dfe03842e89011011e04447ba815f009a0184080845708c611748079013201a5524a9987aca18b174480880f7218a3af49fac49d2651431604785d120224e5c8098787201a04447ba815f02263e540268061020200c4073819b218a071ca9987ad028a552429b95c1201d4e5e011801b02f2118c04250c58f0e403401f808f02223dd40af804d00c21efc3e0877d2a6610fc809817905b51e1e2e89011011e00c4a9845d1811e04447ba81131f2a045c08a8061020200a401882e10a563af43c3803f201a174407995ae8ba31e1c00285d1202a00c40478115022e0b8407781131f2a00bc77f9397201e43642548793102a431421653978f0e00fc806808f00621154a978787007e40340808061011e044c7ca81111eea00c408a811705c214acada47878062023c08a811705c203bc0888f7502be044c7ca804d00c20404017876f23661e9c0a181450a6e1e1c80793971dfe4d5474884a704d210dc102808129454ece22c8084a72f0404030808f02263e540888f750062045408b82e10a563af407995be8f0f023c0888f750202057c0898f950f4e050c8d988250ba240540308031022a045c170852b1d7a03bc011801b005e5524862901302f2436477f80f3010a117c80683ed085a129c9bd81bd20160c6c3c350d9812255722e8c031011e045408b82e101de04447ba815f009a018408085d10ede1e9c86c8145201e14dcaa4901302f256c22e8c08f005e00c401f803d201a3efc9d985d10266079a86cc45b0202018404781131f2a04447ba8031022a045c170852b1d7a03bc0af8023005e46cc3d38143028a14dca4b84372406129c87a935501e63bfa170c43f08a2110c80a82e1201d14ae0cd808b007203bc0af804d0ede1de43d387b3235a050c0a28187030a542c05884f708d3474c40391ca85c3385470c8449089e4034809937d0a9e1b320a5d355028a129c29b8436824f1214acc408fa97e11a408c8f95011e4054093901305c23cdc0a590110a565694806478786963ff2295c5af02323e540cc810121fe16bc08c8f95033200ec030852b08aa403c9e293f48a5716bc08c8f95033200c4ad09565090a3af4045814d8f0e02c20a5cf3708d204647ca8199297e023c80a81272026) (q (ReplayFast.packedGroup 6 0x1da4a18d1f928271f7c46a5273a4e6449a976d41323164bb21c1c2c9070650c2a9cc3330dee1c42997c5bd265d4b5e39292d6a60b1c94982522f8dd248ba945c65b251528be2258a2ea1ff059487f5523888255c209dc177027554160289538a5831bc49604b87970e548a9a6c56d2699470e0b691c2a4171c94905520d80b24832884c6fd22114fae1bd95048f1b196c3c647838cb61e0a3a1c37d0e8521560848854867b111419e411d8de20472295c1090a554b3e0af93ea8c6f044496743518c6e0d429e8c23727a14f5e23393d68d4b18b4352519789e6465aaacc2cd2ab1552e343954aa8ff19d4a3f52bf82ce4afaaa3c1672a8d436607290d8aa8b03a4aa2555d81ca5572aabc44d2aad55260b19548aa6b03d4a9a552d865a54b29f3c16527cd4e2e06f938a8fcf11143f3540182c650029fbc21727ed4ea623393a8a4831bcc92054c181f253029b1c13326c54e9611893a4a92f08aca4b556588be55d22e3c6590b8d54f60d9953caa17066ca8548c78cfa231a2a7c4670a9d031e06f80c6a59708b40f24c218cb64b2a45dc65b18411be637c88ba916305744584285844e0a12ab1c23310fd2ac65628ab08a3f012c28f4f1188aa3c42a78c0f329e152ee22f94baa4db115493645eb88aa17aa86fc04521bd517e34880d1054544261df945f2211556612083bf06a5552e3829260aa830dec1569504a5174a2ca3f500f85aa403aa98cd1d0cbe301aa97c3370e21475e36b91d6aa0b0ecc8e388b2a9db42f41a954d582fe163aa68c6290b1d18ae312862b26ed1d2611987488bf31a2c2fc54c1845a0b0aa5fc22d03c51ebe45587f506490c160bb813f060a55fa20ec4190f5e1072a51c0fb017d50e637485d8a843115c25a843c8bf71c242fd53ef810601f416153b1842e17149d7c1c903b94e9e07b84bb244306cc910539f8d22131a9b4c46126d14e5e1199311069505be0b7877ca70300fc40e877d0012101a9bec0f91d6d4afe1738130a52703ec24e9394a4a7121427250eba4ca1862863c235218d029605380a50ca942c624b8efea11f029c241500f85a600d27dfc2350c453bfe292959e9c33027405d4e178a92169a70ac1cb274d344e1f99530975312ec5d3c0f709c928be5178406943f1c9494948178d1e0f2c3ad47d586fa50e2050c28301ea02823e3c46d09191e36159928122621a6a3c1c2ad0d31178e92c82c7257d173622b84388ac34d54084908e854301f49c042998542192c14c44038cf209f2170cb9104c3168c659423991b61ffc95a414f8b7e16ec20e414b8a7a4172093c6ff0ad2494a08ec6d128e5046e0ec8fbe822f10a430185e281ab040ca82408f82ba4eba030c13928f604da00ac08f010601fc00a85372842005429b85cd022e3dd40888f37007604647ca808f01060184018811b01aa4e5cad0856720221214ab28ebd01d656e43c4878d0efa210c02884d9297e403a08dc445024e403a06ac5cd022e3dd40888f3700c2040406a900f00a2046ca6895148237045c7ba81112ac63cda06ac0150a6e173408b8f7502223cdc01d81191f2a023c0418061006210dc25380d50f0600c40478083002a14dcaa040d58062045c9cf8f74802b173408b8f7502223cdc01d808f00c204040188015201e049c08d9015045608c411b8fe11f7e3ff402782e701aa04bc11c87a081ab023c08d901504563f840278015201e035480981270b9a045c7ba81111e6e00ec08c8f950106018401893ef04c256843bc8ebd090a46b4adc411b811e052c809811d023640340a7814b2026005480781270b9a045c7ba81111e6e00ec08c8f95011e020c03080311f7e0b849f795a1090a128475e95b90f121e7c3be9547009e3ff41148fe085c3046c806814f0296404c00a900f024e173408b8f7502223cdc01d808f00c20404018812d0f421c347fe82291fc2013c11cd39f22e5053e08b8f7502223cdc08c8f95011e01ec014819f143d046e08d814b2026023c08ec22f102d046e0a59013011e0b842ff808f04723efc2e28015201e045c7ba811d0ac2386408d8e15029e052c80981111e6e144c1ff840325ee0d12201c5ff174e175c31e85f7175618145d4411d8296404c08b8f7502223cdc28983ff0bfe0054807811d011e020c018840327621acc29a870d1ffa08bc7df85d90b8a344a201c14b2026023c170c229102d052e00a80d5201d049e08b8f75011e01fc0418127202a114c8759012824f00c408b8f75023a046c170901100be17340888f3702323e54047807b020200a41158231046e3f847df8ffd05ce03548099397025e1e843c587c72a7e100cadc844b1d7a42c480640d5822e3dd4047807f010643aa00ac1171eea023c03f80830062385470c8015088a11042239013201a40549be85870aa6502200ac1171eea044479b81191f2a066408b8f7502223cdc2e6808f002a3f841128fbf04523ff408c8f952a8e045c7ba81111e6e00ec03080510b9a1e84a689172802b173408b8f7502223cdc047807b00c2040401480151dfe052c06a80d3094e09a43ea8ffd024e385c7df8231202a17842188827105a1e743e9812b066607fa70bc0151dfe01440a58127011e01ec01480d5097640443ea8ffd094e173408b8f7502223cdc030810105ce04ac3d08e172a71049e08b8f7502223cdc08c8f95033e049a3eac0151dfe) (ReplayFast.packedGroup 6 0x3042123c4d1048e4772441c33b110546a630491a8ac774fcc233963aad43510445b569f878e48caa20c6f7288146a632c969886b715c427986d507620b3419b969d234e18d4319880110d20d6c4548181030646a2b4ec71f059a1bdc9ae92dcad371a1c2fa5699855a42a2b4bc717117e22e444991410d325a56314858a910b1b5430486592d2a1c5c196830d110a0c3ab4ac8bf11721e3c42385c90a3207540928312a0bf1cdc82f51a989e61b541d882cd0dee4b7445c88b7108e57943f9851b0a3216dc2dc8325064e013c3b5815d2351578633986050de65782b49c66d0bb55a365c4962716f15906156968c880b15c436a96410c1210143c786a7117e1c3ab48c33b2a815a3e87b8500a3ff15c436a86f7066e1c4c8ff88c0ad1b19e434d568b808e01142ed4885824a075428c88850b91220e1c78882ad130f1cae15575871e55d290fcbe9071e317a202c6d5080a487cb2054dd867653728d3c6d51092220438b87130bfe1a9c8d385d2a5bb1bdc96e5245a9c64912b16c4f12c5959deb3b8516a13b0e041d8909cad0f1fc446a52a7876e4a9ab42c3e71f315a0e11e82a72c355a0604e80bcac3b58741ac46ad8c6a1ab41a9567f86ee0dcc16883acacfb19bc252567b8b8a1022b3cc4510ef959de2ff83ff0ba559d612683c506e559ce16895da84ff013c025827ea317462c940567188da18eab37c6850c7559b6197931eacc719ccb3145c78e1e14342e3566b84820acc94c9669833657a2b33d0bd22c613ccb32c17f06ad598e302965507b61a62b30c05700b217f23e8c1f90fa21eb2b08c6732c210d061a0814ca13b1bdc84e565f8f5259763da818496f72dec1538b80acb730541538c48acb31bdc16394508dd71bac50f54a182fa08ec1bb54378ce6181437985e4a81f4a048b094368653196ca0742cf864e0ca4167804f294207ea8dad1b5038d053604580e703360532b2bc1050255146e01d803f0a35595630286f30e21175e33785d6aca7458c9715437872e50dab19c5b52c65594687d813cac9f13343e350c38e3e0b348e98703218559360928518a88b51142e956438676590ab25c3b12569592600b87acac8f00cc20895dca1e31b5487855e1abc244eab22c61b027d0d5e2c8863906ad57d636a95f4a987530c3f4564385924c7ab20c4050b8d221e3048886a987458c85e94c2ac7f00a409c50f18dea43c2354c6a905dd51161ff9444ac7b4db40ca563b80fe188a443c65f0b92221c41187df1142099431886989107197c0ec8609283e17243548882ac7319643048696ac574ad4b1588010b2218cc45656378c3653d25d9c17f176555de1bd9576a5871a1c382889b8cf21f8c449889b258644eab1ac6730c0a579ab19c6ff115909e63f1889304f21a64961c1ed258558c691394d2a38f091415691c706a558be34387050bed58b62b48518ac571c7c434886f115a463c31a835aa8a31b54a28562989e6584ab13c2b30fa9589640683e8ac4707b42fb4487890e1a6ab10c8812a5d587e1bf837d155117562ff85d4ac3b1ab431d561b815a19ac133561981f202eab0bc66b0c750fd61fa8482ac2b05dc9cd51d58c0a4752b09c4730b21442e33b910aa4a307dc92856118c0a1a62630c33718c1583e1e3960d849a0dca937d26f0bed582e37585d4a61f0e3c19d8ffc9f3f0f1c9874ecb9f3e066c765560985b204f41a28f44a83f1964a0f5607834e06a4750560588e21642b01cf452072144c81a5601a0660f947ff55ff86ea06d41b755fd81f202fa854c6790d31175633785d32152175289fc02d227d57ee1e295c2abf33af40cd8f94abef019c42184d887e717542ec845507e619bc20c55f58dea15a43894c558bfe07542ea4c258fd620325edcc5517b63092af9c7370759575602c84330069046e1c7811aa8bb020c2c251fba62245e289ec65f047a1814aea487d8cb21804a2e887d25dd315615982a718a9318e1ee8c62a00b4db40c74c6387be401230bc33b066e318a101d2610c920ff2066c5bb0d1619548fd8617058601c403480cd054657cc101913c8c2f185c11685d4a3f716ec345865523f60a6caaf95f30406176c366804707f52f6e1568bdaabe7557c2f785d4abe30b5cab68376abdf015c8ce55eda90a18842e95119a232081aaf5c3d92025494637986730c0a17949288710abd3197c13355e7a2765134a9755e58e3a13cc4554c6186763182af1c605289d5786a26870eabbf0d2c18841278daa049a854c1e1215157762ed948503c5576e12683c506ed576689a84f724b6236aaebc0990179575689d95d3912a2272053c0a7031d1fe619282790fc61fe2ae8c1ed04f1571e2ff8698ab87093487655c1855a50920a9c11102a556f63048782ab771bf484890bd224e18c48c455b18c1254baad3c665054e066c13347838cf21e0aa97c6f72a5d56960228075008601cc1a5830aab474d4418643f980660fe4aa555a1a84a1bc41f09590a7f355b49fc55918c1253669b38da0a84b19d432c8da10c1250928ebc37b03b20e0ca6c91d6ab1b19d41c782b3051d561e1c782a7047a47e2ac2c391071e2a6aabbc32f076240caabac32f076e40caab9c3810e56232485e83b50dfa46243189272a9db232431894ecaae3116c21b556d805600bc0c754618d5e1642a27d44f0d31026e05e809b28c1559e1ce823d0552))))) (q (q (q (ReplayFast.packedGroup 6 0x2d343438ad511062d2c2dd891b123a1c8cb138b03078e093432a9195150203347cf435b969e2a7caf08b4d0e0a1a1c1ad8aba84ff15c43b386d50e3a13cc13f8add154e0e3c56e833b068a2bd4b5087371c5d09fe3b3867108fa247c13f8247067613cc38e85710daa0d14547934315c60e9471796a0951f0cec2b88737049a0f1c3478671090a1c8c285969f06e61b2416c80a5031e4fec2d081b31d9e14049c58f0a923f0cec279871d0ae21d9c36a82bb154a550454782b3123d2a96279871d0ae21b5455882ad123f0cec1a28e110e6e5a847fe838f152511f612384f30ae21c8c36a8acf15220accaf08adb21c611f41268acb0faa2b2223eca912bc22b6c2de847c90272a042d08b3a88fb1c8c5648acf155a0cdc92883b725ba1a3423c82ad0cf25a5c56d88bf0caa17fc38285f70fc608ecae840c5802a1d9c28580c5169231e4b56833b02520e4465e8aa51a76142c3b38c7906762d24094839118220acc15d847c818b00543b3850b018a31fc5ac833b02520e444098cc5123e2a961e3824d0e6e58241b7491f98362d6463f83910ece313415d82a708fb1cdc23e40c589e6005436a80c52d4a0c7c0bf8813130e317a409c37f02fe13cc36a82c92986590a062c015018a5a9a23ecffd295a47ec79b40c58a161b543b3871d09e603142b4847d0aca19c43918fe1123e0aec30d868f027e1cdca6e83451c62204cb01824d0926195248fcfe11c75204ea6e834509e61c7463296a9072238ba23ecb05167a1c1c56b833b1246247c3388723068a2bbc37b82c715420acc1c7888316aa16ec37188130d1e0f1c12685a10caa57c423e481395422af415d92a71c22204a23ec47d232a4822062c0c50ece19c47c087370d1e53741a28fe109e61c74391850b154a40e47178e310c365aa42c4969f049a01bc03b91649fc30e541c88bde9f031d9c15d96291c771cdc552d4dd068a13cc38e8e2f1ffa0accb3640c589e61c7436a850b15420accaf08b5715ae0cec1a296ab1c763844934861b0b110056b538015018a2a940e18b4e954b031455281c315da589c54f4c638ea606fa552c0c50ae21b540e1876716060e8c168969f158a2a7caf08b4d0d0e1c141adcaed25ba0edc44d88be818b031455281c30ece1b9c3388af509e615c436a835b2d3a16cc5b04aa5818a070c2b887670daa142c58583a305a25a7c5588aa705762bd415383b725ba22e48a091dd164e2a241e4901b0b3a1402062caa5018911be081815d08dd2a960e1827f848e09fc443c4f30ae21b5496e969d11722216319925a818b070c1238767018a100c57e85a314ed100e1d19688818b091c27985710ece1b9c39186d50a162ac415d80c5065a0cdc5718ae715260e8c94f868d2bc2049457985190b7a1c14425957f113605e463140c59562091c3388885018a09fe57385a314e9031611e8679055a091c27985710daa0edc96e95e7117e22e430786110fc64504423827f0806146c07081c50ede03149714885956219e4156824709e615c437386d5152a2a4c54c83a305a2494434688852d2e2a9455185ff0e0a49ba00ac015110e3dd6b518d3a910f1b54279888716b20dfc0bf89871949221e4438f7502fe0dfc19b87670dce2fa412087371f020b141ac880522924b8a7c0c2410cbe0dfc196830d03aa512c3eb83dd2ccd3dd619b8aee910f13cc3b386d5063e0dfc0bf8737130e2fa47ba8569110d3dd6159837f0a165a342d08501207258dc80949878e3e1bdc1d882cd2c55221e64c85a12d191f7e94a964a8fb70294b1e431f95de0b86b138aa0802b1d9c37396a70ce21b5428582e1169234ec65e83a305a25a7c3ef8c4718220aec156865f072a08f400a942303aa221c1328d370fb6261c8d342e18ece1b9c1708cc507460b44b4f8c1b05760c7c4e6c33719490c7e28582d12d3e31341538b59072a0054a1184f30e3a1b5462682a71ffa08bc7098ca51c2a0d2c37b92a71fc205cc4078f75063e22b2170c7672d4e19c490582e1066e32343efc32d0ece1cdc37382d12d3e4a7c18682bb03aa0cdc5f48c2b0cbe0acc1ca823d0cf20054a2593850fbe404c453870d22750b86b5387670ce2482c39b82e12d5e1d9c39b86e705a25a7c15d898785a215a428595a5130e0acc1ca8ffd002a508c1808f370a260694ada900c930f261c6068b790e0e0f2498245d5814a4012170c6e70ce20b8427982d12b4a5a7c44296291f0227346158b89194219e41e491a721da0dc44508be904a606242ea913a9f030b44279871d0daa1bdc96e88b92282211c28c812503320c4c94f8591045e38541a5863302f605cc4558fef063e3e02b14c4f30daa069c0ce8519108a21348b188c12c524b7464a85a317112f5e15982ad17ad5abe2b48cb90b422e42170d6af10d2477417056af8daa22048d387170c123302905c6e70e461b5448f8923160a0e8c168969f157a5abc2b48b3d0e0e4c1496b920b0ea20f24ab68aef066e49445ab85bd21aa0fec32a56af85a25a7c55e8aef0daa0cdc96e83b724a222fc5ab86870e0a226c55046a98d521c4ab56c6d5169231e41bf833b2c861fc446195f51a4a16845d7566d8daa2fa4b368bdead572bbcb508ad6ad531b546328c8d160a59b6a2082c707221fa4b365295a52a4b72b51d6a319395a9e2858594ad4b0dfc1be8aa0ad435a8496e56a3ac4e) (ReplayFast.packedGroup 6 0x55640bf8c16a5870b341df92c2ac533d4c0ce81a91e564e547514ec79d8e066c7cc54478e121a2c2fb44118a0a11ec2088034a66b0e6c11e82a92c3549ce31592728c4f13cc313520b8d16511a5d7c17f175d189e99a86270c5a482c39456238d0e1c14b11561d8fda0bb2b0bc6d52c594cae0d9932aac13196c3945603846643d2a11c2d10626044ca1155f58cea1a0468355f180aa014c0df55e78b12158a2e3c5c71b4157861209108abab181437b888d110250dc18c8710a4f311b434b927909554b5646788c9115a458c96a55d182e60552adac46509c94a2e33a928aab43091444a5573874643b432192aeaa8311b4b0b515f8daa457a99ac719115622b446d88cf266954d634188af915e13a489a52e18dce0e8c97054c38cea44d2a29c0a503290d4638e874111ba0d4446d54518712090432f961ca88b16f430c8e889ec306647b0537787821a0c1229376a84b197c32e8bfa8b8f18242d986f10e361b5446f88dd0f1e22042e388aca837194c14f48958d0a11b444a53c388e659ba9b0c75b0d1a169a99ad3610e511046aea841107f94c8684890bd28a51be630186f891af0e2c120866911ad15a62b488689a9718246a550f18ece464a2b4c6f50ad213c442988810a7e49e4878531787164c5a985c6590c754c161139534a52b4a5463752cda0ca419c386903ca52b31fc2668c70a4c31c1c366521f8e861f5a7f7c6811fdd47ee19d86f12411458617b86cca14708f415392cc951f0acc5474421a2c210821c1d0bd0705425e922903c82a705c40a94f0b886a1c24344926098cb0eec9934885910a3192767c80f254d31f638492d698cb30741cc8aa098bf034414c4c27a292425a00ac0152d4d2a965eb8c1b151f0a9c626434187320dfc66340159e160d0400a86d5151e0de4552921f0772309c1c8876521922d64ad08b54984f00541a08f0b151e2a9490f83b906f21b543b28c7f2192568463e4aa599060e445ae4a8f9e160d04a6e8345151e2a9438d86f118be0ee46328c271d9e3904b2c88dd11113b3e00a8764984f2e1461383c51919317e55286f1151e0d04a6e8345002a142c62f8aef17d204a44668c2b171209341e287651e9e04f4a6f811506ed323639b904498cb0d04a6e8345002a3b3a552c0151a7e13cc38e801519520d046418f0b29ba0d1436a8aa516ba4c843f494410e6e3902552c01519520d0464194dd068a1b5471794410fd24c845ae4a8f9e160d04a6e86d5154a1bc464683b918ca1a9465e84f3151e3312767c765207931966328c79059a13cc71d4c8d8682317c3528c8c910b0e5c1ca8b5a86830054785867106821d9495746a9a146592a1a0caa50d521b9c338801506820de43b2873c86a322144564341868232f42798aa5191a0ee435486e70ce233141a88bec86832a9435483411d9d38ee38d91fa8d531b543548c8d198e2c141cc92948d531bc43548c9d212a329a354c6f10daa4c1427986a91c754c1616683b5169234f41bf92c38c5655ca94ac72d119242442c18cc4954b00546648ca916ba2a9469f449389e2124a552c37f0daa13cc55246a98daa1aa2249c4930d5b1c7c3ff86aca4df4a34457525b8cea196c939520ba83623227f0c3990e59309e56b8bdf184e3f844665209871e2332547c6f10ce21b546d0959129b2237466085ff10921b8c2e983ff26162c121a8c2b30cea1b546d0942511be23744718cc111262124856913b07d217fca2243418de20ed43528da111be236c47187dd22821ffc856834118f213cc56b8a8f2cc90d063ff9141002a1d9433884850daa1b9c39e8379241213cc1ab817f06a22a8415995e906820fa2904cb492cd63042352c3b50de21c6c19d82c906f61a94a2891a79002469a8fdc6a50d6222b48c791a791ba514a352c6350d4945964038590a13b0e544664c31877630c2823c6750239247e48f8c81071e3072806c68307760e6499a9126a00b419482d85131ea53fbe334839724e53e0622f8588969b0ecc62849878e461a3c8b34493917257d223ec6e30bb509fe03e93c2802b005423e898704fe2d3438e84f31e1619c41a294dd1c825aa424982bb17ae4022249ce430e46142c347914f078e093435986bf06ee1954b4794df092641447a78513208d3c2e2858596969b09fc00a850b18f22d2419d812918220acc1a28f4f2c8a402213fc0151a7633142798c1b16b231fc094833b0a1609fc2b48d2d0e0e453c62682bb054e4024a568f42930f11f400a834f151e0d14a6e83a5207911f65a680150daa142c4c38f0b0b2e19c495786e7191a1cf419b837917da2e447c08c3108fa0edc92888112586330a7c0c68f07961b543ad91930e0e330c65c85692bc13c2e6ab8cc50ce24aba4c3cecf002a1b5478584f3063e05fc1bf898717d2197cb2987d7113a22dc971886f231e59ac1d796632326328a71dcb5b1c76329a785d6a31d9f1b5469d8ca516b213cc71dc17f06fe261a5a6c50b0e4e165a556d451119d2a3e1bd8a8e954b05fc4c34a8f86fe2b5a48fc39907262b5a427c3670ca91ab635688aa8d5313cc84e447d98624a9c6464421872e4a9a1adc4790949033622e8420818b492c96e4015ad4e005406281c3019909fe36a833b02520e4428c884f109a1fc446086a8819b15c43b386710daa09fc56a8b4f153e220c5a586e306b62bb45a78a9f2bc2)) (q (ReplayFast.packedGroup 6 0x16f42dd861ea6eb0ed43fec7fd2e161a8c9ba570ba24e1a7c3fe547f877e51fab84c65b0e555c1e1c5866904822014469817f0e561a8c1ac535ba2922384437918f076a4d6aab8c5fd0bee0fdcab8570585ae09441bb45e78cfa179a99bc13d29be4cdab81c3c90ec95c063339258adff1d94b7ec73d0dca1652a76c09900694a36946858ea4e709041be83528c571abc35386a107020ed4315927329da1caab7dc6e7008a010c18855df8dce01d4022804300e6577a182c6e7061a0c1418946eda1be17f437685f696df0acc5b756f989aa1974b2043f38e0a1a1cb3683f30bed5bde29f916f085a0c5c9f08142822f19f408b56f5a26258e2b79c6af0b19457637a915c8ccb16cc33255a18e3e56829c3c6f3270d470633091c12511472619b91c8ade340942e28fc4addf182433c82a9226549062ff84232cd91be646888cf111e220437c831924815bb633a86f111a2233c46488931102424434c871107b636827f7c3b91fdd5bae65b96e98006325ab73c0f101d6099a9b3c60926cd49f68b1927cadb74774274c4e92db51996332910e971b0ee45c656e5877229d2b71c3c314e94d163789429268a38eab70c3b911114bae1dd92eaa667159c999535b8e8e1d14318935aa78709149e1528b87724a2ab6fc567205d5b7633092108843108494046ed88b608c431146e78dce1bb42cb54378a9a1402892c6f30cb6181489248518cb650dc42887288ad315a48ee4c138772304ab6dc6810e814d9e3789367285130fe33b8679187d5b66581824915d95b5e22c843aadab0ab424956d3a62a023aacac4a91f15330e232959496132c2466156d188e25762b67c33b0dae1c42b66c2b30925232e268865b0b62232c39456cb88e61a04aec56c9858e1b8445556c78ee21cbab62c52527f95b0e2c784e911112c260e18b08ad83131c06885a8a7ab1eac3e793d4ad7f022406156bd809e45ca9b7d02f1e86144c8124c558dae1fb4440936f18aa4422b5dc3df20895ae60cc8f4ead6f1cdc7e64e41868a5adcb5c8e41002957961c794709c8356ec45c82c7066e1bdc36a8b532bca1d9472056b995c25ade0e18014ad6b02f4aeb825306e95ace0148079026d5ac600b87b9030958763b4839d03b258744675297849a4a5ab57c4f723355ab60bf930cad5721e42d856a983aa17fc89056a5ad4a070c0018d592c4e307a8dcd1b92a155a960018b6b2c4e2aaa193c37f064d17e693685f8ad47040ca8a569b8bfe4422973c38125cd462e8c591d2ad2f11c431d568d8ada4b72b44d1212abe17dab41c6d125ba22e4973c7ff0ee24b9c8c454458b765112b3dc3952d0559de226967aac8f19bcb23561f8702587aae0c3bb2b811bae2dd86eaa5df199497745e38dba178a27ac60309ea4902a0ec6650c064bbca0e9240ace30594a8a566f88c61392b36c7052d3551760bd945d06910fce70a83f283a307441065667834a4e2ab32d1411151150e028804d0a854e1e9c39288acc719b4b4556598c1258e23bbc77706a5594e03c84e4a2bf180c8af941d22e94e1e3019386a53701f494d56498cb251363048e3b289a58e633b84d10d2d4e1e9259174a6bb19b437185710daa212444090b8a2170ffc2ff9222a17359dc8ba4c3d8b664d7471d498b82064e1a3efc24506a5124e32e910a8493124c00a87df0491221e33b84d12c711f7e1bf837d153d124e4438014864f0df45554249910e0b3437b83b1066e56ec45b87f3064e22e43ff85710daa124c3ef835302be070c124937e89271b5424944f5a83a30f2001d0b911ba220400195bb0029000e46d87ff23a613d48a083bf00061a844c59643038630424c5ca9b0b26262c54b400391b61ffc8e984f511ba220400183bf0e7e1d9486496492c86070c7ba5649954656c455356458eca432260bc37b05d913d660b838109e9305e46d87ff23a6587c60b8aa8ac870dfc4795631802a347aaddc6d50ae24b72aacc6ab239554e635091caa22b134488a54e189a21a6aa0ac4d50cba1a6a0fac1f52c914ad60b194e08657013c026832aa44f199cb3851098dae54e271dc6d32829343e44091a699ab134426a8cd498d713546354c3d8da6198c2e44c13866e41120eec1c903b9302e2b685b0980b114c3be400380060d3c1d44a3b866e0c9a463c653053913d637b86d12585000e1df80030d4228ec46384f50b26070c5538a971b42236c8a0898ba3962a7a463ca3b06f20efc60d8f75154236840bf86a88a73181446344f594760de41df84f518122a6c6d088db0ffe14e495a48f382fe4ad229cc17f1809043616e83a480070de437b83bf059a38ec8d388810fee4ddc27a8a3b066e56ec96e952f064e0c944058453042e0134086853902c60fa40768003038605144799226800715e43bf88610006262c3e9965503f507763e987c903f649040ee4a3b86f215ceaac918f11c642e227ac6d506f20efc37b82cd187a0cdcadd8e3b234e202c45b84f509e613c43fb83e925ba54bc1938325042603b42b985ff1476589cb2a8c0b25e6304a51dc04d02be28ecb184c3d8daa0de41df86f7059a0cdcadd8e3b26ee469c45b84f309e21fdca9783250bfe07b461e8c1517aa302cb2a9447182530f619b83bf059a1bdc8d387f7064a07b49bb96270482442433d86811a1e33f4a238c3cac5b15c400a562b869e0e9260bc3bf256a) (q (ReplayFast.packedGroup 6 0x12a473a5137921a000c482498b82ba262a73ec15d2d451e5e3e9879682df11140b74e6d9d125cf473e4e6b808e1b1c36485bb0b7a01648828f11240a14c42ae81229cd31b648e04e678b7616fc04c84a1255256ba0d8c055023206c272fc7370b31392e0898531029e020409c4e35a71202ba70ec6bb0d8e381602a80590ac537ce0bc958881b716ec2de86191cda39aca6580db0ecd37762dd85bd1a9936ce08891369b2b58fc05c4d798a5252b206dc0db1b6636546bc97651be637726cac1a91b2937ce0ce8d959b2a392a3c3c463278d1b06029976e857330340568ce084bb58b42bc41b18b8216fc02094ec82cf089c143825c824b1274a51410d84be2a4206dc0db1c6a16f42e083dd07ce397c70e82851c0a5d9c0b340db8d8246b406d81b11c3a0ae40768787024a3adc09281b11c3a0f9472583df1cbe0d8407682b902ca1b046bc8df3021a4e8a6cac7371cd91f36253842a8f0f03ec07b8d791b2a37cc04480ae8573049406d81a5252635e2145c28b249906c6bac80da824b377408286c10f3a539c0b293b481b7049401d86c70d9217042df948d1c0a013c3c382b91c3a084c0b283df1cbe490c13482711b2a014c06d81b1008203cc04b80352eda034a0d8c0db291a381415c8e1d0426013c3e6803b1af237cc8dc40db85723874a468e050076013c36087870426059473383df1cbe490c1388d9500a609a4a83879d0b8216fc0d8924d013e036c03e807100f203cc01a84a71af204048e193e709f239a2921ce672a0e1f343be8793056e0f946f98e6d1c9635e4a038d951d2237741b0923b8e6e0ea26f9c5bb0b82096c9b88df285730ae46ca95631af20224360948d1c0a1e1c02787cd1cce46b401d81652e7606946f9920304221df43df87931ccb471426581c69b8b0414bb942b9a91a38143c38e650f9a05946f9821101ea08cc15c934104d2397c91d832129f23712732c2332ebd1f3621f92428d8352343d4803b1c0a013c3e68dc502ba4af4b9887790d821e1e0778e668d831f346e281030d821ea423184571cca39a2360c7cd1b8a1ea408186bb0d921b042de86b50f0e39a4a67920d1ccb552473247878f9a37143d4817b0f0e22c2b98cdc50b7a16fc21f92432e6239ac2238e6508765d1629b88b0a48716ec2de97448f9b1f34a7c8e1c8f9b03b470282131c0a013c01d85bb0b7a05943bc843f0f9a490c735575b80f60d2aba2d243239930b61dc8c2caa0f16ec2de86950c3239aaa7cc17329e94af610b94c71cd5454e02782170ef1059e0b5977502ce454c10a973b2477013c6f99507039248ea0b3d15302ce085402785bb0b820c7418c8dc51cbe18dc0db81ad1b2a3774965816b2e8a3a44a8392bca2a708542dd85bd087e53e46e2831d22a653e46e2806300be10fc73591cd088e03f473284eb094e12dc6ca80c927aa1e4aba2c0e101ce36546bc81b70516025c06e80d282cf5cec19b8166a9f316ec2de843f0f9a454c73547cd887e5d7422397451cc9059e6d9816729f208540f6804f1be6072417381f90f9a1f2c3e1975b2eea531c3b7860b1cd55dd60768e1d01c2039c6ca8d792297025c8a5577382ca04aaa96c215063a07e2614c3b9185138ce71f8dfd05c639626c7c0e101da363a718ce332a5a38c2babc5bd0b82089c104519daeae015c322864f078a4674babc6c92ead5cceb998bbcaee35bec4df576f808617042df809f022600d25d9cbb315195db60db8122aed716f42e0822b04115da62dd85c10d6a4b2c186576784d20aeabb2d49500d23adabb1caf92d4a2c3abb0ce0b1ce14d4e9a9845308a239da9a9d3531d0552c62dd85bf2961382e73c85e11c155d7e2e085bb03c95d7622684531cd15d6e6f9953f1c0952362de85c129195d5ebab95daaeb308ccaaa54ad85fe52b26ffce891cda17146ff57578312062c89b5755ab0202e2ba9c1a50336369ab98c2372e615d4611a970aae9f37dc6b5848b1be55d368d693e89ca316ec2de82372e9935d66ba8e4b09163942ba6c4610c3d5d2e1158206ae9301d403882b8ae8f0ffc29a57458b7a16fc2a8843aa3b347648f2574385ce37eaba0cdff1c860b9c6df573f8ce651aab9ec6951c515cee2dd85c1259546e66bc8ddd01ce05948dc573980164f9aa94c1192a515cde94d973588c613aab99c1c315195cc6232970aae5f0054690509388c6424ab96c6d120191f663ec87e0ae570eb41b85729873a0e8447c5727854e0acc4d354758de21b54b16927d28e95c96b168712a50713dc94157238cce1b443029455243944963689124ae43164c2c456ed8d02509aa0bc06b00de161a1f0c6870e0a59821eac6d10cb619d437896ed07c20f541eb944e87c35bb4368865b0cea1bc46d094d911be0f84a0b56ed8cb61b44b76872eab170114ac5571f872e457e33483bb26724c9a379c6f322bd5a1e5078a0d00694c7e36e931f2d0e3f82914d22923895c7639b8766a767098c057511387ca0f7c82c4891863a07f23fdc05927651dd634282cd07621c0c0fb85e7111622443ff87750ff6476c8899110ae37458c43d47af858e1b8419787ae8ffb1a0c3fe57198746570ab8bc17d115d5c5633483a10e555c4e27b9612a34f1fb48d35711854a0a622f3c6ff0bcd49ee279927aa61716cc985570f8766407a3bbc65f0eee512ab86c8c90e5d1cc63988358ae17) (ReplayFast.packedGroup 6 0x1e74417853b083e106c285807d01523704a928131272a35f2098ce71034a4f9c96781310026372416e842f27e25d8229dc0db29621b042d78e7102da011c35d86c7090a12846be81a5240a02c4901800b001e366c9f380532a5206cc2b385630f9a169a26fc0050b5e07a406d94b126a61b040a9816d065a16ec2df94eb0a6253ec0bb841f257e239c6be848509bb1de48d688e8800b07a406d94b126a61b040a981b102da0cb42dd85bf000a121420f841b0a1614c404084df09ba239c3be877f0f7e14dc29d8d651b4a4bfcba981c68a77054c0b6850b065a239c3bf80811b8214dc29d94cb034a35ec29e92ff1acd14ee6b497532995137606d94b126a607a436085bf0b760014242841f0a1614c426f8cf1083601f40a981b102da0cb4322864d1cce4ca405d84c7010e137401d8dc10efa377c6c487932ab913760b685bb1b6e369c6c284a921b21e4c3cc885d0efa210c2bc803d1412137429d870b283d33c60a9816d01b652c40548db900761dfa26fc0db296237349949500800b036ca58809701b652c49a981e903621b04002815302da0cb46788d7111ce35bc3bc8067235a210c47484df1b6e377c298961489bf52c46d5853102ee053c95f939b00fa020c26f86950586374a6d5c4a71b72369c26f84a90d2a36146d580f5244135be0a9816d065a239c03388431add35c606d94b10b7616fca7d84a11b7236dc25493291b0933c606d94b126a607a40d886c1000a054c0b685bb0b7e00ec3bc8067235a1e744218a411ade128420f850b0efe02a426f860519e135be06d94b11afa35ec26f84a90d2a358c6b780f504660b0a520c1e901b60694058800b27ce04ac28582dd29c6053a002c15302da0cb406d94b1008e16ec2df80050a16053c20f806f01021284a8088e70ef2019c8d6884309b239c46be88e9257e37840d280b1240600046cd853d2a523722474c19b2b31239e01d803d007237dc6b24153a91a381a002c16d01b652c402385bb11d235c405484d91082210c3cf88e7000a054c2988db700764f940338ddf0096371ca948d9682a716ec2de934d1a35001640a93c5000a10b43018a40815314dc0b680db2962011c326864f0b7616fc73880510a7a37240b992ff1bc237046dc94fb1b66054c0544dc183324e8a6b8c0db2962025e06e8dcd2a02025cad748e982da15e442c882511d203bc0768dcd1ce2388421881671c1523a62bc885f234a541473846c181b652c42dd85bd0b7e17ac22a91051e22129c20d85370a1614c424284a111d2540436048e981b616ec2df8455083612847888531296216bca7593711af91b060b68579234a218c6be8db9007206944908066836305b406d94b10b7616f42df8e7929e603bc0d885eb08aa441478884a7083614dc2858485234906c606d94b11cf203bca79816d26a639d402881b11b0200e43608558836339d402880db296239e407794f302da4d4c2dd85bf29f612846de841f0076142c0d841e981b652c49a985bb0b7e4aa447481e91ae23a0c73c8d8129e603bca7d84a11b7a107c20d803b0a16115473a805103631dfc3bc8cf30f3a06c49f28de49ae3036c47481e9255252c49a985bb0b7e37b428585311c4a38f471c8d711b5a16bc07784a10076106c22a8e3700a21dfc3bc853d0f3a37049f281b11ba9389606d94b11bda14c473188e903d24aa49a98e4b01b614c428594b10e1a39dc0778e24a7470414a8a4e6380761c346dd4e4b81b623a40f4804b0e1a35fc8e18d9c9c4b036c3bc879d0e1a36ec6bf93e51cce378a6f6c0db11d207a42dd85bf083e12846bf870d1ae123a62dd85c1041e23a4111821d03ca37b2474c20f0b7a170471f82150412383a0f4c0e700724aa406d94b126a616f42e081e91c7e1b04474850b0a6236f41ee8e250676398c09882850f425af470748e981b6053c03e808305863892360c0db034a066c6de8e4b1bc907a606d86c103d206940cd8dad1c9637520f4c1e929b51b0607380392552036c2dd85bf11d21c346dd8531029e107c7888081090a39cc9cd93c51bc61e240cd86c0a57f36e49cd8de091d30694a6541e9a552036ca5893530b7616f4a7988e929d64e8c71e822303d239cc8828f110aba142c9678dca83d3088c0d280e70072036c2dd85c100a24f143bc87890f3a4ed42858131257e0b740f48dfaa76b00e43bc879d0b7617042df814f083e020c24280b1001604ac0f29742a747036ca5894f30b5e1c3471c537181b616ec2de91051e22157428592cf1b9148160d280db2962039c05585bd2a4a481473885eb098639aa902c105011600e42dd85bf00a24f14a8a87890a16481405848e981ce00e495480db296216ec2df8531029e107c7888081090a4e6ca92808b033602c43c488e9278a39cc2d78e7091d323a411195208d8302c4901808b1b3a1b046f14df79ad6527c6b848e98446087471c949f1bed054e29b853d1b9206e40a948e7809216ec47486030c0e239c03348e9809216ec2de8a5511d218340334db380aa36ca8d2c44f09b246942bc534180da5c2a95ec0ed01ce35ba703c051009e381a954c16d02d638f28dad1b51d213736077951e99e73a0c6e68e7499e316ec2de8cf30c1233c2644caeb00062c02642c5bd190a180c3048c88a49b042495a5243876a2c22902c485083d470e2509328a38308dc87a51b99cf2)))) (q (q (ReplayFast.packedGroup 6 0x9242d1894a865313448444169905e05a419489eb0492274a194c82f02d20054417816900ea01dc3d188cf0652248431185c30fe9248641781690f46233c194807300ee16242b887f50c12010477180451fb6010c7af807300ea1d9c1a58737209e569483182e704be25ea3d1c16911021e8c304928f0feb1fd412488e793d21c2c4f747f5939e1c2c4eb47a38daa45d48ae86f703bb27242d0894a82d305a41e5895682d3278413489c700e6010c020804500ea1bdc19b82cd07620d2c7648fc91e8e3e6c4738a2507025a0c36892e702d2462c3fa88b927320c943d1821103b9239e03a80770e16288c50e86230c12410a417c82d078e0934473872712424a3c41749218ece4c6a473c82d078e093447383732e3a4c6a473c24d105a0f1c417874b11ce24ec0e19630905f1a3c039807100ea01dc8c990cd105e0a8a473c68f00e2007403a80770e160b0c311829f053654f42fa820890bb1b44a34484393ae0ccc4de482f80364caa416ca2713b61efc72047d193b6289c12489f28f9b022406f8e352d7d1efe4ed95df2d4a0b444f9479985ce1c42385c6e32cc51b0602b80530ca6192415145cd87da019ca91882f0a164e74215453b83120b64aed452f81ca1742290d33b0dce55fa26fc5210a5e1b32230c015166110562ff92f31611070624e859882cf144c06a405f80be037400280e701c210540e095011ac611840b38d811ada14ec6bd83ed0bc2137c6b393a71ad204242e6842f27c2534a2e6c53b1af614f46bf84bb2e6916fe95288b089bf0704073841501c2358c0b38d6d2a0211846c0853b1af61784002973b1ad617142dd85bd03722efa0e0c4150382452c6e641c181c24fd40e0841508c2558c2df8d9c838303849fa84df1b2e001420a84611b3e17042dd92cb1b16171402080dd0b7a118c0e08d872eae36342f08a550e92364418e8caa8383118c0e0800501c24fd426f8d9707da10542308d9f0b8216ec9658d8b0b8a010406e805502ea1d240428d91044e36342f081fd1042494cb3b41fd839201743e987c903fa0ccca9f41c1800a03849fa84df1b2e0fb420a84611b3e17042dd92cb1b161714020805f01ba129c0e080550b9a118cab481750a16021420582271032363441295568b9b1054ab180e127ea367420a84610b7f367c3868d908383129c0708d97000a10542308d9f0b8a1aec36385bb1b0e16fc2318d9d0ac614f469481c1167d16fe0708d87000a10542308d9f0b8a16ec2de85bf1b3a533c29e8d330bc25d5c6c645bf81c2361c00285c5082a017406e85bb0b7a5d5c6c695570bc220b452a87d30e924e346c844df896a137a29dc4b709bf16f42df85cc88c31194ba8445587da10aa20fc7d10285105607680ef1b1e4af49fa8e208153083c110821d01510a2e8d6879d2e7202c20d8c0e727ca4c544744153820643fa0a7c44322e5036e2239172800b036ca5d80db000a1184ba880db000a39440a780db296216ec2df800508c2106c25095012b6e121429891b70bfe191432785bd02a639dc6dd8d7f1c7a3834711803b034a087c027828b0362110c73985eb220a130c2cf8d9d053a39ac0c8827115890a2e5aa8e6916b5054e06d800508c216ec2df841b094256dc29891b70d921ad40a994ef2e1608c418883ac83d335f40d28db882a7036ca5880050bfe16ec0a98e6916aa07a414541538b7e16ec06d800508c246dca588b5b02a60a2e2d78e2083d3036ca5885bb0b7e0014230841b0942540424295b70b7a24a45aa89250b5e38e46be821f036211142b58e71167e17ac2cf8a8482a7036ca5885bb0b7e0014230841b0942540424291b72b6e16f449e893916b616bc71c8d7d043e06c4222856b1ce22d142f5859f1515053ebb58004815316ec2e081e51bd50016002820f03d216ec2e081e5015104c607a828a815352346f4409783362152002c1e901b652c49a985bb0b7e001473b80970a6253ec0bb8d7f2736378c2958db11b95025e00280a91ce607a40a980db296239dc0778e8326a616ec2df95171b7600ec9e287790f121e7404b850b083e12142508a411afd025e0028dbb2a2e07a4054815301b652c473b80ef26a637046f180971cce35fa04bc00501b652c4a8b8dbb1cee03bc054803b1d0639cc9e287bf012e06940e340a9812e036ca5880051cee03bc0f4832d26a616ec2de85bf0bd6115478884a7083614c424284a12a2e36ec26c8d7f11ce069442089210ef9025e00280db29624d4c2dd85bd012e35fc05491051e22157428585311b964b3ca7540a983d20cb404b88e7000a35fc06d94b11cee03bc9a981531ce602a424281b1029e04c46f1852b11d2372c3c4877d1b62545a0d8c0db2962142c298951729d61de40d291ad0162002ca8a413181b652c49a98005012e35fc0f4832d11ce054c73980a9090a52cc73b80ef0b7617040408083082a4e6ca8b94eb0ef206948d6879d016202d4005812b03ca0b746fd825f2be63952054c0db296239dc07785bb0b7e107c20d850b0a620204a8b94eb0ef2019c0d292cf1b8246b441795151b965494005801325fe02c429b84cb2b2d025e06d94b1000a39dc07781e926a616ec2df94fb0942545ca75841f0836142c03e845502a637049ca9524800b036ca588097000a16bc0f480db29624d4c3608153036205b42dd85bf09be00ec3bc8067235a) (q (ReplayFast.packedGroup 6 0x10c02384710d02451caec8a4d124228aa02dc4710f32198c2d9801f0e3609a401b83ef10861efc2b2856d0aea15dc49d868109965bb446f88db106a20ec31d9141216e1f1c25584af011a472c2c7819b01ce10040288e9109fa1e4c3c8876d0efa46b411f805a9277010c0238a111406248637291ec8f7f210c00f87990f7e2834476d09f21565bb2421c3ef003e1e6436986f100e6010c023807711da210c1d787451276237c46e88db078a1e3c3f688812282472c27789530bfe180c49085350b0e4bcc4b349218dca253c98189d6908723b41f787990da6007c3788043008e248449d894b0bfe255c4ad870f0e22159449e85350dce1b94421493d803e13fc49e495b803e1bc43cc873f00e6010c0238077117e22dc3c7927d25de13bc4a785350b0e167c5c34957a3fa48fc8ae494b927623b400f879907de1b4c3788957239649f48a488b711c245f44ad946d1295255e00f86f10f3213bc27b894b12ae257c8be895a92bf237c46e878f1102254a4add243003d255e3cc801f0c06490a49dc8ed003e1e641f786f10e8a237c46e88db0f1e22048a087ff239647f427786af12a617fc301894b1275254e3698043008e4bbc38785650a6a253e37386e51379252e00f92f3127b278c00189c8927749cc5844921803e1bc449d89210e8924ee126801f08e21e6436986f10086011c46e88db110245048e5858f09de05f41bb86b905a214d42b287d10e25248600f83b903862402476c01f0f321efc4c648cb800625f23dfc6630cea18243df43ef803e1e6436986f10b8601d403b9147242e44ac896917d141a188c1f746a78d4e22623ccc01f0f32290c3858a4d14961b4449089848f33007c3cc81690e7e01c4022804700ee232c38586e90bb61d7432b84ed11da27f44c089fb0da224869408911a8ae2322476c71b0082011402388ed1222299433a84d51dc23f6483b8e7b0d2e122412b95d292231bc402180470da24ae446788c91102458c387915d0aca14d427784ff239628a2476c991131a4ae433a84d528a9232e3cc8169003e27e452b86750cba1efe26a94590d2d1e660b4801f0e7e01c4022804700ee17fca1c89f91486295c27684d5139e01cc03a876506960cdc826448387720cdc1f44169803e1cfc2c987610b2601148538073008e01d40b4848314b2275c1a591c88907007c0b48045214e120c3cc8045214e0ba23ccc6d1003e1bc43cc866125b245141dc89c48f33007c50591450cb6295a241c5ff008a429c1749283090628b452b92f30c0a294a241c5ff0c12180c1f7ca3125e642d2174ca3d0c1228e20b4c04500ea01dc853862300863d8c0208ee70b26007c0b48a6514ae1b443308729147a24cc464819f2e3505a62c9816900863d8c0208ee7034a24ea0b4c3d5003f05a400f82e913fe23b42c98045214e296c369807500ee188c5348a6b0f7e010c022875d1ec63f74b0488cf11021e6446542e982d2007c534807500ee120c38586230f7e0ba41f743498676513a174c2dd00e6010c022807513b60d241998fcb1e9a414c174873720750fbe0b4801f07dd23b60b4801f11d9120e2418169003e29a453586d10f7e48744678881119623b637b89da919726fc3738043008e1c3c3888565065a14d43659770890705a400f8a6914d61b443df921d119e220424147bf80e601c4022804700ea01dc2ff860928722972241c169003e44244ed43ef8f7e26fa085c2c70666587200fc01f0b46045a00fc01f12961b4446584ff008a0fbc5038a03140a48644fa90a702150fbe00f894b0da2232c27f8045090628ac51b83ef2432429c4fb4483803e252c24188cb09de011c3688045021650e42ed85ff0cae1ca490896f51479232e241801f129601cc021804700ee14d42b285870b42254c4af86d1119625aa367c3a92b49120e00f894b0d9e1ba424185a102160fbe5158a37140e290c27b96dc8217120c2d0810b141628b42b688cb14ad042e38c85b32512233c46488531102458c4768a03140a15b437a84f722ba4d9445485410e2622b4305860307de057c08596f691db4a2446888930cc2596449e8a3c8907254c4af89650cc24a2446888932cb225aa00fc70b003e256c51b8a0514721684514856d0dea592451e401f803e045e4af81c311d9007e372870b0d1e1c8c03980430036006400f804700ee16841e58587086e14d42c984ef0d961af43638483102e1cdc39a9265246619540ca823b022e253c48889df130605fc1c48920929f1c74239919b0cee21ac8b1930b10e6290c5168cd51815045e00d8019003a007c52596871462295c52f856d022d252e00f807712de293450885a1086e28d42b686f5147e5abc434885311024d942148a632cda275c2ff83370e2924f6a378a30927313dca1f49179272280cb568916927313dcb57858d02fe2442490c0430082478a417c65b0e5d1f4619b833b135d05a641781690fa11e8e74c819b1e4907760b58f4a82d320bc0b4801b003206520b4c82f00e6007c03b816903ba162450c89570b420f2c50b91930b4615b4510843b127228020eec01500e6007c03b85890f46077429b8437124209244e2893d13a21c1440b894a927b15c449c49218ae224844e049398852420a490c07300ea24820eec1dd13c616844a741dd849207723d1c57100e601d43d189c112430d2c19b90508f47) (ReplayFast.packedGroup 6 0x1a6c34b85ff0e1612b46cc8423112a59b413582071df11c2e266865d0036007403a826d04e222541028e088d4b194c25242b18d4a011e1588a69022e29ac00d89ad0b8e4f0446888930f0617fc02280470e16296ca1c882c8e170ac400d89ad022e29ac9e088d1112656f2352c5c70dae1c2c35281170036007403a82ad067626ac9e088cf110259544d28205132a5a6cb17470b8b4625aa352c07500e60d342e3801b00e20b0408b85d986761d9c80445c7822e006c4de8993137626bc1db86d10fa2503c4bd451189a210a48404381875e464a0b4d0171d8a097c7e24117822e1c2c393801b00e601c403a80772b4a188c160834d02d20e044bb897b131a0cec1568609200d05a608b807500ee1c2c311801b00e20b04ad297270a2201cc1a6930f02d1144602080451f863b0c12f9014822f144439b81168a23171c1d189e50386242208bc51100e201040238077022e176434684eb27fa1a942ca46f9834a066475446a58a22171c03986e70086011c03b95df0d9614d42d085868bb3171c2ec8511022e577c16283790d7e1d6c1d78353100a45242d085a3122e28dc0e1891a8bef0814b1745c78e6e01d4039834d00365d2403b870b0bee187c3e890530082011435285c71d9a096c7e646a58086010402280471e6a3aec8008fbd034a171449345f780ea006c00e82050a221c2c03b86870e0a188c2fb46278dbe4b922ecc01b048a09044bb45118562293c0e18942870b0df4af042b18bb21c2c28886f10d4a237c46d87dd0ffe0eec1588a570c4e0e144f595a5048a26341bc92992b4e24ca313c2b10bb214444c691fb0c4e26ea158c5d90e16144415895c10df2239c4c491fb0c4e26da37cc5112b820eec37886a511b61ffc46f87dd0bb21c2cb4889b72b4a26241bc966b124d1a9663285108c4f0e8cad243858de214444f589bb0bae0e1449945d98562299428882ad0562264437882b114ca144434195c123f6319452c89bd11be1b9c4498045008e5a2c2ec86572b8d184e37390b28baf0b249bb45c791ea070c4c245118a22171c00d82b11356269c33a89770c260e8c2eb4613803614444bb89a70cea171c3738043008a42cc2ebc9952bc2265a2e3c6e70036010c02283792166265400189968a23006c4d3801b1326006c15889ab12ee006c38589a30a1f1b7c441450d808a011c2eb4483a8264cd2174c3c105d10ac624192d30561120e48882b18da21bc400d89a70d060ac488f921c85d309143fe42b1931a0ac400d8043008a120c3738a23134e27ec8538a570db2235c4f590b305a20de4b7d82a707760ba2241c2b10036011451189a713f626ec11e90a707261da4153943114ad0ac615886db003626541dd86f1264e236c3b88fe112010ac61588483136a0e4c19782c7263e246a241c3b90dfa1b6c00d807300e201d403b8627058e264c80688f885631bf436d801b0562016c4cb900d12110ac636d82b087b722643f2960887032644385898885d30cb48ec42cf87720acc436858285631bf41c092c2825319d434c410b8cea44ea01bc2a521f1007e0268e7c8037007c00d81290da20ba401b82b1138e000c4f0805b021626ca158c03702520ba400f86d10de20ac416789c1262e233c46488812122274c33a86091b421c441ed9132859f0ac401b82e90252016c4d7876911a21e3c977860913a50ac6174812900e601c403a807705625ca4158805b02520ba41d0801f00062422158c337006e04a400f91e5119e220438d86f105d216cc15886d10e260b3c45682c509065bec84a89b4890701cc03a834a859f01cc021804700ea143c286834b1e910ac63b4839d06660b1c5564037803e04a417486d12502235485688cf11021fdc1cb86690de209a401b851113a60cdc1dc952f25ba120c8ab845302da08841588613059e21c402680668a2301d4039834b003e04a417486d12502232484887270e7e01c433a82b30b061d7c16187432012270402d87d085d304a4368801f131a4a2c4be412982520ba4288897b0e1626242e381291319171e19d86d7003e1bc48ef95908a230ba4094801f2b4a0e8c465897e85d32644094c01f0252006c51282e913de1a9436789bc85d304a4174805b13790ba6094801b144a01cc03a82dd071e0d341d6833b0daa007c38d8043008e38bc81a8f4513ae144c28896a0825304a403a807305d20b741a681d9008a171c19d838f1f8d171e022833b2d6d0ba617495a50df10ba617485c70df3007c36986f1135e1f441dc95911375171e369801f0de20e8c4e08337077256444f54401a1225bb2174c01b003e000cb1589c7003e577c00182c5076a171c4e941298e16006c50e8129136e56941d187f482531c2c00d8a1d00e601d416e833b069a1c2c03880430082011403a892702523a5c796825b05863cd20b4c9b70c1226ea046c6752da1006e00d81691386007c00189dd00b626c419987990da64d9c4fd401b8f32170c00d82e901190fbe16382ec811b1e642e18169003e1cfc038807500ee188c27687650082011c773907d0916422a02dc2d12bbd006e3cc801f00b6006c2b293451495006e369801f0086011c0468a0707de487494188c91456424427f85350d66006c52391550df2272a00dc073003610d42cf926287df007c021804708e21bc452686e50a6a13bc2c5914911c21d141dc89ca811b))) (q (ReplayFast.packedGroup 6 0xc3416982048833126420c48e781d656e2387c0ef0e261c3c47391a28c5b18bc316926693df04240c349eba4ee277a4f4cc2713bd27964ef87450e8e452497e441f80760594076876e801b084c9ea87930186002c006841e93c705e4296959a93c308b418649df91c24c1a4eec457096e2e9a4edc5490b490d56357835493af090433a82b3243e57a24e9d65d0f2127462b890b8939f1b9429a45ef8bde433a4e5c2a92151272638e9696805f04dc01781e2938f02f405f802925e9271633787250caa094cb23803493830ecc8e348c7918e4e7a496c9c11259270e35783588a3713cc28d49c1838629124dfc109030920e61398966841b082c1068083006610e233ec6ff085219f423984f7107212aa00cc019212526f600c919c8ff700643fd4411803210424ddc01918f926de00c92e0936b0064b0549b38032403a3a4c0190e9126c600c90c6935f006494349ad80324cba4d5c01925ad141600c850487f700641fd49a78032465223fc01908fd11ee00c847a857f006415f49a5803243824d1c01921c9266e00c90d6806b006401a4085803202124ccced704b63f3a499d109126622da4cbc72324c1265615095528dbf16cc36f82c71155264e00c8463232126460b08142931b1264aad498982c614f425491a4930b0ee4b61414f80a2053a4c1c71d24f50a2e073828a8a4305e4290416f80a205ba4c0c6d12ddd25fe00a96ea92fb1bdc51d497b8e3a4f0a4bbc725252d14be025852e8c931924ab848518da22142490c6d31241003e0ae800e91af041446b4455888211524b7c1991b8901de3738076808f1164023496b842243124b3c0e11d21259633a8c3e92bf037cb5f495b8dce4a7a4abc6e7143d0c36373830c86271b9c189430f8dce0c3a4a9c71f28a1253e36b96a08bc71c642f1494b8e3a4b52101c0330405250e1648c16927b1b9ca11493b8cbe512a499c6d72881249e37894d892431bc4ac8491b8da656c248bc03f2a4524461d8964282571974b27401d860e557a007c1030255001e24593810f1202c4003800f003924262e785f12419173e37385ce829f03bc0a74901891617da47ac3dd20791f461cc87d091d31c24b3046b380d6016402a806f0d661adc37295e68c8318f432084c691cf05b40b58712917b47f490a88bc897f131425f865491af0684a8d436587520eb41b283118dce0c42465c1992a8d22562a68c8a910746c412e4871ac5a2e942b68ba290871b9c2998c5282af05cc0a881570abe5022416c0f709d51ff600c8cc289bf05e426f852089bb00e426e47f581c246d23e8c393072e2a42215c79510524714007842a8f8f0fb4220840a8f7f05dc92e4799889200fc077816b0ef11e3e01c80df0edd1e3629681791f011e0e07380ef1dc11db639282d128f51ca621493648e1701f403d86208d9f034434883c5249d17de07388e88bb31124228906e8b8f196437a856d2899143637a856d1c750cce33b88931076133493c432591021fdc37b833322120c942ff962289cf13548fe916310e6302a256c0190d8a46548b342b19ea6069476b4275805a00c40ca426b87ce5aea103c44b080d06b60d69248823700f498e41178dce0b5418940c982c6051203bc3a3216501d6402918f229223542c886290e5d01ce126829a80e3006402a91be80b7039425480c8808f15449d080310875011618d9518803b00fc245844924ad006600e8019022e1b3a021d6c7113d007602d801880370ab48164019822e006c00e8075008e006402185ff008a29944fe850d14b218042fb8a62808b006c00c82b10b8e01144cc89fb13ea4f0432d88d11126590426889f6808b010c2ff850d008a26343048988808b010c2ff850d003601144d386091345011602185ff0a1a171c02286790dba0ac43c69567141613445214045808617fc286801b00e201d416085c7022e011452b9727075a046a021c01b00e201d416085c7022e01cc021898d2e4e01da021c043003601c403a82c10b8e045c03982ad00ef0d342ec404380360ac42e381171356269c4cd86dd0cee51ac4bb40419e0a407413b8fe280330ac400d80191336283433c81171422199c2e393c1055a2344449869b09aa281a00cc0470082006c00c89a7099a19dc08b89ab0cce171c00e80750086234444986970bfe17da021c667277d010600d8019134e133433b89a5022e006cb9189aa8033081c00c84cb1495006610385c700e201dc158848509ce006400d80d700e6010c03a826b00823ba417383431e110106103811714ca199c2e386dd0e3201c403b82b1090a139c4b5804104e609d4256889511924872256c01b00e201d41608e1e8083045c532866700e201dc158848509ce011c2e3804300824bb44f583c912663b640d28f5484d7045c53286670b8e1b7438c868500e201dc158848509ce011c00c801b01ae01146fa8ef312d6487446888c9244e568413a89eb07923f42103c07100ee0ac424284e7008e006400d80d7022e00740228075099a081c1358df51bf23bcc4b784ad1fa255347dd82c104e23f02256c65d04e609d42498895113909ae135801b00e2010c03a82c1055a3cf2135c5c7003601c403a82e704d60b04156900284d701cc03a834c840f19742e387190dba1ca4266865d0d0a11b403880770562121427380470032006c06b801d00ea2344464883b1126) (q (ReplayFast.packedGroup 6 0x31a6f6c051009e3db26f5c057044e02126f2cde50f1137a60d785629bcb20742064de38076540a0eec16d03b936766ce8d4a9bc338b471486cc9bbf11242054dd582f608a41a54a3b80a628ea6e9cf971d8a24048124dcb9e7a3d0474a8f351b963cea6e6c03b08a2007c8a98f6a9b9705ac111844d000d372619080d49b8f371c84584472101371e228844321093716783938b1d8936ee1168233061536e607380ef1d7d2e5e26a84d1172d36de07380ef01c23a324bed00307ba4062432c97d10c9365e2318f431e0e3b147bd800f0f4235bc3c58d9713f536ce80383dd203936ae0b5815f1e39369e02980f30109369607080ef1e01352e3028d4a9b3b182466a4d9b81ce03847454d999e863dec7628a3901123c1a6cbc48524052f5615982ad17a936267a78f7f1d9a36247864d91854a0f949004d8f87ce4132513cc35144e30e26c6c62107c202126c5c25b0169051e08181469b13022451c4d879ec635bc7c6497985660ab44bc4d8587ca419a06dc05101b535fe14a8e149afb03ec2764d7b82ea05520acc55d02b100260b293e51b821e84004881f080d35c6026803b003e1dbc28587a72e8a16026b7c5870b1214dc6b6c50b1ad722c4998808e9acf11648774d63807e495a678c7530ec1330e29b8c7c995718fc32684a498fb12a486c8c65a80a1152058c0eb0ede1df48d987892b26132c0584c3f8dce0bec3664c31986230fc11082131fd530fe6188fdf042e401a618c2150446087c7f14c2b9fda084c8044c278396440260cd3d30f8d305e089945297a357f405c866f01392ece1119678975f126c4fd44318a7a55249f0843097474b1401a4b5589e651d245ac4f313d51e8e3d181a911692b063848562956b32941e18c4c8827104c01a4aada6862b2c1be8a908f473ab43d1400d84e20032551c19b03323a8a538cb85038629ca51cd6d3015d266678384a9204d25f677584a91eb5222610d821f1f890966224800682d305a412c899890cb3d3c7758f2b1e3e3ccc0b08a388fe7000c5b54777899616c443b887511024504a9c87128e5315b443296ae8d8b092458f462d87ae2bd45538b5900061bdc5b5833723a620045448853110216842d18b43169e2c9c2b693650e521c542118b650bfe59b2170c2e115ea07541eb8127058a2a4c120837d0eed0b861eb862d0b260f5c17086c51636589c54b42e185c22d62362c3d70d8a1afc36486cb06060bdc09396a5066e1fcc5448aa70faa0df4153903307962b0a3f9d6a52c4e2a7c53784e70b422a7234ece112ba518b61248b372c4e2a6a20ad6a515f10d46279862d06a10f5e1688b0b05a22c1457186f7024e0f5c57d8b0309ce2c0454a8415113a42448948aa3161d1056159865d2d9a1a74b08841515f90f5e1688ae307ae2c3409382dd058a2c1437b859315fe2c0cadd962d0daa13cc38e88b9116e22ac8a088470fe618cc28c897d1152262a167c337059d103e207803487af0b440938ae314e22c3c44488db0ee20f5a1e6c26907992a8e2d08a7694e30b445818aa30b46168457e8b0108e622a48a488d307af229454a412785a2049c5858ae3155a0ee458785a30b422bf45818b01160a134427b83d7161a29c48ff8afe87af134433b865b287e466c1eb915a94e3049c1688aad15c60ee45878b0316162c142d08b0109ce164c57d412794e22ab435f85a1156a0ec40934ab58d7e2ab453885eb102e16843b383b115d62bd45778aed09ce164c57245eb87620ecc55745698c32116c2f595ec824f168c5738aeb15d22bd42b4812715e515a62d18ae70d0e15a4576467d95ce2bbc57a8aeb15da2bcc268867c917b2aec55e8ab3156a2ae445e8ac094e30ec45384b4d82aa06fa538c3b515f10ef653883bd14e92ab655183b114e92a8e1688a7694d70bd486e4a6989ee48dcb574a6585662f42531d6e10dfa1b7c46d49bd937a25da34bc65d112620d4246910b0d2d12b636484ac94bf1b9c8b0427d84ce4e2c13e4a5d89fe15ec29a4a5b82264cb252cc71d09aa11c434d889f228255641a3401980a6006252bc45d27bd07360e681e294ab113cb16924c94a7193432284c6949f148c2cb4a4d89424e52525c0fb08ba5672523c16d235d291607b805302f61ff24e8c6d513a1290e34896c09483074c1044a3f97662e52068c1bf01a2169251ec5af1f69288626a8a20947703d40424a39863a158251bca83175e2e4251ad0510b5e4132518c4790d12131a516c057045602124e1c9c311b645f2066d05b019a4182515d0bb1b4128a69098594944f31342668c3a944b13542658b2694472d6458b84cd164928862668c02943f3e5c7da86951f710f06321863d2bdd0efe1df8b4d19910efe61883c1077e30aa50ec2230a550b6eac082db0329286604184b380fe1602149c293096619524e1c7ff228205fca6a858d0c72270a50bc391051d284631486a10b15283645d92a294170b4c0f24a098eca55ca502ca051831281e1db8fe6940b070c55147af89e61eba354c6a90b05280e164837b06a508e611c947e86e30b640c4837094031b54b9249ff8da6208c44085c90e220754196830c8d3b197426a869c890f19d412082b3076a0df43a189d726f22274243498588e226124fec39704824dd24fdc081254127e611882370621199e333943d23f927de17e81e293eb022c0d1818493e7) (ReplayFast.packedGroup 6 0x37d63ac865485c714046fa85291d160a8417180bf0f4536466c88e19a4020f8c8044df59c4a4f642d1899505c6001c2948599219238dc6b28a23279e37d26b2ca1f033a06647a942e385c614a428047179d8a3b9c34a8ee084072efc10142e39c4a0b8a101cd6504063caa171c5010a4a1c8c150800727b2265475085990e761c5c2d3868d1c32149c28e8e8b1de60b8a745ca831d162a02774ca851cee182484547178b321cec280800727b2265475085250b463bdc9118717265206f417191931dd11c5e00393d9132a3a842cc873b0e2e3bde28085250a3a149c9ec87231de738dc9eb85db0e0a43546ceca5f24e11c5e2d185990a02265429282a1244602fc9ec82e3144636740df871702ea0d2a6ceca2327b20f2c6818d9d117a0ab48154ee994462d7c8454ed99db23d0a771cdc11b153b667b186951eb93b561e483a89d675bc48184ea18b7a16eca668e6c8dd700b4015958f2a9518761d683a90dd6255c16885bd0c393a7e7a186951ec5363e6c7902c9b330f9c7a74d899b320f9c6c449f99eba06647da461d9cda27e430e4e9d943e06647ae4e9bacfe0ea274acf4303323e5a72fd40b037d36ce293851d0a4a32ac366411f823e29bc3348a8a94172a14304811e87ef0bdc938411f950629fc42e8a8a800f1404294800680830ea450540078a020fdc00380411b6606443a587530d1a1c8c3b386e50e6e1cd472f818f023e4db4327836e9cbf027c73e80a49c7b12942cc40078a02001c1fbc7670b2638f2003c50b0ece0a849ec86e50a3a1494b8e87350b2602fc3d180071c6e4f5c2ed90d505c249c2003ce251b6636e49ec87670ea6488c1fb8e8303d6031c1368c6b19161a546d580069b67168c020497d82c23aea352c6430d491c5e38b897c808301042804d7b85662dd25f8c2d12d69010602087530b4e0a8405c80291d6e501c6bd81be9623589c53a436da19e290418842e385c607a434a836c808336cc02046f986fe0e641ca8bf0808314a4020467d846e4f3a020ce5f0e9e1d2c02093d90dce1c8c3b3851d0a4a1cd41fb85bb0dd64f8c75086cd0f460b821fbd3cf14150106294804086db35941018f2885c73a6c37c819b1d290a7e936841724c9080e0d28eb2808336cc02041e983d23a7c0cd8f2683d306640d28eae80830a844ca87671c4a3a0c39b804124421e8c73a40418ece1cd439b85250a3a1b947418e250e9e1d2c3a993d9132a159474e957d008217042de85bb299207949eb92390cfa0b8c0f440419d0638949ec87230d9a2c441b6927105ae195414f85db211e081471b83f70406010274ece83132a3a72505ca0b061d3b261598a6e881f11ec2078c349747521c1b88ba29417282c1854ec386c20ea274ec7a31d3938e6391936d1c721f6a71dc9b3061d2e7e5cb8e3b099a2e7a75dc31d00193ab616983108967119c25986209bef3afc0d28f3c9a0749a4681966c818f37dc0638fbd043a401a307ca5f0c1d367e8dc8d9e9d4b196c49c4ea18e6a1f6a74eca2304d93a6e37c8f209d333aac0d28f229d2706640cd8e9b1d3a3a5c74a821f122d35a6b038ed5034a3d426b2c19903363a826aed7531aca06646b444df89be0be46ae4de59bca0f9c1f28f449d1b08d451d4e8b94fe139c53c4e8382f6538c2c34e7da96e294a73bca7909aa2a0a73aca231be939461888e509ce7089c5204e51ae560e9a708d36d06c2514a681d62f086e00cc102467d9446384433e4cd599aa340c66a84cd19cd38e61e4818e9c43026408981949b67164c3b34b118e461f6a511ca23144a13445884d9d9a96070c5af443d88b210f26aec179245935065df8c6b9c7236ca38bc3e707be40fa021c0430d351c5638a869f0e2d0b8e6358d9d144e0ab41714d3385b200d2209c413244934361db8ffe85c73f0c80a82e3200d30d601a82bf07f92f5e6ae86090c0a196c3688d331a8251bc686426d9ca240fc1ec903680830a640208e2112f9010614c8d9d144e010461a8bd684ab095413687cc9bf305d497f4d8b9bf2362a6aec6050c1235726e0c1651b8139c636e97089cd70144027804b1ded39a623391709ccf488c2338e0a9cc719b4aee4e07807600fc01c8e9a8c1f078c9d68e068bb3183c2ec907f088241d2728c3dd07c64152725c5490542436a71ec9950b3a138a71dcb97173531ae94a84d118d538e61ef83e7208538de233862321d601fc70f4e35a7965552712c61b1c49065e2d081969bef031c6fb4db981da36e2714c03b007a00e47494e25854246142c34c35855a30d2711c3690d9938865eb8bd5055a0acc5e784e717a52efe3048605177d387e22c920e8bb3110c2ec4e119c2240fc7c2831d1fe538467088f7d06323dba708c31b06423fa25e1cbc3224a2efa706d5110b4653c2269c4d709a62e6a13fc27f2622161a6facdf5206e0f948014b6f855a2dba705c6210c3208c4b494ded809a37b26d2c0ed1b49382634792389bf30f9c1ef8f469bcb3cd41f18f369b5705946d54d8b9e720f7479a45c5889a17146f28d8a9b970acc87440c78442086410f8dfb1f95007e04480390efa031c3c482a9015d001e2648df91b96007c0038ea49bef37ec6fb4007803e001c7bb4e078b821b326fdc20f291230c26fcc44908a2408a6fbc21b04463f0a6e6c0ef08a2373400f879d27ca3d926fac3e307ce4042063c78f2366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d3604b88b107fb13541fe4f4b8212534a0e9c1d32205049e511812720d53d2625d8e669e8f04649964f05894e1214285853724364bcc5df8f049e83549c7834f39a5e23ce430c4f3daa4e3c6a79dc61925e24f2c79cc22b22a13cd600a8ba49b2f2a3453b800314e909660758258939706246cb41dd82ca077204bc0e7012d1efe32f89ca890f19742434115822a1efa796c65b2c711e3e025878e851706941454f2987224c8a793c15d27fd051e0ae81468833117420c4f2584224eba4fbc22f13ed09e633c82789ccb03847324c3d8da630f226ec0e709b93c7e68584cd19dd3c76159902c9b1f2e7c6c74f179cbe0642788c3a30321392e25392f316be392c7734d9984d636640db8d6f1e130f9c7bf4f05a10a554483e4f0182f23652779c59f09c53bbe5af8d869dc73b147a181b11f2d3b560018a9287fb46ac2fb43ab87fa0eaa764c54d037d3a8694d8eb692ff25fcb974dc5a05a26646e24e9fa9220f9c3e68ecc9d3b06d474b4e99a03e3dec18d90089d2f09ac14f901e9d073dec4c58f42841b17c41064e6781ee5cd26eec1c31bb937ee3838764818f37ec0634e5f8e4a4b6a728c5a10ec93846708868b079d2f0e83e8bc3204927be04889ee9c974e2c78d4d899b360acc6c44e3992ae0ea271bcc1f055231424a0c69128364e7a47fc94111fe000c4834e25a26e2512699d129225e04a25e9c165025926ce15682b317a50c2e5458a8d0cb6411a170c30b05c20c3a1d5c9b307565c146994e0da8221a6a704c4672bda18626ead1ad1ba501062339138801b0104006478395461e0c7954dc9a0fa122c7734db39d4e069478f4d9b81da366a40bc1a9034e3a8a259c16502be3c7a21ec44d088e41c214dce990336066474b40cf8c8a3752003c0072b06033a13fc23323d501067c58ffb063a4132003c0cf000e006e1508eb6800f033c003801b008206cc13f84b323264a742d381912ada4aac261954a84ff033c020809f274e06cc00d85a7032255b428082a127b21a34261852501a659b435283c70412389414d40418036033c00387230a024f640208e3708ce4f5cb85866f0dd2464c3438705014a38e2020c007019e006c2808041256209fc0c8913f087a118c90d8e4b24ca164c40b88bd977e176677381a51ec510f63468723098e5b5c8c9870506d236ca13fc5a70083006c9c18501000e033cabe85a3036a464c2c993d72436149421e93d9090a09fc9e793d9008110f628093d705425b1428593d90586445c6c28ac504160ab46e4427f8a02142c21e93d727b247ac0f5827e8037033c2ec94af019e17640c88007019e26548c993d727b2168c0d98e2517ae361445e8a230035361638b81a51db117669ec93cf0bb135063ab8e228bb31404293851d0bb2033c00387231a821d5c1b08d849a83001c28085270b3238942ec852523264f5c7338d408bb3033c00381b50bb23a0cab985988bb3001c06781b5232655f49ec85a3087a4f5c0d985010a16265429285990a4e399cab981eb0bb23894063871717ae3b6477992cf1f1537b607080e71d1d372680f8f7b1fca37247a14dd58a3a1b326e6c1a51d89365e0c582d7006936160c8859906d248c26b2c6dd28dd340e77081a51eb931ae7d98eef09523eba259c4670966188411893b6986329f453a824914ed2f5e8c98e0897871a5483b4b0dac3e2a541cb8b0c819f033c2804a0b8332069c7d4475988f24e7a324cea1206117f604e80b885c7287c74e81991d3d0a7e1ee9008819f14a41718649093a3894324846305c6033c2d384bb0e460a7c2c381750eb20b7423c868d000e17f47648d968bfb164c3d185fd06be0ea23acce250c92118c2c3817b05c6033c0038593075a1e8c5398a8b07264802324c649280e1d6240bca0b150a1984545475985420b8c06785a70c9239f434687230cb34a149fd4649819e4f6415082e30b4e11e400385930a16121416186491c6e105cb3e4649943e1c5c0cd81b11eba3d0c34a811e8bfb357424d86548343067c0d08ed6853f0b8c06780070b26464c9eb921b0a524f5c2b28bbf17863d8c7dc86590332282a13fcbd71fba422c842905320fa3c6c7c6821b02c2039448b40cf9c4a14a400393d92706033c15085a305c6142c13f87570eb206ec1e5881724d20a7c6818e37214e19bc70a85fd0c9210dc99f84a4902f4f649eb820b1b9909fe067938305c6001c8c993d7243635945af8d852061033e29482e3000e164c067827f26360ea23c1c1a51d69048e7738f6303623ee2067c2e30f061c142d1843d0eae1d5435e86bf282e4f642c98817247206e40678123081e092c14d90cf1baa394240bc7830e0a1d5c9ec820b000e4f5c9c18a1f05c6486c2d1843d0a1612146e388171c1a1c5c0cd81b116be3d8a40bd3d7143e4f6428581bf1b4a39ac0ba834b18623b8a3c1c2e30b263b54171800723264f5c90d85a3087a1d6c40b938327b2164c242827f1b8e287c6358e5f02b605d40bd81bf1c1a082c3c187171bda30c426e4e5f8dce1914391858708be4ff47068e5e98d74f5c9ec91eb17ae31aa77ccf8d1ef61a547c54ea19fca17848134dcd9aca3a8477c90311e863f940b282171b993be634a8d8497bb4d0c1ca8bdc801b40b47fd904d1f163c5c071816100193bde01f803d1fa93bce5138cd5055a3aca750d06107ca40b2745c32f27d5) (ReplayFast.packedGroup 6 0xf3c20f8126819f164c1d44097803e025c008846727e601fc31087090b2e1ce42a28f16812f1654008846727e601fc31085a102f658ec00f866f0b2e1c8439c8e970e120d84708401fae3a004404b801f019e149427f852708ce4f740cf81ab0b321c8439d8e0b0bb61c2418a86cc83574eec79c8d8e819f007c29284ff0a4e0044233809727ba4f1c171401f8b2a004423393f300fe18843848097033e58ec94d84a10946165c39087390bfa176c344801e816b10d45184097802219f4008819f012e06ac23393c707ee149429b854d23e636ac6dc8e07019e02d4269896103a50fde29284ff0a4e119c171c5930c3a0ad630c81e98cde38220d5c0970022119c79d854d035613b403d85990a4a149c390873b21ee0fdc2ed41ab9e7615f429b90a705c60bf4a4c4097833e004423393c727e605ec0ba84b30356025c2ca40b5819e135415a409788ce4fcc03f86210bba05d40bd815b2c764a6c9e384850cde025c25293a51c5236e429b8f350e2e3c2402682b503d20a6c26884d70a92087c9c980b4856b1c5c784804d1b72033c26b82b3056a0f9c8748ecc835714dc0d5871689674a6caa98497002258ec33784b28d2b176c1fb86cc833f004423393c7033e4f7434a852709fe14943bd85990a961c8439d86cd062a176c311886580f602fa3bdc52509fe149c23385930946382430ec7090c391a56b1d85950942128c259c5970e421ce42ed831521ed067e3bd854d002219f42be850b08ce4f1c2a4819f1de647cc29b87171b3236220cfc4b30a4a142c2428695033e03b414d80b51d26087c48b8fac8e2f3dec7cb8ec50e2e3d0a3bdc5950022119c9f9854d02f64f1c24291f3033d1c5e7a6902c835747cc0d546958a161214771464781ee554a307c3ed088210ba2e2d1b312bd10f60d28ecc883f09ac1fecdcd1e850c5611883f6833f14dc0cf82e385c63dec7628f411f2d0b8e78483e71d9a3d047d0419f8a6e15240cf41d3838e15643de82b51ba9067e067819f037a37140d5c2b3055a3a7a0cfc26b1b163dec7628f4d1f2d033e7708f8b205a3d447da40b390ca06647b38fa11de23aec7c8409788f2453200fc5450b2e16ac3908d9d132d004604b82e31de60b8c0cf85250afa13fc293850b2e3a025c23193c727ba14dc242921b003e13ac9e580dd01661c2406780111d4e3e347bd8f871ba236cc2e2860f1ed1004623193dd0021033e3848d670bea17ec32381d3019d02ce04b971d033e15f4292921b0a6e153423193c727ba0ff200fc48508c64f1c9ee8537094e4bcc0d58d9b1c96007c2a880b28357121423193c727ba0c540d583fd9dde02ce6d98011802202ca18ac1230f062d7a171c19f2e3a025c23193dd05c6554c27180dd01ee129c97983150a4a15f49e38bbf0a6e10f445e85511b0d0c5629292230b310b8e0cf84ff0a4e0b8c2a58f1685c7153404b846327ba4f1cb8e819f090a14941718d9b0afa14dc231878307f90b8e73384b71e09067e04b97370b3e025c23193dd278e5c7494d97371e9213b424b848525e6129c2cb9223177e0c5204bc54d033e14a4292857d0af6142c04b85372e3a3b6477c810302ba22c46b787a90f3a04bc16e8695265214dc76c8ef911621e9c3d6815d00760b8c9ca807b1b4a3be402691eb018e107a34ac5291db215f42bd8d851add107e3bd8bc2833f165404bc54d2e3a121429b8ef90a92025c250819f0a1614a476c88b11b8e2f0c3d4881b080e0fb484090850d2a409a0cfcef9009a4a6c7808ed902ba22c43d687a71db200ec6e38f1d056a107a04bd71d090a067c38b8529012d1c5e0cf971d0a9612142cb87210a42025e29b8ef91db222c43d491ad0e2e36149f4809724060acc50fc1b31e0d067eb8e87170a96151477c8d710a4e15ec2be85291e2e3b6450f819f1add35c638b854b0a8a025c2cb87391e2d1dee7af876e8c0314947c043f1916210ac3d6401f887a007c7629027204a0fc4783443d9dce421483e83f11e35007e703843d0442007c00081651d463d6477583f188aa0224a0291c48003147c3be80010ede1e4c41291c508aa3c4a00fc51f1eb63b7c05a8f1502ca007a18acee71ec6599c78d40b59eb6069476f40b382be01347a18ec52062409445880e7034a11343d68e83023635c416e8fc5042e0c547f2401181da12149ee80111dce3d8c45881a50f5246b405a401181da057c02693dd092e381c24282211b960fc47518f59089a1dec3bc876f0fa646b440d87a7028a002c00880130166551420482a91e62180486f81fb1e650fc60af804d116206943d683f11db9372e11080ed02be01349ee8485092e3d547518f59089a372a7aac22101da057c4588d710f5211348d68edd016b0acc05a4f1da05a40c407784510ede046c10b82231f8a3f9480482fd2abd0ff61fe8f1d1e823d547cb4f5f8ba211348454f419ea23d0278ecf6709663c721fecea71d8a3ad40af810929a61eb43ca82b5055a3a8c7738d7112ce111c74783fd1dbd3d0608494d30f5246b42fb84852aa6138c07b84a71e813d560af82b5055a0acc7dc8f2b1ae21f342238ef107fa3ec27a8c10929a61ea48d682b32a153c762fb878523661e2401c8f8d1ef608849e282ad1f12257c77683fd896e399a04bc537143e025c77c815f021205143d491ad1e3a542a04bcef902be025c08483fd0289)) (q (ReplayFast.packedGroup 6 0x17fc4e68714841732946a98c4d0416281a633c3bf000e168c6838d2d1a7613dc662817f08e61644437918f12223292563cd2d1aae34ec60d86d12e2a23248b196af0b46341a375c2a124d2161c0ba81bf0dd6035a4caccc51a7605fc4ca4aa3ac96328a4cacd2d1aae331469d84f70b1a4524b838c1a928314ec09b48978da22b1c98c454fa9361a52259c54f000612cc6ea8c9c8a9f32e4663928319790efe2808897077e2d7459e852796b219d46e643bf877e140444b82a127b214a42c98765017e0b0c1fe85a521f22a921dfc2a1112e14041df83790b2614a43b28dd0877f225c1df87650a0214a43c185010b260a8405f43bf912e16940da81b3054214043b28593272a26540be86e50e424f6429285291b9e0ac47ab873b0a4e153c91282c3077d153e3b293d90aca4bc42a78cef1aa218246e4454fa68a319c9ad8cc0877f39f413a93d70d121f6c2a78941077d225e44b88bd96ba2cf45ad92831691225e4428de1054214043ae88bd0b4a4f642cc8529112e11e455184a3137a0b045528e94917b1d7445e8501112e05f41d48d8e9bc305f444bcde1112e34bc6c48d56912f1bc43689319112e232443d9091285234ea6f0cd311ab634fc98c84f7287522f625986d1071a22f26ead283193137460d396289b9f14a46814dcd8b262d24b688b169b970f1455e4dc7854a43e471b4dc59ea606647d44db99bca066466b4d9d997232c48fe8cbc90cf236c43387711b391da633a93088e8f1bec3a388db0ee22ad463f876918352ad6738916b18f11d1ea618ab50e8d362e4178d8b19d536d61da94a70e8d36ce623971f1821368eac68c9c9b3b479469b4d898df619d445787411b1234f26cdd21b1981366647a90589b1f282c2948f5299b31b2c66c4d8bae0231fa4bec37f1989038e071897c8197440c0654d898cb64ce26c3d06d1b0b0f748284d71842a087c7f24d678d6a1b1cba38004995700141ff8caa99b326bc1bb45c581aa023c1db85c50f352e5e364973b062515c62b6857119b101065cb80409a5316bc77044c586fa5422050c4c50141343e07e956e99db586401594be99cf444c80b83d9203d335e66b8f9507c63e4a66bc3e52d0933564f7947726a932b6656905707ba40e2656c3d907c641024c8c31b1321319e6948d3719ce13dcb024c57ada233b2510cbfb1442306a5e5ccb119de000c6494bc38ae215b45964bad8ada2a723acc23513361d6415e4ba18a7a0fc25ced55f039a517a515cb0b16d20e2c55343bd877a28ac558439f873e2b745b4838716150e765f7839d18cd2e5607680e11e052e3636892f88e231bc488e8710970b1bec37e8c98811b306c6088c0d011a2fea586d58515a128c6ac68a7494570eec54646ad85920dec3564a118ae223b24fec66913f91be637c8b0c93a70204b29496181224d5408489d2917b32e4664927f197912ce2598cc6900f03dcb3747f3972a2e3c1248bac8ef732f4b528c9c8e5b333cb528cac8e2f2c2c3f98af48d2b3324b528ca8896712cc6ad467d99de02b460f461d95de000c58245db9dd609c4799457b8af62ce22dfc66f2bb915ee587824915f1151637883b50592343c84c4527998a0ed46ac44df9f123e342f08f7289a70cdc19d8c568967000c653443d804600840c78d5d11e1103622084a900010c56459880723b90ad63978a110e59080e8a190af0e59048e93e8872819f219cb7040a991b62792020cb9d09962e82008c011008202a406782730af61cdc15d973b0d761b248a793c7074a58dc18840cf8b7616f43b385a1177e5112054c5bb0b7a1d94a228d4b0386049a020c011062a0ad437284ff0af6033c39080a90e761cdc2c985290a4a57f4020922325e6152c2cf8f170406142c5af81231b921032067c0cf0b4215242a58545062a1c8405480110e721cec39b8f1709be0ad42bd85930a4a57f402092232cda080c77440cf8aca0ad418a859300221c842bd85450e721cec29280412446033cafe854b09be1cdc2a480a90576482c20640cf819e4d1466a441f887a3d3a020c23500823efc384869485074534141440da1163b847ae81a516bd0fde901938912bd0c5615a84ff0a9638e41d642e386762e1215ac27300210a06347824d1ce60a8a139c61b253646142c440cf819e3c7c2688cd684df41341ee906a83a715ec2be95808153004423193df0152186c2319720833f0a041468654815300442318da309920de42ce819f054a15940548bcb17762e3451541ab977e3e3479e8fb8833f0044231859f1b45010e32d804281ff1b942c440a98cb61cbc46888d311261dcc34d85b10cea2ef2008d71d002203fc7368463278e001401f85370a9a017c7448dcf1b7e02a4226804d02be5432093c5bb0b7a2d7ca2240ff8022119ca5c40cf89aa3c7a04bd1f504de09cc77e401f888616fa008d71d003e004404b8ea10a4e1494aeb80cf0e120ad2067c011003e025c75095d709fe119c9ee93c70a6e149c72f85250a16026424293b9032a58f46f08101023236d46e88e811cde03b4a69804d02be11243d487ad103645cc206820f0b864bc204bc01f0022119c9e380970a4e13fc29280ff0e12033c78b40ff88ce382c9e88e6906c9033e04b8527002216842be84ff003e119c9e387091cbe033c2cc87210e764db436687db032a1a2c344809f09c603fcac083a5046e) (q (ReplayFast.packedGroup 6 0x21ac43787dd112642b455285e70c620cdc2f18333011a31322f1cc390bc62fea318cca50926324a2f3cc951876300c19b85e3872a4a9a1f7c7050d0e33fc69d8c9d0bc6338c2e5833308061fbc45f8c7912360fbc88496a91a6d178e00a85931a2d172e69d8c47055a32741db833719fe138c67184cd207e4e5c80c439b806e168c1cd45bfa5921a8c928439b873634b465c8c992c4e30321cdc39b0b7e33145848cb30ce6181429c888d114218c22dfc39b0b9613dc0bf837f0c6a16fc6528d070bce24422dfc17f09ee16fc2f1463589ee341455185e788e645922dfc4730b7d172e69d8d390dd619cc302888d114244ec60845bf8b2246ec29c44d99a223474a988cf71a36310429c8605111a2284b4c439b806e0e6c65c8d250b4605fc67d8c99122220148a4930c873700dc2d1803703261c1434380150b7e172c27b85e7198a32dc659867709b221ac449833319620e6c318d13b17d9179e0bf85e708e61644435886f231e592c652867712a62fa22f3cd070bc73254b138c028b973dd465e43499a7633fc6088c790cee197c15986d7069116fe4be837f196e32cc2c98d9d1962149e199886a89b3466c659439b8bfe18246cd4357859a0cdc4e04325858e0c921aac35506ad0d060bf94d10965064e01b8ac7006e064c1e4834109b2355429382d1183a197c2d186730b6a34f438e8d2f1a1211cc29c888b22820d1ca50839a8a4f18142da8d3d0e3a34bc27b8c811266329a26cc341006e168c26c44138bfe18146a58a490825136632d86d1110a1cac46888cf111e220426c827b0c0a54ba1a0c037032609861e490f0819f19bc067420b8e0607dc1db918d0bcd064e01b8193198e329c2d18d3d02fe0e6c437918f1221064e01b819307960d044ca865b0da2082c65c8cbd28de0982105c5a321e2082a259c72b1192458c0bf858f0b1a18e435787308417196c368872b119242f4468888f119e09ec37584d92baa23ca0c9c0370682064c65c8cc5197a196c49c826083272654368865b0e5623248b190bd0326082c1668c992d5e168c25944d98cb61b443758d2b28de341213dcc99192a14e46514267988614e46254193841605fc0c98731188618e4a40420b988e476c64e4193848a476c398817f1939062633c8673189500de0c4803716ba2cf42938460831322f401bc037031216fc2c9972e831316fc24280371a62064c2e58d3f0312307c16895db18a208f416e8d5b074219a46ac8e370cf220bc49c804311a21f743f1889304ce4b44b7387bf08a21364420883d0f8a46ccac9827b0c1254fa0c4c0371a62064c2df85cb031606240be8d3f1ab6307c1d0866914a23564417820b11a223246e3889322c6520431786990bfe26d43048d508b9700dc6ad8c1f0cd216fc6988193190634fc27b92591192458cb578d0b0bc6172c6ac45e38c6a32a438185e28b97356c60f866924b223443ee83a11b8e47e49688d5103aa429c2cb43ef866e0e4436b83ee8b7f00dc0c98d590b96307c33e8395056616fc3b2867d183e320c6ac82b319520cbc1a290092bfa3b322dfc2d1074657ecb5a85be8b9700dc69f8cef1a62356c6ac865d256e4a8a2dfc2bb1d790efe239910d2d5d0e6e6978d3d2e26342215cc4f72d5e472c669429b865e4822067c4170dd25772046d67b183500de0c980cf006e0e8c373808d015b1d94909408d832600dc06783a32bf62a9415d8bf1011a0e5475e82b9015a1bec61c83bb213a402c196819b036a335a01bc0370535034619d86d72bc500de0c983bf019e31fc60d839b006e19c406895f50ed2120e23c89bc81a3306c69d86fb0e8223743fb9717194a0ee450b92fb151e05041e280d0806f34ec27b86fb19d649f423887d72bb218c4afa8769006e586a1dfc6fb0cea0efc2418bdf18f21d041ca82b311be22bcaec87dd0c7259a2241c675226a23743f684832b1a005464b4483980e3ca45f443bf8cea1bec06783bf18f21d0427b88db2282472c2c98c6e877f033c2c98675011a563464996d11b463042067c597019e34b46978c0d074220bc46490910b063262067c6fb019e355c60d8669074234ec27b927d2e19033e0c980cf05a222141df95db02fa36221dfc675110a0efc65382cf18390efe37d916b1b65033e067829b9a5a31dc606958d1931033e48f81930536033c2cc8675078a2e1438d83bf194e320469e874109ee236c36f91411a9e1ba420b90a72436172c2df94852e0a2e740be96131a110efe33a87410fca2ad214dcb85123e1c6c3b483bf0536120c6538c81189e34f460e848107860aa427b865f11b634cc36f85ff2436353a241c7690e8d0a6e14d8d56877f1da437d891f011a0efc69e8d3b18f2311c67184831b15033e6ab8d3b019e32921dfd16b18ad064e1df8193002a32da3ecd67b0fb2428a199c65d06650efe0c983bf199232e437d8cc50cea1d0446d91410b2636720c9c69506fe000c64e8c992936064a375cd251a7214e467f45f59932310c8bf8d2a896730ec8ed8c94877f12cc34a429ba2d634ea105cd5b1d4a342a039c3bf000e2d641df8c670792001c15093d90bea5c1416185a3194a4f3c19b829b0412082c347807285370f2434392690dd6161c88b8179280e0a6a2fac3bf000e34b469d84f70dea15940be85a31a0e11cc2c8886910a6220429f84230852354c34387050bea) (ReplayFast.packedGroup 6 0x3b2c2458f9c951f0f4474b4a5583820642505d2451d2d281e6e28a0b140d294622e84e4949329240ce81a71e412926a9d8f36944f3bc40cd8e8e93b72e7c5dc49c38022001a470c9c113f12106773819b1f711ae642081a9033a3ac2130c6b904c122be040802e907b42d45e48b9313862ec240bc1ab0bc51fbe5b98b7d00062dc20d5c619035507360e6912303d51f9621a8ac08bc72e2c5e48003172500d65d1818b0069149e37894430e25134e39081250e7252cc36641c1868a0702251d4790f0510e6345843887df20f43f2427b8c3636420e0c4a30e62167c2d087ef102e07040be8527115e23820e0c7ef03821cc42d0859f0946178cafe89530b2623843df84d307de09ec30b481783821fbc40b81b5074a1f5c6cc48178bf6178a35cc19d03523ad22fdc3a50fae254c6e244a389461fbc74b81b50bc715f42e8c1c329b915f67d0819b1d99128e3f78e9d0fde07044a98e9507ce47ba1c8c0ef0ba107061d687310b42167c0e087ef144e238415885970b32530407c84a1092a128c27f8817214e0e4439292850caa57fc35c947914ba276c2be8deb1f7e17ec34985e3115d289e0e085270e6216841c848e1a3de4df420f43918e62167c3f783a7072107063f78e9d03810e461c888e1207907063f787310b42364439883790fde167c4708fa103363b340e096b90fde41347d087310a6e524c7bf934920a228d452a4a21a5260ac240bd4452e823212158c8170561285e694819b1479281e0ce8f2a931342347c68f1b131242124e7c4170dd214d24e6c9bd205927062d78f611f6d10367c48f871dda10347c549bda04e3c1c8128c7d1f2d26d67b3819b1d4d2656222844b20e125f67db819b1dc902ce6d28dab1d2a02cc4fc49538b96164c09e49418be25d2a09ec13f027a01e4adf493987ce402a457c6170de222ba48fc65304a630d2479c19d03523aaa470c3ef0c2e134c1018c608327064c6478c2f2d4a30ca41ec1a71079236627f8562909f1c9442748bd9e7e069476047bf86761efa457c3ef0c2e0ccc269488d8ce2575a445c0f7111922164458885210e113483948a78be21c2a445c44f111521064208fa6911b12dc3ec488b8892114483c48858896114c83a487d8fa22f8a42ecddb033635da420c19b1da520f60ce8f22905f20bc0ce81a91d5d20be768819b1f491fbe3f7876483270ed40c947478b5e29521c8c3910e8d1fbe2d087308fcb3e640cc8f448fb3115c27547d786fe2f723dfc33718b1196607c86588ed305ec2c0474786fe0e646344731838601ca395c67109051ca64fc95d71a051bae82f90888dbf13446054699a6ba237233fc6052c1244c4796467d89a21ca2339d15d10ba22e431496648c6b50b48ae42a98552010a318c67722290f6e37886d107b5099e1338cbe8c57394c39b8e848beb0eb480b45e79892351c8af8c148573575c15c45e382fa59d22e5c0bd2d6602fa2dfc02b0052033c09e453980fa02e2293c2bb0c362502274c19d03523aa226cc3bb185912b61538c0e88430d1474b441b8c0a0cdc1db85be877f0cdc1df4413872a0b3a1fdc6fd2e3d0fd619b903c87df0cec19b8c5c877f0edc1f4439b8cd230521aac6d108410d261db867f21450cce274930c863f19a449c42b9817a02fca03802900f22d32140c275289109ee8ee914911c25bb20c4c6810311099e0018c9e831305fc239818884c33b5c0cd8fa8847b4c444d8420b855a19743028d3283270eec61440d189e203420c4c37f26b651846da407582fe18ac1da807511b2441c1aa40d18e3e0b24370935e811b45244699318806f00dc2d18073167a00dc0688b2516b219dc0c4808d16ae14e4302888d114244ec550408d96921a1c382808d08c106265ac8b2516b609845ab85390da2222c3b888852e1103460398b59063e2c12046c5932d5e149c58b4073806e168c00a803703260e6c1e48073011a55cc8c980d10d1e09348a7931b0d7a06cc88b82a30c36433c11390c104120b0c019807d0e1644840c48d1d1a3631d4603887d1a3106262c9841b139d034600a8aa50416164c6888d1d1a3654c463a86f503120342105c20b1a5a34ec6268d071aa6306c675871d0cfe5abc2da823d2a8221aa105c4e305762a940c4942504ce38ac713902d04f6289c51086f5047a0efc15c408d806e064c1cd820b011a1cdc34783c92d3e59d40d98281222d082e046801509b2023401b819304160e6a13dc1890e3a34ac67d8c4304f6303215ccc031a0a31c432f80d084f711cc2da913c84cf349469d8d390dea18141a4420b87921cd439b859306e2521c2e5820b21da2a941298267189a354c6758ca518360edc33f87d884cf0624a1284130d32228444f88a7111a450485685f52d5e179a105c3ef29ba099c6268d071aa6329463f82c70415099e1e485cb057221ac447889304f60ccc29c82672daa33a21f7cd2d1a56326462191d518ed0cce61d8d0523aa31c2046c03703260e6c34383e1011a0ccc39a87370b2a12b4b4f4333806e064c1cd808d07c21a1c2de80730a76100c1e487350e6e164c4c394872cea0fec0c581b307ea445c4e7861b026d023601b819307360f241f787050d0e00540468d111a3a33dc64b8c41076e5abc435889b180d02361f7808d1a5a310c1568c99076e33ec2c984e319c2133415d9018811b1c1434385930572)))) (q (q (ReplayFast.packedGroup 6 0x6ae2ca8379014e046400083a30b521cec1b386370dce0be41b7830705fe14dc29892f728f616ac23e86ef094e10341aa83d10b56361c50b84bb094e06ac41e440d946e10321b3c1190e76029c3c19407024a02f4afe80bf2d0200ac014807900f616ac9a381512206130405941198386046214bc49b2796555432a8297083d0a063c181250ca104f62af855712ad04662cc800107520b442d480a706f204641838f35177a2eec5c490a710ce5b8208cc0010dce1e0c25081191e69029e000817d027a0bfc17c8281014e06d42d08367074610742c9885d273510762ca92f70dde070c206c54f17961dec34a847125190d9e0538281000204f417f82f9036a167c0d781b30dce155487b8307149e16642cb8ac10876120c6db81c306cd0fbe7b4821b08190d9e853850b090a353430c89892115029e140813d00020bfc0538707253a06448a782bb1d2d029e0008f110ba20ea409e8113014e000417c86e705021554298932d0b324cac2d5888527fa131a140c13d0226000417c86e706ce0fbc2cb83a30502127a1f7c13d06ce4e6c03c8eb700fe02040898001060e1b9c2cb83a30e760fbc2ca85a504ea514c87184b90c4210741ad45d1827a4e6c00082ff1d86217224fc73b0d9a1d54a2944839c6a3a5a1b3c73106cd10ee9be8e9686cf00047888366808301044ed43678b5204f408980a700020c1c37383a91d86464c52785991e2e4cac89f85a7214e22143aa84c7087601f404182c317ae070c2fd413d800204f41b385a10e0e06444ab83a309fe165a1b3c00106ce120c2cb436780020d9c241c3a30e6206421b3c13d00021b9c1d48ec30b321cc42d3936125621a3435e884f093e14d40f5d3d9279e174209ec001027a0e8c1b395d70b2607aa1b3c13d00020e8c3f281b51eae0d960e1854e83d7070c4bf413d8fca000437383a90b32165c16881eb0942046409e85a483d70ea400082d10b2e1664373836521ee47b4a3d84170c3207ac2ec43658fca16641d48367036a16942f382bb0906517c33790df2c6e0d922f3c5a50b2e16641d481b502fa0de400083fd21f22f645ed86f11d2e0bf485388bb0e5e23248b1909110f622642f34885893626023f2c0010dce06442d585a905a20e8c87b85990b2e11e48f6841728f6128424f861912ee17645df87e490fb06d494e467f8da219fa3ebc03f007a3bdc2d78fd68e6712ec271465193f243dc4e045cb8abe522a1f7c64b0ca2190c60b43aba50a01e4034807d0c96190c328809d0ca6000437385872af6387c1d590f686df14a4b4743558a6e18dca03947b102d09ee0bd93d9069507ae0e18d4c827b167c3984119a1ee47b2000c13d00021b2432781eb06de531408c41eb827e1cdc08c413f8ece046600081c1068a1f5c721400184f60704000813f02320d144a983ee823304fc13d8953027e1cdc08c413f800209ec09e8725075a07acb0781250e664d242e583550e9e1d2c9fd813f00f24a121aac87d0382481c5dd8b7929ba2e241aa8b7e8e670eb4000834503820fbe3eb83ee83d70eb4000876103820d143eb903d033a3e82090cd71185504660e08001068a1f5c8f740c78fae28d2000c27b027a1c940e088c5265a000406381190e661d2c9b64119911a4ab4b7e849511e5031e0e0813d04f62314000876526fa3adc9a58d9080034cb4090811914b655b4949888d0e4a501c1b3937d0e721cdc78b8da52bae3adc2c984a127f601f403d934b253657743aa862303d636ac2d585a9110a031c79784a7098214dc00087d7209123160e08767118a0d143eb887d207923ce392836b1be923163b3827b26fa04f41b084208bf717ec5dc45d59b06066c6f3427b84f607041a287d70baa5c742be441fa3e2107c2be47e5978e2f245c086f12e5904fe09f8533245913a627495f88faf0cec19b8b828bab23cc76345638dee1bc45c7441f936a289c0718f9103363ae206cc4bb01b109ee09e827b0d92193c32286bb0546107cb4f836f05760d143a9949c883f0d84b8e875a854716ec2de86190eca3774744427b827a1c940e082a304f61ccc39a87650e961d3c2ea427b883e0ac486090dd04f50a8e3b385970b32107c0e0813d0fae0ac4a49811321824374a4185310a464cac9c8807f05462314346919927f90a8e1b786bf0b5616a43f285631482130415182bb1b211f5e2cb841f038204f439283690562044c86085330a46029c99586cd0eae1f5c1e9441f838204f41b083ad0e6e107c2d585a70e0e453c4fd441f827a0eb439b8361083e1a444fdc2bb0841107e1d6873b027a070439b884f014e044c20f45d1a7b20a841618e96883f0d142e8841e930312c425c884e90bb186c74b47d78e4a16a42d5855512ee1a445d784c68bf72dfc5dd8b7913022ed2171d2b1098d04f60e08a550fae0e945b883a514aa0b8c42e87210bf6164c338813d140e1d943a7809d0cb22b1c05c45fb90ba1c841718a550bf61d9439a874f2d0121761d287d714aa07043b38b4d1f510b8e1d287d714aa21743d18b7305c609843998ab485c729541d28b730f464d2435c87d710ba164c372853116921d941a2874b245a27ec41785af05c52dce3b3826096930e945a44b719bb22d360e18a36947b28f47db4b4994aa0982582c45727b52b1e9a58db8956b59443a5876495471d5c74b42e3838228dc1718b9b1d56) (ReplayFast.packedGroup 6 0x1b24006828d2a1d043670e81ab00b201542dd85bd123224ac086892e8233014c02c8a53035616ec2de892b125e046448941278ece082208cc6031b3d04363018cf2816b005401b8ba4800b02d4a6382b90d92001408c973b024a5d6418694cb1cb237f4719810d1b01001600280b50572049c1aa825f2e76531c364830d2eae4aa41b2811912a60a443278aad266e57fc2858a7106be096212fc119016a531c09394e519e238c2093c005016a0ae436486b5293e0eaa08cc001016a0ae436485bb0b821ad496583ab0619001605a94c705720464002973b172e0494bac8da929962a4472c8dfd04be360202fc0fd07c9001615c80b50232531c00283ff0b7616f402f973b172e049c65583d11b520bc456b8ad915b62b3430186f329ae5d3c10d8258824f2e5cb9d81190c9e1b249be95fd06ea164c230836f04fe0a8202fc2b9016a531c2dd85c1259600141ff91cd02321b242dd85bd0626049c6d488fb15ae2b7c56c8adb0c064e1c02f82f11b7a37f41888e3e824f09fc16941198d9216ec2e0800125960c4a05ac2b9298e02d41b381190f0e049c39b8e86824f1d9c7434119801a531c1f782b9016a5cec00694c70c9e04640938cf11d35049e09382fc87cb118c3a440b58572531c1f2873701690f9615c94c70ece02d215cc3e5298e103431f86b50e7a531415c440d801a0fbe39b94e48233525408c43e584120f9467882b88413531c10443e5801a16ec2de861907c9082610494e487cb1d9ca7242b9aa560ae470d40b5816a539212cc0051cf209646c043d1ae761b2435a83ab84664d421b7c6c9062636a45658ad104922b221b3c23326ad0d961b28223042e38021b2ce3f042a383a1afc00507fe16ec1f1838f294a28121aac6c92ed24d22188c21b1bc50bf600283ff0b7637fc5b042f182ca0bc217bc10102a90bc60b58dac85a7359c2cb42b9aa560f9472342a38b4e0f242d242a19caa193c364837506262ab214bc1bb28c50a4600283ff0c9a18fc25285bb1aea37c458c8acd03b22a5a146c2db2bfe47a2097c513025d0a0634888c684d701bc03484ec84b7008c0358138801b096cb1b800104b60bfc17e800d041216ec2de861905461aec32286c70d921cdc3ad887d1aba0494736826b0b4201cc9a7924709a509ae00283ff0b7637fc5e0425b8002003410482a30d761914364825b2e76186c18887370eb621f42ea80f92bfa164c6ca425b801a082439b949c84131d9c6ee9444835701bc9a04119800a0ffc326863f1c7902d66df8199034a379c9be8d82816706bc0c840a79c2a3ab410240419db63f4c12d901e801b0034390919e801b0034000804107461d9a020d23b001b000437380a70082003402981bd280e0a842d0878305f2155405983a3280e0d9408c40b38752165c74d9705026614c448f400d8082029c00086e7001a06ec0598ec9027a157c2ab85a10d9a0be417881ab016a25fa0d5c3a90b261e0cafe8e968167010400680a700e602cca1b8db1016b1e0c09288e08167003405380b30b26522c3c180bd017e00a403c8154816701040dd8055014e000437383a91d3602cc4d7948b0f06128c29283aa816701040dd80a70572522c3c1400d8082029c00086e7037e003428f82a10a6e168405a820904d60e8c33881250942125405982ff05f20c1c1b78555079e25fc0cf8a3d0fae28d46d281ab02d622241f789950ede04243d380c8816702d4000826b024a0e8c1048041054216840538281001a02d4000826b024a19c41d1820900820a842d080a7037e1b9c87b854925364aec16982f10bfa440c1e7828d016509ae2cb8209816a0104150859f0b42003405381bf0002164c1d4835f078a1db434993fa83573c6483d908918fa420a05ac0410542167c2d0800d014e06fc00086e70f060bfc17c836f12fa02d42cb83a30ce225fc1e78a1709220a4414b40b580021b9c053878305f20dbc17f857d12fa0a84183800d28f6429c1aa400d814e01040df8001001a16843ab81ab016a1652006c0a7008206fc00086e7054214dc2cf859905ee0bfc17c830721ee155413580bd2bfa02fca5189c7005601f403d947b0412003439d8531137a11f430f81c307ce3534829426b860e0bfc2be826b12fa1cec2ca87090a6211f41aac6190e1a210217bc3a30f061cec05e95fd017e528cb40802d005601f403d934722060f3c21c80b285431cc40204291833e0a4420f41ab808201cc0538783017e528c15089c10e5102d637382f90a461b32020c0b50082164c0e18f34814350049e987e680830284053800103561674383826b29460bdc02089f885ef0be497b89c684d71e0c17c92f70b2906ae05a80a10356169c346873b2d0106ae00080a1014e1b9c3c182ff05f20dbc2be897d10e2148c366875707ba04667d5819b1db502d605a800105fe028405383a905a23e7c15d8a4f1546255a05ac0a1014e0ea400082d11f3e0aec74a8b6f16f5028600086e702320e8c2d481ab0ce216ac23c80b505fe0be42aa826b01422a3a135c4790b260f442b187ef0fe6178c33a88990cbe237c449826b273e2e1c15d8b6f203d09ae264826b0d3502d608c80010356164c2d483a3014e1b9c3c18125016a157cabc828191c225fa05ac119000206ac2d580a70f06501c2d48125016a128425385930ce214dc1d186e71e6a0a0417b847d102d)) (q (ReplayFast.packedGroup 6 0x40bc2a487691e4a0e3c2c985f48fb7057c0b681651ef640bc4ba8f428faf011c04193dc88a740c4228844d205a52ac8124047a01208bc7e2803d00f6020c03f89a51fca013c11b90311d8a011c3bd81bb036a06f47bd8f971e0e1f5c2288453089a111c816902f204a42c481347d781ce083c03d80830ede14ac26e91b3205a1214ac984a709c91e5e76283fd23e206a4ab590168ef7057c0b681650ef63dea023cec5045e3f1401e807b010601fc4d28fe5039208dc107901f008e3c1c3cb81b91ef51e5e107807b010601fc4d28237045e3f147f281c9007a3b1480f80471e0e039c818815f02d240bcaa187ad0d2a1e1e0d98f9682d3057c80f8ec501ce08dc818807b010601fc4d28fe5045e083c0b48f4307fa35ba0b4cfc5007a013c3c69025089a45cc3bc87ad0f861a549d88f972ad605a23bdd02f2a3a3d0a3adc1b91e0d011e0738fe5009e40c404482772ac21e4c3e7940d03f60c842ee86491ef6011c817816d1809154e25d882c8a8f154c2a3813a8eaf088c06d4755a6523c1a398c4b524d91ca60bd93f28e1f087410b8fc51afe3f92379c44f088611248179027204a130c2a4926c8d9b03bc07380e1205a3b14a478f068d93057c0b28f7b0c6e3d0a363d4071e0d1b1611b899a8d7705fca5e46b5872a0e3c3e88ade898b1a3c3ad40d18122040c3dd87bd23661e9c3d9879d1d2222c40c2800f011e1c0c06841a3834613144fa469582120c840a140b18112012c07380390162156231fc0a5031d164677e831d1dd9121e243826089a7089c31f448789a657f21fdc4630b110eae27f86e508f90a4650d8487196e0a4469083ab174a2cc41e481c10d2a01ca1e1c38f2b0e478431343ab980e347c1cb86b518820a9c45288d5215a0efc64b4291974a0eac2438cb705a21b9c5d286b518821a0c50d803707f6347c64b83a30dfa0f0c8938d1711b6450414889bb0e1205f449e843b1c2a13bc8a8859108e633da148c6b51882325c1e186830dfa449c46f87e31a360a4460343fb980e1ad462083fb192d1ad635a8b3103822e9235ac597090e32dc20186e7074602b42ca4487890e5ba469044878d262e9212fc48704bd1a5638389b68d27168401b43ab83822cc20c4c59f0b420d3cb52877b0d2a32540c4861c84730acc11c8c011af6168c15982ad179e35ec349817d0d6a2fac1d583b117cd1ad6b3981c1152d1a4e15982ad179e08e46008d7b0b4218d41e5868f054a1a4c5f5911721f22fe40608bf509ee19dc239859110d620ec25784d117f51a4e1598239180235ec5f383b10b460eae1598bfb047230041568bcf1af61684003863507962fd427184d10ada41a211cc2b3152e0acc1d58beb076a0dfc5f3823902fe2fe21d5c2b307562a5c5ff839917ce0ee432743ab85662a5c34983a305662f9c1d588dd11021cfc48d964514091a4e0e08b748cb316c443c887511264504b4a9640812b1bd42bf871d0daa13c48a08847012a162c28c82c90c6622aa04ac4f12282211c2c6858b2c2e0254084965f2a31097e33a865f06fa090412f82b3253224ec1f4869b043611440b584dc8cab13245214651973a557c1168c5e8c9f1b44378925a8c9b0cbc1c986dd051e0fa431292df10190d661c690cb04825c1c1ac91492de518d658a81c319c117ae2a28ab12d4a2aba2a2cabd15621c7ca178aaf059a519c55c87030bd615b42a28ac3000e3a1455d84f709ce30f44558ab3157e22e431a45eba8ce2b0c0038abd157215b455885eb155e50bc3268abb09ee5a72326c7531cc1146627b857f0ace11bc28c46458d96148c187463f9c2a27ca30fc097203d18663cb895e8bfb16cc27b871d06f217f458583a315ba51c457a45fd89ee430c57a45fb82ea1802215c0e5095210aa2f3cb0f07622be22f2c42914d1178e37395a2855319e415445d997aa596a2eacb3715d2106c59a431386262bea2e8c65d0cd62a9a2e6c34b12b517061568a648b7b05f494845bb952e2b34ac68ae48afb21b46d045559442281a2a7cae70d8a2bf22a2cab71562092455745219682106c575413d8da2455a002c0050279073600281cc89a7001432c44c1800a30fa0cfc005033d12fe0028e5e89670014b4044a5800a1f6a251c00514bd127e0028bd0852700141494495800a27120abc00502ad120e00284be890300144bb447d800a265a230c0050a410c160028304814b0014052443d800a261a21dc00512ad0276002809c88730014abf4303800a0c0a09dc005027510c600292f6883f0014a044309800a0c2220ec00521f5103600290f687df001432a43e5800a1b321e8c17d2ce50eae5fe858317cd0dbe2408aec86cf0fb42174365871a12ca1afc8b70e1d0d561dd942a8627000c5724311800a1c8c3a68e2285fb00143918d40806b521c01a426784ce3522178c113265507c60f885e48507001407a828285a72ce47208af8817b02fcafe807b01790ae61da8ae2819754bc57440bda65202f405f82990056032a150c6750d022c9a148c3b721450a360cd938a815702ac6f6427f86f6151212fc37d13ad096601f85cc8163012c05842098e3a298a0d5c65d14b1049e0b688828233116c484410d888a10c2002c00500d601a4010806f024e04349e385870b12164c05c843d0356167cb378118821b00140348021017204340d5c00500d601a4036806f0c9e) (q (ReplayFast.packedGroup 6 0x5340ff8f7b021202440c2824500fe057c0c983af01a2038402587bb0f8246cc3d391c51e9602c434282cd046e1c0c34290090ff20c040f9803d1f8901fe0ff8f7b01a2002492f900900fe1edc3d58337016101fe068819303fe3dec0e08259029a01fc08483af012227bc0c282450012497c804868507c609dc88887e122821ffcb5791891166316a13bc00924be40240e0831d04ee22cc5644277900a4524b578aea846f02c416681b707c644448e787de80ff064c0ff8f7b038204240af83af01a20534134809101c2012ca9393550ac2335427b87930f2246cc38187ab0f6a1eec0c281c7046e3a2c1669009036e0f8c19a8fe503b601fa12cc1c103fe3dec0848193029a09a404885370b423d2c3d487b5030a0d3c1e741ff8376064e068817d018206fc0a6901f04ee3f941348009291616841029705032503460a6809102fa3d0c74a810501a23dec0ff879b0f6606140dd970e83ff3d0c0b2817d1d2a595c16e80d11ef606ec00488a31d2d03467a1810502ca00ec0be8e95029a0244070804b0182389c0a081bf075e07fc3dd87bd0f8246cc3d387b30f3a47147a580b1030a1a1438180d1059a07cc12288d70ff107fe7a1810502ca05f474a814d012203840e381c90f261edc8e28185030e07fc3d4879d27ca0c54b2b41ff829a0914342817d018205040df83af020a059401d809101c2012c7a580b10e060b34745896f0f4207cc88887f90fc20f8ca5a41f38a6e129c0f781f322e6005c21f842507d607e621b902683933d0c0b2817d1d2a1e7c3d593e52cae3d2c058850b0ace0b741978537205e5174804414d82fa03047158e2712ce1e4c3c8879f0f561ed40a681ed03923dec0df815f1e9602c41d7870303f23d0c74a93e52cae1ebc4f741f9822a40241f19017001a045480489670f2205341f19017003a22247e281c91ef61e4c3d580b1062e3d2c381817d018206fc1d7810902be1ed404880e100961fd44f78185065e13dc0edc5370f8a00f40ed877d06a615ac400902f10a6278c29f8441204904560048115046e0c0417f85e2839306ec0e48e970b96044471681152ba2155c42183e4839305344b387930f3e05f47a18e9502ca595c16e81bb27e23a5a0a6c967012203047f2814d053207fc0e4817d1d2a3d0c0b287930f3e595c3c887b5020a06141bd93e50dc2061c27987ab1c56389ca8c832303f24aca0ffc00903fe0846a7e900883ff3f94060814d0532259c3c987ab036e07260dd8f7a836f0c74058414d9fca259c3c987cf012205f4070804b036e05347e2803d042207240fd870103f217ac8f881c1033a405c17f9009024a0c740b5902d1ef61df422781fe846f05dc004834283f31e443da87930f3e05f47158e271e863a540b2810527ca595c4658185030e13cc1bd96c9076258920a6c9670f221ed43c9879f012207540a681f91e86059408293e52cae06141bd82c90dc20cbc1d883e9184a0bb20fcc1f906020c1c70c41f983f23dec18e900902ee42820fcc17121420cdc80441b79fca259c3c987cf12d63f142f5814d82fa070474a819d060e405a058c15f26b101fe70a8fc480f7118c22f84591399011e0e594968013002411b8f9680130534058849d036e3c1c070851f008e05ac0a680b102fa01fc107807b205a002401b853703f202e474a8029094205bc9c28258801340b4242820f0b5e40bc2508549204a2864224850b0a5200247a1425990be40bc810825c83f314dc070885503f106dea03814c82df1274250902d072240920a6c047065a05340de8e96829b3c1c28f8ec50162121403f8047041e01ec0b5828d029a137425384cf0fb240b2058c07f008e01ec041816f1e0e02c425a84e4816305ac0be820f00f640b40db80bf1d8a47c405841f98aba3dea0dbc449089e409477f902e82df01fc4ee902d26523b1410781b91ef61bcc295407f846e3e5c0fc9027008e0cb4107807f00f6020c18c8ec523e205bc7838259205a110c29581b71ef50966041807b03f213b20b7c0e7007205ac12c816f2059096622180b082df014427284a726aa1e4c3be816f04b10c660fc886484b311048178601204908de0da8047065a3a5a0ffd51d205d06de0db8e9683f307e47628485204e0144023820f00fe020c0b580e703fe40b424b90250882245c26e850b1f2e4e6c2c4936e83ff409c028844309ba4fb47cb91b303fe564c50f41ff836626620fcc485204e0144023832d041e1274250902d204a112401f816b01de07e411b876f1f8a129c4cc87cb04620894a788fe50c9209a40de81b91d3207fa0fcd02707da00fc2248051008e083c03f807b010605ac07787990ede206c3e59677206228b47f281c9046e129c4cc94f104d207e211bc051089200fc107876f104a245c03f80830a2a57dc12c96de83f3011c107952d03f23dec18c81b7203d011e03f807b010640244d2822f046e3f947e290310392011c22987d7205a156481385f5090a12848128eb307da102441088190fa620949fb955704d2129ca7889988beb40b411b8453045e3f1403d808300fe26947f2820f00f64e547cb877b01de00f4027876f236643643aa4559808e01ec05f9009045e08dc02390310ab21284b784559a01208dc0238453045e3f1401e807b010601fc4d28fe5009e1f5c81680ef041e1f6c3bc87c32a7e0b740e085590b5e) (ReplayFast.packedGroup 6 0x40948189027007e2ecc3c990d90d8d023602d9009009a0074002902f00121b249e38f4300762a0ca0393dd1e0e40b404680b108de15843d68339099e45ca046c03b003a00cc28580090d920cbc19a9657014e1e8200ec0330a16001481780091d8a02340bc86371ef600748048589000a40bc21f846308ce40b450e9030803b0024002902f0066142c04686371ef604247628d79202e0074ae7408d81663b140be8005205e00243648f43020a04547bd80d1023610fc231902d1ba614ac3c487ab011a050a08dc005205e05ec27c803281a304547bd8f4301663b1402d80330a1605f4002902f201203446e995b9205a121494d955281a31e2406887ab01610456019850b020f0014a1b902e81673b14002902f016617ec7bd40b3800a40bc22f83ff0066142c00486c9278e14042c48f430a6e05ec14f80b281a31e243cf832f12dd02ce084808b028a4dfc4c587a909e61b848d687b50a2e542c0c28383108900ce019805b81ce03840594033800a40bc01980090a520a440e18a7c803b00743d4403382fa3a547a1810521fe4f943cd91b30f4e1ecc3d0878b007600cc816807f00b6022c04880b38d8e3b1202dc005205e0024364805b1e0e169c2619027029e023405888951ef502361078335279e402203fc005205e14dc2a68d6b1ef5016e002902f001243648e29027094e385a019c005205e389c26484630b62154c43c88751e0e45043ff8091238a259c0c28187094e466c1d9897b27b61abc3ef93b31d8900768d687b500b50016b16801d202e00640048a8311de339c53e856d0aea29fc0198f431ad63dec366807f1f2e02cc0d6800520120b94539407f9b8256a46c840338012006453f84ff150616bc816801d19ce405c31b85331ef600cc0848f4b0f5246b43da805b1d8a4f749a78d9080b7039c0d14033875e00247cb929305e206447628f0705fa2a04546947d0ac64a3425384712715007600c80090d920074762803901ce00cc54188ef0c6e15b42ba8f7b00b605247a58f972ad621f474c405b80121b243d69173041e0cfc9ab900880673d0cb1683790032002454188ef14fa15b42ba8a7f09fe35ac7bd855f00662f4c9f281071f2e064425f8a810dca16340468a8a8067007476280e7007200243648e2d0f4245cc107833f2012055c0b986e70699007600c8009150616bc092902c8033006476281a900fd006600c80d11f2d00660048a5b022900260198f070f0e00cc7838141205a03dc0a68ec501ce00e400487b5235a0064817805b1ef6057c02681090116066c2fb8185090a277481384452a921eb48b981bd09762ea4673901f2b6a11741d89031204a059c08d82171e863f1400e8fe48283053400491ad003240bc02d8f7b00663c1c0a08f971ba61d1c29b853d2a6e409a0a6c019205e05bc81685af029905be0198f0702de0064817805b1ef614f4813849d13b905360a6816f80663c1c9948019205e016c7bd81411f2e1d1c24e902c828300cc50f400980663c1ca0381411d8a039c3d487bd00b63dec0af80331e0e00243cb81c7036606f47cb901f19ce02c404583b126ae26fc0e487b6803300cc78381bd00b63dec0d98f970212057c00c87a902863a6400493ce803300cc783940702de46b40198f07003240b40d9878d1ba505be3da879d235a016c7bd80331e0e006481681b31f2e04242b28f431d2a4f944b786e105ba05bc762808b11ce24048cb818682df00cc78381bd203e0f74804817b0012538c6d3401980663c1c004801902f6050674b8033037a3c1a02dc75b006700cc7cb816f2b063d0c02d81410a6e55f40da8f7b1162262c3d482dd0f3a023c2858a0a828305bc0198f97028237e47bd414180663e5c0b781b50a0200cc7cb816f2b063d0c0a0805b0012142c06a93cf1d310676ac987930f3e0e9416e800e82df00cc7cb81b519ce00cc7cb816f205a4a4c76281b5203e06bc7bd805b1d2e55ac7a185c50a164dbc0c9c4970b2905be817805b01c216bc2278127029b14dc01b405b80663e5c02d81af1ef5016e0198f9700b640bcac181159e86069c03f405b80663e5c02d90090f2e4a4c816815f03821b9c00485af089e01cc29b825d10b21e9c4588f43214a55ac535935080b7057c0e080331f2e0384025811500b6560c817814d205a4a4c76281a9202e0c1c7e2888902de1eb40a481c30a6e01ca0b7d3bd2a6611148128d13204d05360af85af089e01cc29b8149237a097202dc0331f2e0454196815f03820b747a183fd0076546494987a90f5a40b43ce87951e4e142c053805b0241029e025814f02de14bc813959f2049016e0198f9707fa4a4c81681c10dce03040048e2d014e0db4134868b00b6409c0da85f30ab6445c2524115865a05040da8e98806700cc068c19d00ff003480b403380fe07fc7bd80d1029a09a404880e1001204543db87b90f561e547a580b1238a0844253853700120cb418e8d911fca0c1c1028fc500664ef421f842503f1045603f82dd03fe3dec084815f03260ebc068809101c2012c4f7818503e6071c11b952726aa158438184f70f260b3408a90091b220f8c19a830703b63f1211bc1ff1ef6057c07081f3038e0424048818501a20024108814d0d0a01fc37381ff1ef6064c1d780d101c238b419682371b221eb417c83071f8a4ef4267902d0aea40bc2068df283e7))))) (q (q (q (ReplayFast.packedGroup 6 0x224c3ff90ad0bfe02ac1eb834b0dce074449f806b0046009403682e1061a04e40f2866d0a62174a0f9c1db0ea601b4035834b03c601a41618d9083c723dc48288f103c624340ed91d310061f8c0f983e1079624bc1a485ea83e723c471281e383b6074449f806b00d201b403783c9078a0e8c4a285eb11ee47ec47c41db83b6008c01081952be223c20edc8f12be205f448e81db128a1bc40f183331225078e02b86cf0b3e17aca9a891883b70f842d085a3125e248c48c89130dfe15b42f241d191e2074449b872703b617ac3af801a83b7076c486891d126e196c0e8894500ae1b3c8a2891283b724dc0e889450cea27f447b41d1926e1b441f0892f0c0a5cfc47b401b80d201b413482ad00350726935872e835b19dca7041a98bd62a14ae08a88834f1bdc44b41a385762f6c002419d854e2a9a0b7c4ad188905a615685ea82cf2a74b138b0082c3070457a41538aca225a0a6c6db25d2233c424933310a615fc0e1846e829319bcaf6414787420aa20a0c67708da1334257411b90d6237c353858a81b70b3c56440a78b26029c06d8a771b2e02cc5448a791502167453d867714de0acc12081aa81b7070c05940c785ae033c4d3892b11ee23f42878936814f029c27f8707087616742c980c72c1e138c15d8001068a39d454440c789fe029c383843b07561cdc1ae931b05761cdc21040a78e4216ac05382d905ae031c39b835d0e76036c24086c108fd036e168800106c6120c1ae82d71e16446c1de85eb0576187a063c0a705ae0b6416886bf0b565ccc0638689086a45449798f0b11d20804b06847f052a036c3118465273d031e05382d100020b5c16c86bf0b565b9437880c70bd6036c3a2811b11ba2b6c5648ad91102516a08dc0db2dca1bc43a288dd11022a245af96ce81b713fc372866d2bba460c2928e0508fd031e2c9826907a60dcc32196fe814f16ac27f86e50e420f94206870925221c8439b83a30e7600341a28015018e12e4258848107de0f4c0e883bd0bd63fd453a81f7150d005605380b30b422d7437880db002a0a442c98b1716ba2bbc30e83b91542046cab9876d078a2d645ab820b0bd5046e57783370772187456b834523f6372c82241158d2602ca083c3451a19036e0598e51006d03461d1933c81672ee45418963171202cc79a8001001a1b9c06882d12d3e2dfc156841b176e43544d790ed0ea6034e15d800481a32a0c00680b317122e440c88a3707620dfc7d487531f4502ce5c48bb9177a2a0c2098b78815719d41da825f2275029e01b8a82813f04442a38154811f2f64002407f983204b2019c0331e1a01ee035806d069500ce02b80551dda164403d803300fe3bac0a387a90f3a003c04681a51d1d02360358069011901fe034807f00d60236037806d2ea901fe02c8f151d1e096c03f803900f6015c02a85911dfa085477681610a3e02ac8b987ad029101fe22084451e2614b478c4033804a01b416e803303c63bd2019c2dd006501ee02a8eed00b23c5429e8f190a6e505a019c06b004626e200dc2c100090066180955e800b01fc004800500323cd2002c033205a01ec03f8005205e1ca48188451020e3dec00e8f972b063d0c047801b1d8a039c01c80090d9216a42d585370a92129c458902707e21eb478380db0e1e339a00cc07f020e3dec002902f003a3e5cac18f43011e405c019902d00363b1400c80090d92027c26a80070a6e023204fc07b00fe001481787292062041c7bd801d1f2e560c7a1808f202e00640048e2b1c4e2eac5d884f325c621a404f85370a92262c813966d05d60b7c5e285df1159027e0028501205d01fe002902f003a3e5cac18f43006640b400d8ec501ce0064004850b0a4a4094224848b051620fc03f85a70b52129c00384da811f01ec00d8019003a3e5c002902f00120de404f957d03223dec0b4808f1512270c185408f82f655cc1a1407b80f6023c74c8d91013f007443e8f96811f402403d8f7b000a40bc00e8f972b063d0c00c846f05ca405c43e8e96806700747cb8005205e002401993c91ef50236081814513161ea41c7974c8067001481780331b22118c00c801d1f2e560c7a1805b82f635ba019c005205e00747cb95831e86118c00c8d6f00b60064004801d1f2e29e424d8005205e118c00d8ec51c5a01e40bd8e9706c200cc783809f105a12f414980d280b70014817848500b6191c783407b801200747cb8005279240ba02dc01d1f2e0014817805b2afa3dea02dc01b1d8a02242428005205e00747cb95831e86039c00c80090d92040c02d807b0a6e05143d68795238a129c94d966e80f7118c2c0876913a6129c6c88e9706c2067202dc01b1d8a0224002902f003a3e5cac18f430992039c00c8e2b1c4e142c2928153011e28e4812879b0cd612248d991c512be443cb554033879a0fda00dd4071e0e00747cb8005205e4a4c816801b0012129c70b8998803700747cb9293205a00148178009227e559481284492afa3decac18f4301c2006c29b854907e2409a00ec005205e05f400e91f11d2a4e149e380290a710076019850b02fa001481780090d92007402d817b020e3dec08485010b121804a74853708c64094813807b028a40b41f6937b0f5a129c414959680b700cc285805b020e3dea02dd009003a016c002902f00121b24026808d08c6117c2338459205a) (ReplayFast.packedGroup 6 0x6068fe923f213500d65378035162229da01ac035069e060453986e707ae100c86a85eb14ea106c54341818566197c01a87230dae0e3c2878a850dc619b453a963518aa2a1c40788a121aa0efc0d682d705b217ac53d824d00a900d601a868f030100d654085eb006a29f427f8a7f09ce164c53c403589de58b4123865914f639dc3468671006906063918a81030229f4b5382470ce229ec23c84811861060627f8a7f09ce29e433892b107de092c1278026806b02cc13484ef006a29fc540824714f6167454681a925d61bc434c403583021bd427786b7117e00d42868a848303224c0c091a91509060615686791126505453c87dd0dea1af436184ef11de4d7443488770dbe29ec23c83ef18160714540823b09ae22a4a5e86292c225a64543861104f213741ec95e914dd00d642588bf13a1000e001803480bf000c02f4147800608f209fc00319b104e60019602826f000c71d40978006272a046c00318690216001840e80f7000c24a40778006264a037c0030ff901b600191c080d7000c208406980061d22030c0031361016600189ae80af000c8bb4055800626b2029c0031355012600185048067000c23d402780060afa012c00321e9008e001808480431c8c38384310b2d0076283863e80370dfc1ab40038066000c2d1806b036a018402a801b004600840128027003a0124b434003800601ac03083ce800700cc0358003003601a402c805700a601b41e585a505860a02035c061037e00ca030c06d00d2018415e805503f20012030c0330006015c0f186cf0b4901563b2874b006607440e080030416006c035806900460084013805300aa01b40378c6305b6078c21d850901720af40fc85230a3a22f42d78df680670744001820b12da25640198077000e1d4c006807b0ada32b2019c0030b520744001820b07c225a4019808d12a900ce0e88003003600cc02c80530c821a340f9800d2df900ce0e88003041601dc1f0806112d202344aa868d00650236001895912da006c02c851080ef000c2d440618e9e00ce001801b03e61662001c01b03a201ac034805900460084029805500da01bc001803307c23634030819518c625b44b4895d12a218140bf8c6b03010186035806900da01bc0198d8d07c214dc0f185a10036015c011802100a601544b680b312d2063c4a4894d0c0a07dc7fc8f711df63e3c268952680671d94001c1d1001a01dc030808d0b3e0744035806900da01bc04b803300060b6c503403380a60744019801b00b2299c4f68a0f071a4184254905c812f01dc03081db0119000e03b8061011a025c2d08002812f01ac0118139270a13fc00d805900ee0184046859f03a201540cb8ac1240e0e3404b867f1611023600d81d1004600844b880b3031a25441c68a07270a481a030c077026e1b9c035806900b2015c011805500da01bc39282d1027e04e403084ff0c4211f4046896d12e225a44a689730cb61b4426f885106424562046c2d100d6008c09c801b011a166429886a52bfd04fe03b813700d601b42e64137827e074203bc1d100d20084012806d00de1acc0c19213219218f405d862303ca23a40a3813700ee35a40e08bbf12d904de01080690d66484c05d82110036014c02c81830c8201ac0118139026e148cab982d108fa51f2108c1d100d6008c3d19325026d051e01081d100d21acc90980bb04c201ac034806d00de0b6a04bc023004200940138a132d0e0f6c50a401b828e006c04b81bf80d601a4029805500da01bc16d81be812f074400d8097038228240a3806900de168c275414780420744011818f012e01ac135800d0422164c09c409780d601a4036806f012e051c4b682db04b1051e04b8147004600840ca8259803657c20a3c06900de13ac04b8147003613240e8806b00ae014c036897112e6254432d8675071a0ba402197111291051e0e885a30b3a25b44b8895112ba256432d86bb220e506204bc06900de13ac26481d1012e078c2d1896d12e225240a38946812f01a400d805700a601b43b182c30532001404b89791351006e00d91e9036a006e01081d12b96096400d8cf10752098212cc06b00d2008c03782590272164c27642598422074401095cb0e6e1e0a11bc17f06b108460e887a3093a53da00dc1d100d20084036801b042207041e282c1017207e427483a30ec60012108c01b075e01ac034806d00de25cc4b686750992368446f88932302251a00dc3c903c61d4c4b6801b1291082e03980b28007000c53642018cea3832091c1230b61000e4ec800313e107fe85d874083f325e44c782a7135107d637d926e83c70f1c10041978e0e078a0c1c6b30e7906062ce85a112a9012602980550b4606fc1e58210803b0f8400e8a6113da25b42d083cb041628ca00ec05903fe07e41f080490046008411b84d121020074472896912a210a42138959032e25747da894d030606040fa8f4a803b01648408053006601a403681b50b420f2c7da8007058200744cf9088846f02cc00d83cb1341084600d899c841726a43ba89d484031b041e0843c83ff014c019805900aa56547c441f980a600cc02c80571fee12a47fd41f380b2014c17185a683c713fc70241db8312279a085c743113a042a0e8c90503e6251437e88f703c6076c1d7806b009201b449b85830566197cac688df11b6238c69988fd0fba)) (q (ReplayFast.packedGroup 6 0x2f63c088b71401024e049823f2d6102ae00b95128137140c16c83e480830cdc19d8ac88013006c02080090136070496397032649026e004967501360f245b58ac5055a0aec1218aab15f22b84197838f2b91026e0049675158a164c9638373057608ec00a809b17b62dac5a98b1d018225940d5409b802a026c15d8ac50b46168427183450156288c0b4800720523afc80880db04c62eb2055cadd154e55d457a4009874607040048b4f16d60f2409f97050746070457a8aa715ba1b5c37b80ab0cda16845b085fd168502ae1d181c115ba1b9457a832f0b462c9c2398aa706f21c8400a80ab16ca50745b08e63019e31541ff8b1b10661744265848c8157070457a86f715ba0cbc2d18b270d0e43542d0836316860fbc2b680c70eee2c6a004c3a303820de4372800907920f145708aab15f22b14163832f07862d8c3368c551d9d0026b8280bd001202ac159853b049a0e8c0e0837915f22b8437287210a1e1b5c5b196350cda398c20b8b6718aa2c7402a88a109262caa004c3a3038205a415d800881b719e406d8aed15922b9c38e833b08e61a7434d40db876e0cdc7ff40c18382168c06040098e6e0022060c3450c2e343457c40bd874607045488aab15260cbc0558ac5057605a408340ab8e6e4c6a020c01b048a070405583790082036c1e2820915222a4c05e83b90dfa160c15288df11ba43e441d87f7153247440f68299018205042c985ba841309140e0804101b60f1415987370b2600242dd861b22f200548c384d504dd036e020824503822b141bc8169017a47ec06d40bd8cea2a441478a92808309140e08aa715ba2bd41dc832f049e2b0c1e297050e6e164c82280bd13ee45ec02040ab848a0704b3a824b09b2006c2c9873f015619b4b7f40ab95861a0c2c9871b15ba24c45a78b1b126a2bd45b089e5130a082423885b30cc6237c27d84fd015618ea127c6fd0535092eb3a8245038217ac1dd82450382006c2c980150496237c44996f90b75092e4f2836e848b1cfc121c7652649006e00d829103862cda11ec4850b2908e60f18b2c83af0a440eb83c7255613144e183450f7e1c1c5e1905080371654242801a84230e8cb2241f987460b444ff41f783822d3a0f9c0370165076e0e88594829b1bd491e833707c605320e8c5a10322029a08fc2b301a502d65e180b4812b20ac04a40ab8126091412196b0803702ac00d811f000207420ebc5c101a5074659c829115a207442a282ad15d217541db8325101e2c341df41d195a219c454d8b0d0cbe0acc2878b330dc6074457f843d08f22c7c0d688a118aa2ba20e8c1d11535047e055811f16722a6c0ed840303ad076e2a281f715360acc15d800505221c8439b81db05a206a418281f30dda17520fbc7050ba907ce2a286e715d2175419b83b707e6226c2ff88bf0e2a2f0c0f1c5a10069076e54d81d795fe0746b138ae88353192c3a890ec8157006c338873f0cea1d940d486e7255e1cf4a1388df11b6238c3ee88930ffe42b40068a9b122a02ac57f41a983521bc439f87650522197c159800504e645ec10084c90f7e28d20d4ca9b03822dda00dccdb003606a461b82ad057607163b28004835306a466e8cdb0036337c64881c517ee563463683a32bf62e620e2cc91038a236c3ff8caf0306244458941c599b6006c0e28cde8353324466d801b19be160c46d87710cb64a8c589401b99b62e6464881a907960f2461b8caf00362c4a0d4cc91066e2e640ed81d1052215c40eb8cdb0ece001c82083b7076230dc65784030351076e5cc9347269e13b414881d10ae2336c00382390b4658dc66884d12051075e5cc8cdb03a2001c14885710b463344271832883a316845cc41c58b063242085c675021506fe36986f1076a0dec164833b04fe475c2eb9321021e05b440588b703ae0fa4b6780ed0c160ada0d4c1c11625065e23884d50d2d06562ec80d283072cbc08fc1c30521043e16483b506f6469c4a140c58d461a7c1be943480872a240628a8b008623248488035021e2a32062c0c514e600d45468a6f14622a22087c58314e9031601a8d97006a2a3453a80c514f203440be89851501031653780c5006a2a3431683d70cea0e1453a40c5806a365c01a8a8d0746164c53e8a81018a0ebcb7192330bd5031601a8a8d0b7a22d2021c8a514dd00d602180350329010e0c180c50ea6010a062c0b314de00d4545870714fe29d4368856d018a48aa021c0350b2e010c2ce810f150e00d45458a6f0cd202cc540872f119e214c53f811f24824d92087c0430b3a29fc5408035151629bc334872f119e13dc38c810f0da258ca087c0430b3a29fc01a8a8b14de19a4540872f1192458c454847708ea13dc2c6810f059a29d2087c10f02fa23ac4778a772d6204fc165843b14e5010e53d80b314de00d45458a89056619dc2688042830700d45458a6f114a232485e818314ee474c53a4183830600d45458a810b3a29fc45288c922c652f40be88a90c5e18e446887e30fba19a40cb8195090a129c98d8a750bd60edc153827c832b06545454197830600d4545859d14fe2a0453c8667032b0e5c537418d8da219ca0c1ca8914ea060c2ff818d114200d454586d12c41063653d8677030617fc89d8a6e830700d42cc8a7b030600d4545921b150a02cc94488d11126221c54441838b2e00d654480350165) (q (ReplayFast.packedGroup 6 0x121427140d78af2071c04fc5370415015e9cd8dd6809f1e9c0238dc3009a018c2dc85b71e96042429b853d0146393404380910116364c6b984c301e64dec06b81bd1c8a1a54701828721a6384c72b80ed0442019a025c8091042011c6e1804d00c616d42d984590ff6083c03380f11c2637ac034822d1c0638bc0fe8dee808f011c724803f0b7216dc02780571b5e06e40dd81af1b2639146eb804b01c2024408281992d621dac3c883b31d21015e02780471c9235842db85b50b660444a4585370a9a06e40dd81af0b96155c2ae8e531b2639146eb8e4d089603840488367104e205440d879308163a4441c95610a1609a47098e0318a604ec269404f8c6e36bc02b8e532792013a02bc0570c6e36bc0238e4900c6112c28981411036202442d87a50af24f9429b90f31bad015e31b8daf008e39242da80571c9e02ac04f8e530896144c0a08819101220943d293e517a6375c08090f302b214dc1b38e4c813f18dc6d780571c9e02ac0238e4900c616cc0ba846321fa322c2a881011c9a13e403f40578b5e22547294047808e065c31b8daf009f027c6eb4047832e18dc6d7803b00ae384c0ed8e4f01e2018c92493c921e638bc72985370b5e087c227815510c2217c3e4814f22e6056c3868e4d009e37bc72b80471c05076e0cb86371b5e02ac021419780ae384c0dd819683af0f9c717419787be39120b5c16b1c5d015e02b849714ad01c6119807082ab018c12e40ab834a06646b992931bad015e02b80ab02aa36bc0d281991ae6375c07c8a4c82ab14c46d840ab9c9e394c2d78014813f06640214057a9f238bc72780630b7216dc0ba845f013e395c11a8e8d00ae364c07c804b1ae600e4044854d1bf20554a4581011b5e1e8c055850b0b09027e0ba80ef00c616e42db822308a2065c6f7822d004628ec07c8d931ae6012c01c93ed0112027c17b80a2832f088c01e809f1bf2522c6eb8daf02b64e3c465416b8e1a395a038c45d01fa01c20adc5b90b660b9c0ef41418b6e16cc289840a813f1544726805100c6027c223936a821703bc0768e4f1c26089c03b409f8b6e16d429b85511c9a111c217406382be370c0b28daf022205ac717816d1ca6018c0ad8d610b6e16d42d9948b013e4e8429b850b0a5a3934aa78e4881b31ccc06c84bb09360a0a00acaef002a1d9c550833702161b445ac80032c6a503c5ae838116ad04ae05981c3008504a688c946500a9046e2ff86090281032e1e48042814f000c5544035aa5e2be2008c011090a1662008c1290412121439380110236138c085812b0da6182420288871142220406581290e4e0824008811b02161214271812b110e227c41885c70c1211b432e848f014e2cec01a824282571c9c08584852d4e04ac2738595032e2cfc053c4ff07561c1c2d081d1014e10ec1b4834504d9065e393810b08da19dc0cb886b0b1e05f424280430012076a095c727021611b433b8b4b0d2e21e436f881282370044b228727021604a408d812b166628445b1412b880a221c59c84011139046e10481290e4e042c285811b02521c9c0858887113a4244b7688a11102246c57c411b88da19dc32e8b63124a24a437896ed11da237c10085750aee03b441a883b112604ac25594330f8e184492a40118e721cdc1bc8209090a138c0eb85a500221bacb16811a8357000c54d411b841212142718e7b1cfe1c9c085812908da19dc11d85ab048a21ac08d858f155605f415980090356090458741d78e4e042c39b8379090a270c375856d2c5a076c1d181d7049a2b4c19d83451469093638385a1014e13fc25f41db83b6034a125c5a101a5091623686770cba20d441d88930c76123c8fb82550359090e38e85b308da19dc32e96391142227c44e882322820d1c41b919b23ee1a843e682570b9108fe0be800884772a7c0018b52825308ec0948b2a84772c9402185a11646139c5904209890a288a094c0031531047e2cf8ae6823b1d9408f410b802a2d6a001c65f05661bc4001810b1a660ee41dd81290bd5000e304811d04120de41be81672192000c5834209859e182457882cf023a17fc378865f056619d489081d500060ae489388df0fba09941208ae28007047430286090bfe1bc4159873f00060b3c5788af30422448491180412abe15f446683af2dca17ac32894470bf1000e08e86050c1217fc1bc838f02ce047c001804282cf1cfc3b24003878a14ecafd923300062b6456d866d24e90476159873f0ebe047c0028167023a0ee419b9637208a07b61e2804282cf1be416782b90c9e2bda08ec2b30e7e1d7c0028167023a1ad41d6917b008240f20b3c3af15ee0e5c327411d8e7e1d7c08f865f0cea570c1bc811d15ed04a61ea8af715c6197c15986f11a660ebcb8c865f05661bc409488a111025b3c5644141a4362d8a083c56d0da214dc08383792632233c44092dd15f1041e08383971555041e393876120ca2be413d83f481a72d0c0b38aea81831b5c1da833b124d00d65a18b3d006a2d1c0608893153a197c318403596862cf42688685153a460444980350a41031e15680d2806b2bac01a8545018e2a7206dc5a30085031e45f891b167e23443438705114a059c5a2840315a65a6cb44403595d620443828269055a0efc1bc8a9d02ce0e3c569843b07f200d41e483710005030646f858315d5025645c8095116d) (ReplayFast.packedGroup 6 0x19bc3748417290a486c86885290b2619bc3748417290a486c853835b002e00bc18382fb0e16501c23c92851d6e562c3ac8375273e131c346875d000a1be49038aa4802f01e409a85bf0171002e0238dc3007a36bc081802d1ca6009406487a90016392400b845d0b6a007c253810d1c9a015ca548d72803f16dc2dc80471b8600f46d78103003e01343b5800b1c92005c22e8a4b1ae602246c98497174d00b600b8045005a364c0058e49092e201a022c017005a12ec6c9402d8b6e16e40238dc3007a36bc081801f009a00b46b980890ed61ea43c880a300b6393400b8063008a22c4a8c895f0a6e1094134878f041e07bc70182051c2a00ac6f7804f0436384c02f8e2e808b011c6e1803d1b5e040c00f804d005a01146b9405b80163924858801680af011c6e1803d1b5e040c00f8017009a129c25b8d93008b037c044805a805b002c72485250016392400b8419005a005c00593731c9100f600b800b1c9201140c940258a6e005c0058e49008e00946e1401f8016392401d8daf0a62007a012c53d0e62393200fc00b1c92005c01d8daf007a37bc01c8d73003e394c07d849908ba26349b4802502d5007e07d845d02f214b44c68022802f002c7248d610b6a015c729845f002e00ec4968daf02f214b423087090b09005e00b80571ca6002c72485252b0636bc28080571ca6393c0238dc30a6e152400f8e4c802f393c0238dc31bae042400b8d930122017200bcdd7002e021c0458d7301e6002cad78e48802f011c6e181090016392402685b90b6e1aac3b580a3002e1ea43c287b9016201948e18d7280cb066c2fb950b030a11a40c3401f8b6e16d400f405d81ca002c72480471b86013403185b90b6e1dac02d87a9094e12a40a28e4d0a6e49b202dc5b90b6e48a202bce4f089e03bc2d780571b5e002c72480471b86016c6b9805d0a6e14f472680650a161284acf4065808e370c081820b21fd01760238dc3116201743d8405b834a011c6e181030076013403185b90b6e071c3dd87a7014622c4044805b1b250176031886304b9016e0058e49008e370c29b853d2a6e393202bce4f0b5e0114b168290808b002c2988e488017002c0228e530b6616dc225840b0a1608f4204404baa924f840a04045808a36bc0258e4f0156118c0238dc300ae016c71740578096393c0058d610b6e16cc02b848509361244204844d1cae0f9c1ee8e131c8a067c0a340578096393c1f38c871c25012e2db85b300161124204848b1ae601146d78ddf0a1600fc24280471b86040c02680630b7216dc9948d93253602ec9ca80871bae1dac0cc87bd0f223992022c00b0b6e16cc0bc80451cae1134204840b090a142c1fd8e4f0916271c6b9404582f201140258e4f0b6616dc005840b0a160fea025c04b1c9a16cc2db800b008a102c2858409090a05e42458d732736375c9948d93198656aa025c5b30b6e002c022840b0a1605e46b093a908c1011603284490882393c726817900c2384c0228d93148a075a022c17900c2384c23380471b8601140368a2d1c5e038c70140458b7216d407d8d73114e380c138861903f5002e410881910121f4c8d987a5001610fc032844b089211342208e531c9e395c72680451c26012c6d7805701ee03ec6c98d7312be564c1348271094e0834701404b8f4e012a02bc0471b8616e42da817900da28b471788911c05012e0238dc30156546400782dd065e5714717404580161104726844d1cae1124727843f103246cc8b693dd1116129c6b995931b25002e40c87a7008e370c0058e53008a36bc0bc804b01ba03b4077810b01e2384c7278e031bae017c0db8e2e809701146d7803f1012002c72980471b86013403180670096384c10f8213044208647178e031cae37bc4d183012695012e0238dc3009a018c404803f00ce083c0058e53008a36bc0bc881b00ee393c0258d931476119c72b9153043a380c6f782871c29012e0058e53008a36bc0bc881d0f122064412803f00ae393402580f91ae62404ac18dd680af16dc2da80c2808b00fc404800b1ca620643d38825008e370c02680630b7216dc2da81030146021c458853700ba019c02b804f1b26384c0448d7301f20114717805f00d2393c22c8e4d018712a42164045808e370c10d8215008a37bc7018c271c89017640487a510421f240238dc300ba03b407380ef1c2635cc72780ab00be003c71782dd02b612746768dee80af011c6e188b10a6e54643d2804d00c6019c0278e1300ae39140988dd712de4f9416e83310a165174717405781ea011c6e19519020626441908e2f1c060a1c4d18e151cae08746f7404f9ac2087c1098221043238bc7018e571bde57140e585cf2b5a17bc179802707c9002e40487a5008e370c031800b1b5e040c097851317a60b7405581c11c9e16bc059400b8b6a011c6e18819104a0504726803f1012013c6eb87a723660134031805700f205dc717870d1cae03c4033821b042a087c6f78e031c26072c2f88941050a09a41438e451b26264400580c2828314f430740f181ce3adc6b94057807e2064404804f1bae206c42d87bd00ae142c0788d730132572c0a080ef1c9d050604c80632b96393c2d780d681e300fc40c8809009e015c0318809007e039c2858819009e375c40e87891036216c3de91b305e2364cac984a701ae16bc72781c32406)))) (q (q (ReplayFast.packedGroup 6 0x1ea43d6879d005e1d5c81e80372342003a017c0eb01ca00bc76b4039803e3e0c0058f530206057429b8549028a41743d684430855008e2858023006f012c37380008047142c0118fa9008606d4025859720b203fc0bd88f48047002c7a981990032418400f8f830206057401d85010a6e05144c587ad05ba152482e814f0672425a00cc0191f52118c9ee8ed70056007c7c1800b1ea6040c0ae80370a1604b40d8879b090a46cc011403788c600647d4801f1f064f7476b95cd00a100ae7d4800b00563d4a00cc00b0aaa0062011c4631afa138c3238ed7094e008a00cc0190a6e00dc231800b1ea6007c7c1858902f640f419d898a806f002c7a9801f1ada3e0a00cc00b0aaa118c02181b520b20064285876911e9006682c801f1f06002c7a980d5063640f402f8ce6801700fc005852920c9002e01f800b0a62416a005c565005a004c01f850b003e3e0c0af844b0016405c07c8037007240f40bb80190d8a01bc82e92070a7a0fb49268a2f1f5212149ca4019a0ce087410b8fcf00323fc201cc01301f23974111821b042a419c7e78ff103960a2424f90de801703b401b821f001640f201bc565002600fc285801f1f06057c02695330f5a00dc90392931f524f7408484572a92417201bc01f1f06057c026953310be1f0422580d68017088410c82131f9e3fc4180800b2469004e01f801f1f06057c0268ed701ce14a4298906520b6112c009920700723ea41308109011600dc024800507ce40f40bb804f20ba55243d487ad235a54cc15780ae809f0014a1084b508ae013c110821320ce17c47f8404f803e3e0c0af804d09ba1214bad84e4809300dc01f85290026481c832853120b6112c76b80e70a16007c7c1815f009a03f4024853d20ba12d422b916d086e04e4272906707d640f424282231ac5012601b8ed700723ea4045801f1f0604241308f4b0f521ed40c2834f01a500de76b80391f52007c7c1803f0a524194298905b01ce057c02685371e961eb4a99820f067e00da01cc03f0a52004c903853120b6419476b850b003e3e0c1788f0f0092013c02181b520b20f7c80b80fd22da00e486d905c8093007c7c184b502960122027c1c30025012625384b52b26319482e4013807e14c482d8ed7002612142459061002a02cc779820a802700fc29490650a62416c225850b003e3e0c0af8015041614dc5178013256900fe0278fa9009200fc832801f1f06005490381251dae014429b80b480a33d2c3d491ad047a17da027c0492c2a010c0da8d9880930124a6f86e7009728a42cb4049807e3ea41308125003e3e0c8329061240e027c3a340478386082a01fc5011cba152c2304037a9fa40f2016c0e7006e3b5a015d3dd0341007e00f802b052e41640b983df29ea405a015c02d0091007e023802b0a6e15342ae906520ba05b40288445007e3d4c01d804b207a013c02d8ed7003e015c3bf857910b60ce4a7f401f9cba481c6c880d900ba3c3c24284972406416c8028789103a007a02dc04f009640f42a6855d20ba011c015805b240e12741f3901700bb343c966405ba0ca111429b8a4700af142c79a404f805a012e0b9803f1ea61534832855d20ba1114028816d0a6e011c0158049035e06ec7d49059024e04141ef9207202e01c4030905b200a419c03f860d1b8101260158042807f397401f80491086055a024c1110aae157c72e8047005614dc2a690650aba4174222803f0276142c0dd8a4720b2481c1ef8843202e0f9407e813905ea538a023c0ef01ce03848308ed7291e3c3a01fc17102220544016c1bb1b3100ae72e80470c6e36c4a4981af0372363c37382610a3e3c3c83280e102da14c4015852320b600fc024802d0abe217c26083e522e63f3c17a821b20790126a458047940e0ac40d78f46808b43242cd403d8212013407794028073058c29e905b20ce111c01c804d008a405c01e87c710322024412860f08aa17742f08607094e3fc40238066807b0134833905b0a7a058c2238039007a209430680e70edd011e98280df1e1d0116223803901d208843bc876f103620943e3803d8c06183a01bc0e1005f501c787402d8a6e4194015825d024a481a015c43f089e4f748304025806659f2011d5931e1d002e83385ef0396173c1158e5d0202107c7c1802300160f9452095c5292e1774832804b20b9002e0e590670456008c0f385c30bde39742e7841f1f060c247a9802907fe396c00584ef0d96140c02495ad02324194802905d067a14f44998c72804739742f783091ea6173c20f8f8302ba040401481cb03aa0cb41ff82dd05e60c0c28180492b5a0464832900520ba265409780a107da14f43cd87a1104a207c1b384f50815007e1f68441080d005e90d80170dd2105c00f86c303d214d200fc0230102007a011c66f0dd2105ca42921b00460d6c01280cf00561c2c05c4025882e19bc90d86e9290a008c1ad9407002e164c85384790a160b740f0802513ee0bcc00f807d087e119c22d8a5d250a3adc3ac939f098e04a41ba868d1cd61d742d48037000a369450392070bd628ac2ed82ab02ca378a011c46509c2008a012c4170cde0d6ca0390a703c20b7400b85930dd2521490d84790a16007c03e843f08ce116c942875903ba273c9cf84c702523694322868d1cd600343ae85eb000a04846f185da803f105c3748148802f) (q (ReplayFast.packedGroup 6 0x17fc00c834f2d4a043c47f890303aa02448908af080330b7409581c10146006404b859f0541025e16e812b0382005405186d7012e034c571856d2581025e16e812b0382028c34185eb0d020d1400a809715da2bac57381810e562b9204bc6830bd60f143b28c1280330b7409581c1002a028c053962d003215b405a8c8916762bac004817d130a164c31a401985ba04ac0e080a3014e58b42ff8019012e2c243028b0a812f025c2cf812a814f1bc484c88b72122509a04bc0a30de21d0446d914105ba04ac0e0800902fa0d14051947d0eca304c576930d15cd006616e812b0382010405186f10e421c243a088dd1102426450085650032002400d86e509fe0f946f48433012d006697982dd0256070457f85930031028e16e812b03820b4c16e812b03822d4c2858593163a11c405185ff15f25a948848b0f117200248a0817d0b1d028e372850b05ba04ac0e08b530e3a0cec36b834515f25a9416386f7161e0024053912116c616cc0558b6715560e3c0ec80a32bca3f1c5a384ef0e1212fa055c2dd025607048908b630676180c3b29052814f0b7409581c115f25a94587850b001205f4163833b16a61b5c0ea80a716ce2aac1c7941d05da2d8c3f4921b22c645a458e40a782560b740e0801503aa0b1c19d86d705ba2aacaaf838f05da1fb43f8880f11864a9c84d85eb288e2d1a051c71d06761b5c37a84f70d621e043f888b70c4e426c6a840a185ba04ac0e08014813f1d94005409b825607045a58a9f0a1e2d3a048c1bf0c120302047c03d16a502360d58b36811702340458be4811b0cdc1dc892081171824ae086f103f257ec46e8583179902261ca800280cb1be4032408787720cdc293403980720012041d60107b20f7c7fe407f8b3200d42cb4023ac5a1b54378802309e62d54162927d065a0c3c422964c80c700d454d40198032018c38b407da192079202ec6f109e65b6cb168b550daa49f409183dd00b901ee57881c3194101de285800880e307942f1406f8226045c117830e80db194c1298251011901a611482250619019e11989e08033006438b40658752002a031c011163901862f383b90571017e2f58355076e2be202ec9e906bd015e8a78046807b2d3c0018a9e806b00d454f859316a20054368928111a2224c334805716a62d3c54f82b3035a036c5914035807a015c02e8aab0da24a04467888116d61b4408d8034807b00f41a7805f07ae01742c980210ece011c95583c71f3e0de48c9817d263223248b1858d297a1a8454e8aeb168658d45a0405f80ba164c1d687d10ece002a02ec59300ae2db400a91e700be16845a2403d80ae00542c9803d16da0174069804300bf168c594867d16d101762c9803d00ae078c5b6403d80ae017c20a805f00ba005403186690716078c06984f70da24c6437a818d0ada018446788c91296072448788531102458c166845122de1c4ca5e815f067e00f2031c05d002a2a6403081e315390186368818d28de17fc90d88ba80bf017402b8a95161e2bf433486d128de078c069405d80ae005402185a3020e167c5a3405b8cea2d3a02bc05700b60f6c57a405b80ae016c1ed8aa680b7015c33483b9171900be37889e511be223c4ef885709ee5b2c0fa95d90ada4d9423b84750a8207fc221815f021203bc0c287b7102a1eac3be842d0286181c01740578b262da42c980a680a305f40048042809f01345708add00062a42026cadd00861a4c53881e315a6168c567867d15a9012e06d801080930aec0474047857600fc002404596362a5c0018b1c807f17ac0b4819c80771bf47f74039936605ba007c00f145500de1dc864c805f1c040f8402d8e4a026a015c38d0681008e38e8350803f00cc03d401980220c4a007c00f071a0e24611400f97de0e84666400b805a003c01192070072417422b801900563c3c011800f20ca007c7c1800b1ea6040c0268e5b005e155401b8bd301aa14dc2b5879b0f4249b421b9671160a46cc3c5881f20b60fac19a8ed72b26101c20580890912257c057866510224a9a01cc00f20ca007c7c1853d005e00de0058f53003e3e0c2aa8d6a805f1324007906500163d4c28590050a26125c02280cc803300ac787800f20ca007c7c1800b1ea6129c00c84b51742417200cc023001e41940058f53003e3e0c2b5856f003235aa015c023001e00ac82e9207001e419400f8f830a7a03dc25d800f00163d4c00f8f830aaa35ac802849714a100ae011800f00163d4c00f8f83098600ac017920701ee115c2728497200a35aa017c02b0986003c832801f1f06002c7a9810302ba14dc2b3953720b604b43d0881f240e03dc22b93cd09ca0fac24282068057003c90393a708ae00aa011c023013e0052011c015001e419400f8f8300163d4c0818019256a003cb1690648033003c832800b089e1554830400f804600bc007801920c2002c7a9801f1f063c3c01c803b008e0352017c02f0046003c0058f53003e3e0c01b81c31ad6035429b803b866a09ec81e4037803e3e0c0058f53020643fc05981b3140d008e017800f0032418400f8f8300163d4c081815d009a008c221844920ba416c2a485250a0100be00c80ef20c1008e01d951522e600043d093aa801f142c00c801f1f06002c7a980230102020c22c846720ba003cae688b0801f419c830801f1f06002c7a9815d0076) (ReplayFast.packedGroup 6 0x1f2001c0030012001c00286e7074602b2002c003001a000c002800983860452002c0050006001c004876505621b9c009801b0e7a195c864819101120dfc1ca808b0069002613a80071c42026475b9347026d001600282bb00320074347801101f20022008c005003200bc00e80110c36001c3738721007a164c3a58438807b0064001800500224fbc9e386b9003a04549ef85af105d00be001801d05761a3c3908486803b001c37380030eca484cafe82608023001c00187a31b7621fa002c011038a00440028003003213a452480070dce1c843a5874f001201e439a84390b2612ca00dd3130005004600180110256070c0c480728023000c00881c31989004609582b30006070c6088bed0d26004200cc00d00050046001817f06fe306c60f86a917d1002639080bf017219c404e40078002000e0038003154d001e0038003002a2a7c02185a300222a64123803c800f001c0018ed50036001c0018a950032013c1d18023007a0024549401b80062a7a003caab0007007400d80031672001c11c401b805e006c0018b6b0036000c57c96a50036000c0038b4715f22c3c3b68b67042258d43698b628037001c00d85930c6a012c5a1401b89fe1c1c21d81d0800700bc00d801d000e000c0698b3b0b2618d4575800980a22612001c05300060df42b940038e7e023c00e80450e42006c001862d0e7e00fc378874511ba1fdc46f89df2292014ca3d801d0cd6472c4c286af09f613f40be832b008600244838b0901260102029c00315e9006e00d801d800e014c00c804f00b600740698b210746008c04d8b46803b010c02d8019009e1b54b16801500a65a9c338850b003a4abc2a785a30af623fc00192c11206017200ec05b0032013cb53850b0eca168c00e854e80b7014c00a91dd10d2220412395bb15e9014eb53800716760064027805b2db2007638386e70ce21c841d182d100ae06a421d80530b42007202dc6d52c5a2d4c02d808715d9017e3b281a280730aec01c40478772326a01aca0500f6332a003c007008e00d41ef8004808f1cdc01a8007075e14dc023827b0105011e00a8007006a15b41ef95ea807f0ebc02f806100325c6402740358a6e00d430d93ef0b0e001c1d780152c6e15b439b8cac806b001c00a85370c364fbcb1b85870ada3612017c019009d001e01a808f006a2a7c01780150a6e2d3c00382b3008e00642b6804f0146406a01ac537014200d42c98500806b011c0468537005e024405080350032013c00a856d154e00fc04b82ba807f011c0468537005e024405080350032013c00a856d154e406c01f80978806025c5854035800e029c01a80b4814f005400c804f0146406c159803d048e036c54c40a3802a0aec201812b0b4638d4834873709a2415c57e837d15310286023808d012200bc00a8537152e2c6c1598007003215b480d804f0576100c57d80978e6e0df482b4091802a47f48b188730ada16c409585a3144902363b28047805e005429b856d03d641b201ec063152d00be04886fb0e8a236c3ff803d09ee277c42b914923fa213404b802f0b165abc31c846b0c5e280c00a84f70df61cfc29b8047008a159c85f808d0246108c32a8a98805f025c01e80150122277c8a484f70b1611dc23a86330c5e07d402186fb0e8a237442b884d0142242c483802e814305f427b8015264a002402785670afe1b844c185430212146c16596b0812f059c048408d8df6474c0628518808b1cfc0468035008900f601e809181222d4c54f80a10bd60a9c02183c916061f545764091802a14dc0488097014615b42d285a9037606f425382bb155617ac153800502fa1cdc053850100ee0f3a053d013172a0c9c78189611ef1028e048809702fa006402780a301a228fa051c3c52ec502861e58042812313dc2c6886f231e024404b8aab25322c3a04bc12b07961d4c0234091819613dc0f685eb012214dc15180970137168c095409784d204745554095883a073c1f2408381060f8c1ee893881232d3c4f58b6a81130e541bf8bf280f70224167807a808316d433d89c8803304ac00c85a305ba07040488b230b422c8438e801902561a4c16e81c1213615b427b88b9228201044548633129e0252020c01902561a4c84d88b922820104004817d2979024600c812b0d2601042d08097213622e48a08091003204ac34982dd0382168404b909b11821dcc36f8b4e812f129c00c812b0d260b740e08b4315d62cec33b84d10022091c31a801b0ce2018c372838f0a1e460459f8c551141024623991dd047e5202020c04105ba04ac0e080a116160244069909b11821dcc04b86df15f9025e09585a30031024609585a10031010616e812b03820054020809102560064b16837b06760b2438f834f05ba070436b85a1000e034c37a84f10c5602f2048c12b04920b740b040418676006416e812b03820104048909b11721ffc45985eb07960d1457a83b1191a55da048c34f00320b7409581c10495010600c812b0b460dec36b82c906760b7409581c1069e00642d080d3213622e43f582ed03aa0bbc45b882b0ada1bd40038091008213dc04d90a7030502462718a23068a412a020c6ad0a820ec406a401985ba04ac0e080a30de20064b6788b7212202441a796ed00821b5c38896e1023e025a048c061260d006616e812b0382010405186f10dae))) (q (ReplayFast.packedGroup 5 0xba00bc58f297a11cc67e400f803a003c00b80030382169a00bc479001e429c90d8231002e1a2400d81cd0e4a1c8c00f80188043004c00d401f873a0e1c1c58be0801f007c0078003003a486c2ff801b004234ec66282371835008600d86d12632233c464888122c64574693802b1975007e392801d243619bc00f8615004217b487385e9087601641f74021803e007485381e1243617fc20b866f0dd2006c0108025006200a409993632b6604da012c01b0dd219bc8538417243617fc00e81e1003e00841688725006601b4042805507de0dd4343818b0b590086392837900220084019806d07de1a1c34581a3032a4a0c01c4021805a4d8c3778152803f007416890a703c2486c11884170c4239a400b846508b64d8c012806d010a02641518376803b429c90d8231082e19bc374801d003e0b440f0876d002e1884734856914ba11949b1806d010a0c1c012809906e9007e00e84ff214e486c11884170dd2008429a801f0e1222bc310401f882e13fc37480210a6a524c392921b245e00b41f288d901020b5c0a485e9003d008639284ff214e486c11886e91cd21c2493883e4803b007401a80210033006404f4021a436429c3748417003a00842b280350bfe006c2d081a71715008627f853500421c8c38380948043000438b401d803a429c90d8231082e1ba43108a5d05f60c1c010800f013d007600e90a703c213fc90d82310e1251ec25184c105aa273c035800303a6003c05b809f0f4616840c8401d8e46009c003401b803a070c00d4043a2fa19ec46d9473008a0e6a01ec0132631008e00980450151005601f8011229d002e009801100160034021401380261f440248393072e0e641bc801500c62a7c011814d155600f40088056809300440034045a2821dc415a403f8e0e00fc0f94041a4965a3201fc1c3000500f63838a9c8073004401c4003800601fa010c003004100d6001839e801f000c007402f8006165a013c0030ec500760018d568037000c5b4401980060e9a009c0030b3100460018766800f000c032400580061d8c0244003800e00141d182d10006004499292c706ea165402c807708761d3499e4011800a00641b58011000e0b441d18721036a51f42d493f907a61a4400d84311bf60844009807105e2019c034829c8037000c2ca40198022001c50480048023001c00283a300061b9c2ca80110c86016439e874b08750046002800707461c848768011003206a439a80a48033001400383a321da0f249fc80030b2a1b9c009852305f9004e00380050746256c309822f00f90046002800707460f249fc80030b2a0b443738027031e0c44089811700de) (q (ReplayFast.packedGroup 4 0x3e008800b04d2031a005c00f00161684007800b003e006400d80131a460084101859f19f1004e007800b002607045b581c1003600f44649091284e189400b401380361b4400784ff003a10ec3b686ef216a008c009837900862daa009c01b0026027a011d0b50036004c00d9319119242448be81c31ab10076007800b0e2e006c39683990b3e007c00d820300ea32d200bc01f003645142cf8b26801f003c005c00b0035003e00d8049001e0f2401f801f0b46004c0118025003a1cbc4649163002e05f409f843b003e006c0268b431aca2c9a00ec01b003a22ea012c019166d008e00d8013079200fc2d1801f0032070421d80231a2a33e418f8c08804713bc00f801b027e05f42c6914911a64a8c00e8a0c801f007c00d802316d634d40e080130cce003c33086d925120d944648ccf22c652f41e8805e8047007c00d9283003e006c0238022801f00646918cf5001e357a00fc0251a4e34ec00d86d1193e0084020801e804b2ec464f80271a920ee400d8013004a00640c18c150cd200a40158c7b0eda04f46a2402b804e35240128c9f00361b7401b803b054a43e46804029982a327c6a486fd00365c7c6244027804a00640c184ff0e0e10ec0fb402584ce16845d8401f8032060c00d91e52602350c0078ce4803b003c61040198a16) (ReplayFast.packedGroup 1 0x6002c0958011001a000400395fb001200141ed805e8013005400780090bd5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36971 : (runProg 6 (evenMask 217) (s36971,get4 s36971 0) p36971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7635,(R u1 Z4 1)⟩,⟨Z950,Z4514,Z950,Z950⟩,⟨Z1718,(R Z5137 u86 86),Z1718,Z1718⟩,⟨Z2667,Z6406,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z172 68),Z3778,(R Z7822 u64 64),(R u68 Z172 68)⟩,⟨Z1157,(R (R (R Z4743 u15 15) u78 78) u109 109),Z1157,Z1157⟩,⟨(R u117 Z1913 117),(R Z5401 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z6672 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R (R Z3990 u78 78) u91 91),Z387,Z387⟩,⟨Z1328,(R Z4817 u78 78),Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R (R Z5728 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3014 57),Z6976,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z618,(R Z4142 u86 86),Z618,Z618⟩,⟨(R u32 Z1504 32),(R (R Z4933 u15 15) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2290 u112 112),Z6022,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,Z7252,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,Z7662,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4570,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1764,(R (R Z5179 u86 86) u120 120),Z1764,Z1764⟩,⟨(R (R Z2717 u120 120) u124 124),Z6470,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R (R (R Z4761 u78 78) u86 86) u112 112),Z1180,Z1180⟩,⟨(R u110 Z1968 110),(R (R Z5488 u91 91) u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2917 57),Z6746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4023 u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z4850 u78 78),Z1358,Z1358⟩,⟨Z2166,(R Z5773 u112 112),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7056,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,(R Z4228 u112 112),Z658,Z658⟩,⟨Z1520,(R (R Z5008 u15 15) u120 120),Z1520,Z1520⟩,⟨(R u111 Z2446 111),(R Z6098 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3417,(R Z7352 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,Z7700,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4649 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5270 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6529 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,Z3863,Z281,Z281⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4779 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2020 111),(R Z5566 u112 112),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2939 121),Z6824,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R Z4045 u78 78),Z493,Z493⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z4871 u78 78),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R Z2212 u47 47),(R Z5823 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7116,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z773 16),(R Z4314 u91 91),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1568,(R (R Z5043 u15 15) u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6190,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,Z7506,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3730,(R Z7758 u64 64),(R u4 Z155 4)⟩,⟨Z1095,(R Z4696 u120 120),Z1095,Z1095⟩,⟨(R u68 Z1860 68),(R Z5325 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6581,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3885,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1296,(R Z4798 u78 78),Z1296,Z1296⟩,⟨Z2060,(R Z5673 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2956 57),(R Z6873 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4095 u15 15) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R (R Z4890 u78 78) u120 120),Z1476,Z1476⟩,⟨Z2235,Z5914,Z2235,Z2235⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7166 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z899,Z4382,Z899,Z899⟩,⟨(R u32 Z1617 32),(R (R Z5084 u86 86) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3538,Z7568,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7642 u64 64),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),Z4529,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1735,(R (R Z5153 u86 86) u120 120),Z1735,Z1735⟩,⟨(R u60 Z2677 60),Z6425,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R Z7836 u64 64),(R u1 Z176 1)⟩,⟨Z1162,(R (R (R Z4747 u15 15) u78 78) u120 120),Z1162,Z1162⟩,⟨Z1931,(R Z5408 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2844 117),(R Z6710 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3994 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1334,(R Z4821 u78 78),Z1334,Z1334⟩,⟨(R Z2131 u109 109),(R Z5736 u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3039 121),Z6986,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z637,(R Z4166 u86 86),Z637,Z637⟩,⟨Z1508,(R (R (R Z4959 u15 15) u91 91) u112 112),Z1508,Z1508⟩,⟨(R (R Z2294 u112 112) u124 124),Z6038,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3375,(R Z7277 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7673,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4590 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,(R Z5208 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z6490 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3833,Z225,Z225⟩,⟨Z1186,(R (R Z4766 u78 78) u86 86),Z1186,Z1186⟩,⟨Z1984,(R (R Z5493 u91 91) u112 112),Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z6767,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z459,(R Z4027 u78 78),Z459,Z459⟩,⟨Z1366,(R Z4857 u78 78),Z1366,Z1366⟩,⟨(R u110 Z2175 110),(R Z5796 u112 112),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7066,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z666 16),(R Z4240 u120 120),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5016 u15 15),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z6114,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3424,(R Z7361 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7717 u64 64),Z88⟩,⟨(R u53 Z1043 53),(R Z4656 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),(R (R Z5288 u109 109) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6537,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3873,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z4784 u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5571 u112 112),Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z6830,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4056 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2220 111),(R (R Z5834 u109 109) u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3237 u47 47),Z7120,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4334 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R (R Z5053 u15 15) u120 120),Z1595,Z1595⟩,⟨Z2582,Z6210,Z2582,Z2582⟩,⟨Z3495,Z7513,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7782,(R u68 Z160 68)⟩,⟨Z1129,(R Z4718 u120 120),Z1129,Z1129⟩,⟨Z1865,Z5338,Z1865,Z1865⟩,⟨(R u53 Z2762 53),Z6610,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3954,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R (R Z4803 u78 78) u91 91),Z1305,Z1305⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5688 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2980 121),Z6895,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4104 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R (R Z4899 u78 78) u120 120),Z1485,Z1485⟩,⟨(R u60 Z2245 60),Z5966,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3317,(R Z7214 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z915 u86 86),Z4398,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5095 u86 86) u91 91) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2645,Z6350,Z2645,Z2645⟩,⟨Z3563,Z7582,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z7646,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4546,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1744,Z1744⟩,⟨(R u60 Z2684 60),Z6449,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3792,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1166,(R (R Z4752 u78 78) u86 86),Z1166,Z1166⟩,⟨(R u110 Z1952 110),(R Z5444 u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2848 117),Z6732,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4006 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z4838 u78 78),Z1338,Z1338⟩,⟨Z2145,(R Z5754 u112 112),Z2145,Z2145⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7008 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4182 u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1512 32),(R (R Z4972 u15 15) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2320 u46 46),Z6058,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7331 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7687 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4606 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,(R Z5228 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z250,Z3840,Z250,Z250⟩,⟨(R u32 Z1196 32),(R Z4770 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2005 111),(R Z5525 u112 112),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2929 57),Z6774,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z466,(R (R Z4033 u78 78) u120 120),Z466,Z466⟩,⟨Z1396,(R (R Z4861 u78 78) u112 112),Z1396,Z1396⟩,⟨(R u110 Z2180 110),(R Z5801 u112 112),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z3183 u46 46),(R Z7094 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z745,Z4266,Z745,Z745⟩,⟨(R u32 Z1554 32),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6130,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3430,(R Z7382 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,(R Z7726 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4672 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),(R Z5297 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6546,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z327,Z3877,Z327,Z327⟩,⟨(R u121 Z1268 121),(R Z4789 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z5653,Z2038,Z2038⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6842,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4068 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1464,(R (R Z4881 u78 78) u109 109),Z1464,Z1464⟩,⟨Z2224,(R Z5842 u112 112),Z2224,Z2224⟩,⟨Z3246,Z7135,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z849 65),(R Z4350 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5063 u86 86),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2602,(R Z6232 u64 64),Z2602,Z2602⟩,⟨Z3503,Z7533,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R Z7802 u64 64),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z4734 u15 15) u78 78),Z1135,Z1135⟩,⟨(R u53 Z1879 53),(R Z5366 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z6630,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3976 u15 15) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R (R Z4807 u78 78) u91 91),Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z5693,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6931 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4116 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,(R (R (R Z4906 u15 15) u86 86) u91 91),Z1496,Z1496⟩,⟨(R u60 Z2254 60),Z5986,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,Z7225,Z3331,Z3331⟩⟩,⟨⟨Z926,Z4416,Z926,Z926⟩,⟨Z1680,(R Z5113 u86 86),Z1680,Z1680⟩,⟨Z2649,Z6362,Z2649,Z2649⟩,⟨Z3570,(R Z7596 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7654,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4562 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1760,(R (R Z5172 u86 86) u112 112),Z1760,Z1760⟩,⟨(R (R Z2713 u120 120) u124 124),Z6456,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3806,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R (R Z4757 u78 78) u86 86),Z1176,Z1176⟩,⟨Z1963,(R (R Z5474 u91 91) u112 112),Z1963,Z1963⟩,⟨(R Z2881 u64 64),Z6738,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z4843 u78 78),Z1346,Z1346⟩,⟨(R Z2159 u46 46),(R Z5768 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 Z653 16),Z4206,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u32 Z1516 32),(R Z4992 u15 15),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),Z6077,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3390,Z7343,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7692,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4626 u109 109),Z1018,Z1018⟩,⟨Z1814,(R Z5251 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6510,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3859,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4775 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u111 Z2011 111),(R Z5552 u112 112),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2934 121),(R Z6817 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4041 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1405 32),(R Z4867 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2193,(R (R Z5818 u109 109) u112 112),Z2193,Z2193⟩,⟨(R u110 Z3203 110),Z7109,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u111 Z749 111),Z4291,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1560 32),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6146,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z7397 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R Z7740 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4686,Z1087,Z1087⟩,⟨(R u68 Z1853 68),(R Z5317 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6562,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u121 Z1280 121),(R Z4793 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z5663,Z2052,Z2052⟩,⟨(R u57 Z2951 57),Z6850,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4088 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1472,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1472,Z1472⟩,⟨Z2230,(R (R Z5849 u112 112) u120 120),Z2230,Z2230⟩,⟨(R u111 Z3257 111),(R Z7151 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z882,(R Z4364 u91 91),Z882,Z882⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5071 u86 86),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2610,Z6254,Z2610,Z2610⟩,⟨Z3528,(R Z7556 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,Z7810,(R u68 Z168 68)⟩,⟨Z1151,(R (R Z4739 u15 15) u78 78),Z1151,Z1151⟩,⟨(R u117 Z1900 117),(R (R Z5390 u109 109) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z6666,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3986 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R (R Z4812 u78 78) u91 91),Z1320,Z1320⟩,⟨(R u57 Z2097 57),(R Z5713 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),Z6965,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4124 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,(R (R (R Z4914 u15 15) u86 86) u112 112),Z1500,Z1500⟩,⟨Z2264,Z5998,Z2264,Z2264⟩,⟨Z3351,Z7233,Z3351,Z3351⟩⟩,⟨⟨Z938,Z4490,Z938,Z938⟩,⟨(R u65 Z1700 65),(R (R Z5130 u86 86) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6379,Z2662,Z2662⟩,⟨Z3577,Z7621,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,Z7637,(R u1 Z6 1)⟩,⟨Z956,Z4518,Z956,Z956⟩,⟨Z1724,(R (R Z5141 u86 86) u112 112),Z1724,Z1724⟩,⟨(R u60 Z2668 60),Z6409,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3780,(R Z7826 u64 64),(R u68 Z173 68)⟩,⟨Z1158,(R (R (R Z4744 u15 15) u78 78) u112 112),Z1158,Z1158⟩,⟨(R Z1919 u109 109),(R Z5402 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3991 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,(R (R Z4818 u78 78) u109 109),Z1329,Z1329⟩,⟨(R u121 Z2119 121),(R Z5732 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3015 57),Z6977,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z619,(R Z4146 u86 86),Z619,Z619⟩,⟨Z1505,(R (R Z4937 u15 15) u91 91),Z1505,Z1505⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6026 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,(R Z7256 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7665,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4574 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R (R Z5188 u86 86) u120 120),Z1765,Z1765⟩,⟨(R (R Z2718 u120 120) u124 124),Z6474,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R (R Z4762 u78 78) u86 86),Z1181,Z1181⟩,⟨(R u110 Z1970 110),(R (R Z5489 u91 91) u112 112),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2918 57),(R Z6747 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,(R (R Z4024 u78 78) u112 112),Z436,Z436⟩,⟨Z1361,(R (R Z4851 u78 78) u109 109),Z1361,Z1361⟩,⟨(R u110 Z2169 110),(R Z5785 u120 120),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7057,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,Z4230,Z660,Z660⟩,⟨Z1533,(R Z5012 u15 15),Z1533,Z1533⟩,⟨(R u111 Z2447 111),(R Z6100 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3418,Z7353,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,Z7703,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4650 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z5278 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3864,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4780 u78 78) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2021 111),(R Z5567 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2940 121),Z6827,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4046 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4872 u78 78) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2213,(R (R Z5824 u109 109) u120 120),Z2213,Z2213⟩,⟨(R Z3233 u64 64),(R Z7117 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4322 u91 91),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1571,(R Z5045 u15 15),Z1571,Z1571⟩,⟨Z2560,Z6193,Z2560,Z2560⟩,⟨Z3489,Z7510,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,Z7761,(R u4 Z156 4)⟩,⟨Z1096,Z4702,Z1096,Z1096⟩,⟨(R u68 Z1862 68),(R Z5326 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z6594,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z4799 u78 78) u91 91),Z1299,Z1299⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5680 u109 109) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),Z6876,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4096 u15 15) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R Z4893 u78 78),Z1478,Z1478⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7172 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z911 u86 86),Z4386,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5086 u86 86),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2634,Z6274,Z2634,Z2634⟩,⟨Z3540,Z7576,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7643,(R u1 Z12 1)⟩,⟨(R Z968 u91 91),Z4530,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1736,(R (R Z5157 u86 86) u109 109),Z1736,Z1736⟩,⟨(R u60 Z2680 60),Z6426,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R Z7842 u64 64),(R u1 Z180 1)⟩,⟨Z1163,(R (R Z4749 u15 15) u78 78),Z1163,Z1163⟩,⟨Z1937,(R Z5413 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2845 117),Z6719,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3995 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1335,(R (R Z4822 u78 78) u120 120),Z1335,Z1335⟩,⟨Z2136,(R Z5737 u112 112),Z2136,Z2136⟩,⟨(R u60 Z3066 60),Z6987,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z639,(R (R Z4173 u86 86) u120 120),Z639,Z639⟩,⟨Z1509,(R (R (R Z4962 u15 15) u91 91) u120 120),Z1509,Z1509⟩,⟨(R (R Z2316 u46 46) u47 47),Z6046,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3376,(R Z7282 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7676,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4594 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,(R (R Z5215 u91 91) u112 112),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6491 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨Z1189,(R (R Z4767 u78 78) u86 86),Z1189,Z1189⟩,⟨(R Z1998 u47 47),(R Z5494 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2926 57),Z6768,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z461,(R Z4028 u78 78),Z461,Z461⟩,⟨Z1367,(R Z4858 u78 78),Z1367,Z1367⟩,⟨Z2176,(R Z5797 u112 112),Z2176,Z2176⟩,⟨(R Z3180 u64 64),(R Z7067 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z742,Z4246,Z742,Z742⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5017 u15 15) u120 120),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),Z6122,(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3425,(R Z7369 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,Z7718,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4658 u112 112) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),(R Z5293 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6538,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,⟨(R u57 Z1244 57),(R Z4785 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2032,(R Z5573 u120 120),Z2032,Z2032⟩,⟨(R u121 Z2944 121),Z6833,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z520,(R (R Z4062 u15 15) u91 91),Z520,Z520⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4877 u78 78) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2221 111),(R Z5838 u112 112),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u111 Z3243 111),Z7123,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4342 u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1599,(R Z5056 u15 15),Z1599,Z1599⟩,⟨Z2599,Z6214,Z2599,Z2599⟩,⟨Z3498,Z7520,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R Z7786 u64 64),(R u68 Z161 68)⟩,⟨Z1130,Z4730,Z1130,Z1130⟩,⟨Z1871,Z5352,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6622,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3973 u15 15) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1307,(R (R Z4804 u78 78) u91 91),Z1307,Z1307⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5689 u112 112) u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2981 121),(R Z6900 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4106 u15 15) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1487,(R (R Z4900 u78 78) u120 120),Z1487,Z1487⟩,⟨Z2247,Z5974,Z2247,Z2247⟩,⟨Z3319,Z7215,Z3319,Z3319⟩⟩,⟨⟨(R Z916 u86 86),(R Z4406 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1659,(R Z5103 u86 86),Z1659,Z1659⟩,⟨Z2646,Z6354,Z2646,Z2646⟩,⟨Z3564,Z7586,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7647,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4548,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1746,(R (R Z5167 u86 86) u109 109),Z1746,Z1746⟩,⟨Z2689,Z6453,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z192 1),Z3800,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,(R (R (R Z4753 u78 78) u86 86) u91 91),Z1169,Z1169⟩,⟨(R u110 Z1955 110),(R (R Z5447 u91 91) u112 112),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2857 u120 120),Z6734,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4008 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z4839 u78 78),Z1339,Z1339⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7015 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4190,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),(R (R Z4975 u15 15) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u110 Z2391 110),Z6061,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,Z7688,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4608 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,Z5234,Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6498,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3841,Z251,Z251⟩,⟨(R u32 Z1197 32),(R Z4772 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2007,(R Z5535 u112 112),Z2007,Z2007⟩,⟨(R u121 Z2930 121),Z6777,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z476,(R (R Z4034 u78 78) u120 120),Z476,Z476⟩,⟨(R u60 Z1398 60),(R Z4862 u78 78),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u110 Z2181 110),Z5802,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u110 Z3196 110),(R Z7106 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u111 Z746 111),Z4274,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1555 32),(R (R Z5035 u15 15) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6138,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,Z7386,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R Z7732 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),(R Z5308 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6549,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨(R u121 Z1270 121),(R Z4790 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z5656 u112 112),Z2042,Z2042⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6843,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z541,(R Z4078 u15 15),Z541,Z541⟩,⟨Z1469,(R (R Z4882 u78 78) u109 109),Z1469,Z1469⟩,⟨Z2225,(R (R Z5843 u112 112) u120 120),Z2225,Z2225⟩,⟨(R u111 Z3247 111),(R Z7136 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4354 u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5064 u86 86),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,Z6246,Z2607,Z2607⟩,⟨Z3505,(R Z7538 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,Z7803,(R u68 Z165 68)⟩,⟨Z1137,(R (R Z4735 u15 15) u78 78),Z1137,Z1137⟩,⟨(R u53 Z1885 53),Z5373,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),Z6634,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3977 u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R (R Z4808 u78 78) u91 91),Z1316,Z1316⟩,⟨(R u57 Z2089 57),(R Z5698 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6953,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4118 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,(R (R Z4907 u15 15) u86 86),Z1497,Z1497⟩,⟨(R u60 Z2256 60),Z5989,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3337,(R Z7226 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z928,Z4418,Z928,Z928⟩,⟨(R u65 Z1689 65),(R Z5114 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6370,Z2659,Z2659⟩,⟨Z3572,Z7599,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7655,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4564 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1761,Z1761⟩,⟨(R (R Z2714 u120 120) u124 124),Z6458,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R (R Z4758 u78 78) u86 86),Z1177,Z1177⟩,⟨(R u110 Z1964 110),(R (R Z5477 u91 91) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R Z2883 u64 64),Z6740,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4018 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R (R Z4845 u78 78) u120 120),Z1347,Z1347⟩,⟨(R Z2161 u46 46),(R Z5769 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4210,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1517,(R (R Z4995 u15 15) u112 112),Z1517,Z1517⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),Z6078,(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,⟨Z3412,Z7344,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7695,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4633 u109 109) u120 120),Z1023,Z1023⟩,⟨Z1815,(R Z5261 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6513,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3860,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4776 u78 78) u109 109),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2012 111),(R Z5555 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2936 121),Z6818,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z490,(R Z4042 u78 78),Z490,Z490⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z4868 u78 78) u109 109),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2197,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2197,Z2197⟩,⟨(R u110 Z3204 110),Z7110,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4298 u120 120),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1562 32),(R (R Z5040 u15 15) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,Z7495,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,(R Z7747 u64 64),(R u4 Z150 4)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨(R u68 Z1854 68),(R Z5318 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z6567 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨(R Z1282 u91 91),(R Z4794 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2053,(R Z5668 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2952 57),(R Z6855 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,(R (R Z4090 u15 15) u109 109),Z546,Z546⟩,⟨Z1473,(R (R Z4887 u78 78) u112 112),Z1473,Z1473⟩,⟨(R u111 Z2232 111),(R Z5852 u112 112),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3259,(R Z7157 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z885,(R Z4366 u91 91),Z885,Z885⟩,⟨(R u32 Z1611 32),(R Z5072 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,Z6256,Z2611,Z2611⟩,⟨Z3530,Z7559,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R Z7811 u64 64),(R u68 Z169 68)⟩,⟨Z1152,(R (R Z4740 u15 15) u78 78),Z1152,Z1152⟩,⟨(R u117 Z1903 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6669 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3987 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R Z4814 u78 78),Z1322,Z1322⟩,⟨(R u57 Z2100 57),(R Z5718 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),Z6969,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4126 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2270,Z6002,Z2270,Z2270⟩,⟨Z3352,(R Z7237 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z940,(R Z4498 u120 120),Z940,Z940⟩,⟨(R u65 Z1703 65),(R (R Z5131 u86 86) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6382,Z2663,Z2663⟩,⟨Z3579,(R Z7622 u64 64),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7638,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R Z4522 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1729,(R (R Z5149 u86 86) u109 109),Z1729,Z1729⟩,⟨(R u60 Z2671 60),Z6418,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3782,(R Z7832 u64 64),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z4745 u15 15) u78 78),Z1160,Z1160⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z6685 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3992 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R (R Z4819 u78 78) u112 112),Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R Z5733 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),Z6980,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4162 u86 86) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1506,(R (R Z4945 u15 15) u112 112),Z1506,Z1506⟩,⟨(R Z2292 u124 124),Z6030,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3372,Z7259,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7666 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4582,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,(R (R Z5189 u86 86) u120 120),Z1770,Z1770⟩,⟨(R u53 Z2721 53),Z6486,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z4763 u78 78) u86 86),Z1182,Z1182⟩,⟨Z1973,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z6752,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,(R Z4025 u78 78),Z440,Z440⟩,⟨Z1363,(R (R Z4852 u78 78) u112 112),Z1363,Z1363⟩,⟨(R u110 Z2173 110),(R (R Z5789 u109 109) u112 112),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7058,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 Z663 16),Z4234,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5014 u15 15) u112 112),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),Z6102,(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3420,Z7356,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,(R Z7704 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4653 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5281 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6533,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3866,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z4782 u78 78),Z1235,Z1235⟩,⟨(R u111 Z2023 111),(R (R Z5568 u112 112) u120 120),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2941 121),(R Z6828 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4048 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z4874 u78 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2216 111),(R (R Z5828 u109 109) u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7118,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4326 u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1593,(R (R Z5047 u15 15) u120 120),Z1593,Z1593⟩,⟨Z2576,Z6202,Z2576,Z2576⟩,⟨Z3491,(R Z7511 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,(R Z7762 u64 64),(R u4 Z157 4)⟩,⟨Z1098,(R Z4714 u120 120),Z1098,Z1098⟩,⟨(R u68 Z1863 68),(R Z5333 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6602,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3898 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R (R Z4801 u78 78) u91 91),Z1300,Z1300⟩,⟨(R Z2078 u112 112),(R (R Z5683 u109 109) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2978 121),(R Z6877 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4098 u15 15),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1479,(R (R Z4894 u78 78) u120 120),Z1479,Z1479⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7176,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4394 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5088 u86 86) u91 91),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩,⟨Z3543,(R Z7577 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7644,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z4538 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1738,(R (R Z5158 u86 86) u112 112),Z1738,Z1738⟩,⟨(R u60 Z2681 60),Z6430,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3787,(R Z7848 u64 64),(R u1 Z181 1)⟩,⟨Z1164,(R (R Z4750 u15 15) u78 78),Z1164,Z1164⟩,⟨(R Z1945 u46 46),(R (R Z5424 u91 91) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),Z6725,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3996 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1336,(R Z4824 u78 78),Z1336,Z1336⟩,⟨Z2138,Z5738,Z2138,Z2138⟩,⟨(R u60 Z3072 60),(R Z6991 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4174 u86 86) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1510,(R (R Z4964 u15 15) u91 91),Z1510,Z1510⟩,⟨(R (R Z2318 u46 46) u47 47),Z6050,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3380,(R Z7292 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7677 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4598,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,(R (R Z5218 u91 91) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R Z6492 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z248,Z3837,Z248,Z248⟩,⟨(R u32 Z1191 32),(R Z4768 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2000,(R (R Z5505 u91 91) u120 120),Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6769,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z462,(R Z4029 u78 78),Z462,Z462⟩,⟨Z1394,(R Z4859 u78 78),Z1394,Z1394⟩,⟨Z2177,(R (R Z5798 u112 112) u120 120),Z2177,Z2177⟩,⟨(R (R Z3181 u46 46) u64 64),Z7084,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z743,Z4250,Z743,Z743⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5020 u15 15),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6126,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3427,(R Z7376 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R Z7722 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4666 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),(R (R Z5294 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6541,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨(R u57 Z1248 57),(R Z4787 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5582 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2945 121),(R Z6838 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R (R Z4064 u15 15) u91 91),Z523,Z523⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4878 u78 78) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2222 111),(R (R Z5839 u112 112) u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3244,Z7126,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4344 u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5058 u86 86) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2600,Z6226,Z2600,Z2600⟩,⟨Z3500,(R Z7521 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7790 u64 64),(R u68 Z162 68)⟩,⟨Z1132,Z4732,Z1132,Z1132⟩,⟨(R u53 Z1874 53),Z5353,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z6626 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z3974 u15 15) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1310,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1310,Z1310⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5691 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2982 121),(R Z6916 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4108 u15 15) u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1490,(R Z4903 u78 78),Z1490,Z1490⟩,⟨(R u60 Z2248 60),Z5978,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨Z917,(R Z4408 u120 120),Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R Z5108 u86 86) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6358,Z2647,Z2647⟩,⟨Z3566,(R Z7587 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7650,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1749,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1749,Z1749⟩,⟨Z2695,Z6454,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z193 1),Z3801,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1172,(R (R Z4754 u78 78) u86 86),Z1172,Z1172⟩,⟨(R u110 Z1959 110),(R (R Z5457 u91 91) u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4011 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z4840 u78 78),Z1340,Z1340⟩,⟨Z2152,(R Z5757 u120 120),Z2152,Z2152⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7021 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4194 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1514 32),(R Z4978 u15 15),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),Z6070,(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3386,Z7333,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7689,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4614,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,Z5247,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6502,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z254,Z3854,Z254,Z254⟩,⟨(R u32 Z1200 32),(R Z4773 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2008 111),(R Z5538 u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2932 121),(R Z6778 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z482,(R (R Z4035 u78 78) u120 120),Z482,Z482⟩,⟨(R u32 Z1399 32),(R Z4863 u78 78),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2186,(R Z5813 u120 120),Z2186,Z2186⟩,⟨(R u110 Z3198 110),Z7107,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4282 u109 109),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1557 32),(R (R Z5036 u15 15) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6140,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,(R Z7387 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,Z7735,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z4676,Z1079,Z1079⟩,⟨(R u68 Z1848 68),(R Z5309 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6550,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨(R u121 Z1271 121),(R (R Z4791 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z5657,Z2044,Z2044⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6846,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4080 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1470,(R (R Z4883 u78 78) u112 112),Z1470,Z1470⟩,⟨(R u111 Z2226 111),(R Z5845 u112 112),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u111 Z3254 111),Z7139,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z864,(R (R Z4356 u91 91) u120 120),Z864,Z864⟩,⟨(R u32 Z1607 32),(R (R Z5065 u86 86) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2608,Z6250,Z2608,Z2608⟩,⟨Z3506,Z7540,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3759,Z7806,(R u68 Z166 68)⟩,⟨Z1143,(R (R (R Z4736 u15 15) u78 78) u91 91),Z1143,Z1143⟩,⟨(R u53 Z1888 53),(R Z5375 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),Z6646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3978 u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1317,Z1317⟩,⟨(R u57 Z2093 57),(R Z5704 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6958 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4120 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,(R (R Z4909 u15 15) u86 86),Z1498,Z1498⟩,⟨(R u60 Z2259 60),Z5990,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,Z7228,Z3339,Z3339⟩⟩,⟨⟨Z932,Z4470,Z932,Z932⟩,⟨(R u65 Z1692 65),(R Z5127 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6377,Z2660,Z2660⟩,⟨Z3574,(R Z7604 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7658,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4566,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1762,(R (R Z5176 u86 86) u112 112),Z1762,Z1762⟩,⟨(R Z2715 u120 120),Z6462,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R (R Z4759 u78 78) u86 86),Z1178,Z1178⟩,⟨(R u110 Z1965 110),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2885 u64 64),Z6741,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4020 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z4848 u78 78),Z1349,Z1349⟩,⟨(R u110 Z2163 110),(R (R Z5770 u112 112) u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7042,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 Z655 16),Z4212,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1518,(R (R Z4998 u15 15) u120 120),Z1518,Z1518⟩,⟨(R u111 Z2444 111),Z6082,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3413,Z7345,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3689,(R Z7696 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4634 u109 109) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,(R Z5264 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z6514,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3861,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z4777 u78 78) u112 112),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2013,(R (R Z5559 u109 109) u112 112),Z2013,Z2013⟩,⟨(R u121 Z2937 121),Z6819,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4043 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u60 Z1409 60),(R (R Z4869 u78 78) u112 112),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2198,(R (R Z5821 u109 109) u112 112),Z2198,Z2198⟩,⟨Z3206,Z7112,Z3206,Z3206⟩⟩,⟨⟨(R u111 Z751 111),Z4306,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1564,(R (R Z5041 u15 15) u112 112),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6162,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7501,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,(R Z7753 u64 64),(R u4 Z153 4)⟩,⟨Z1090,Z4692,Z1090,Z1090⟩,⟨(R u68 Z1857 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R Z6568 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1288,(R (R Z4795 u78 78) u120 120),Z1288,Z1288⟩,⟨Z2055,Z5670,Z2055,Z2055⟩,⟨(R u57 Z2953 57),(R Z6862 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4092 u15 15) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,(R (R Z4888 u78 78) u112 112),Z1474,Z1474⟩,⟨(R u111 Z2233 111),Z5855,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7162 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z887,Z4374,Z887,Z887⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5074 u86 86),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2613,Z6262,Z2613,Z2613⟩,⟨Z3531,(R Z7566 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R Z7817 u64 64),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z4741 u15 15) u78 78),Z1153,Z1153⟩,⟨(R u117 Z1907 117),(R Z5397 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z6670 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3988 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R Z4815 u78 78),Z1325,Z1325⟩,⟨(R u57 Z2102 57),(R Z5721 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3012 57),(R Z6970 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R (R Z4130 u86 86) u91 91),Z599,Z599⟩,⟨(R u32 Z1502 32),(R (R Z4920 u15 15) u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2272,Z6006,Z2272,Z2272⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩,⟨⟨Z941,Z4506,Z941,Z941⟩,⟨Z1706,(R (R Z5134 u86 86) u120 120),Z1706,Z1706⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,⟨Z3589,Z7633,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7641,(R u1 Z8 1)⟩,⟨Z966,(R Z4526 u112 112),Z966,Z966⟩,⟨Z1734,(R (R Z5150 u86 86) u112 112),Z1734,Z1734⟩,⟨(R u60 Z2675 60),Z6422,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z175,Z3783,Z7835,Z175⟩,⟨Z1161,(R (R Z4746 u15 15) u78 78),Z1161,Z1161⟩,⟨Z1928,(R Z5404 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R Z6686 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3993 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1331,(R Z4820 u78 78),Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R (R Z5734 u112 112) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R Z6981 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4164 u86 86) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1507,(R (R Z4952 u15 15) u91 91),Z1507,Z1507⟩,⟨(R (R Z2293 u112 112) u124 124),Z6034,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3373,(R Z7271 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7672 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4586,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1777,(R Z5201 u112 112),Z1777,Z1777⟩,⟨(R u53 Z2722 53),(R Z6489 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3832,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1977,(R (R Z5492 u91 91) u112 112),Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z6763 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z453,(R Z4026 u78 78),Z453,Z453⟩,⟨Z1364,(R (R Z4855 u78 78) u120 120),Z1364,Z1364⟩,⟨(R u110 Z2174 110),(R (R Z5792 u109 109) u120 120),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3158,Z7062,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z664 16),(R Z4238 u120 120),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5015 u15 15),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),Z6106,(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3422,Z7357,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,(R Z7711 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4654 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R (R Z5285 u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z6534,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z3868,Z304,Z304⟩,⟨(R u57 Z1239 57),(R Z4783 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,(R Z5570 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2942 121),Z6829,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R (R Z4052 u15 15) u86 86),Z517,Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4875 u78 78),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2219,(R (R Z5833 u109 109) u120 120),Z2219,Z2219⟩,⟨(R (R Z3235 u47 47) u64 64),Z7119,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z4330 u91 91),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1594,(R (R Z5052 u15 15) u120 120),Z1594,Z1594⟩,⟨Z2581,Z6206,Z2581,Z2581⟩,⟨Z3493,Z7512,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R Z7768 u64 64),(R u4 Z158 4)⟩,⟨Z1100,(R Z4716 u120 120),Z1100,Z1100⟩,⟨(R u68 Z1864 68),(R Z5336 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6606,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3950,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1302,(R (R Z4802 u78 78) u91 91),Z1302,Z1302⟩,⟨(R Z2079 u120 120),(R Z5687 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2979 121),(R Z6883 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4102 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z4897 u78 78),Z1481,Z1481⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7187 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z914,(R Z4396 u112 112),Z914,Z914⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5090 u86 86) u91 91),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2639,(R Z6290 u64 64),Z2639,Z2639⟩,⟨Z3550,Z7579,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7645,(R u1 Z14 1)⟩,⟨Z970,(R Z4540 u120 120),Z970,Z970⟩,⟨Z1743,(R (R Z5161 u86 86) u120 120),Z1743,Z1743⟩,⟨(R u60 Z2683 60),Z6442,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3789,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,(R (R Z4751 u78 78) u86 86),Z1165,Z1165⟩,⟨(R Z1948 u46 46),(R Z5430 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6730 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4005 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1337,(R Z4825 u78 78),Z1337,Z1337⟩,⟨Z2140,(R Z5743 u120 120),Z2140,Z2140⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7000 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4176 u86 86) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1511 32),(R (R Z4965 u15 15) u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6054,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3382,Z7330,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7681 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4599,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R Z5221 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6493,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z249,Z3839,Z249,Z249⟩,⟨(R u32 Z1193 32),(R (R Z4769 u78 78) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2001 u47 47),Z5522,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),Z6773,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z464,(R Z4032 u78 78),Z464,Z464⟩,⟨(R u32 Z1395 32),(R (R Z4860 u78 78) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2178,(R Z5800 u112 112),Z2178,Z2178⟩,⟨(R (R Z3182 u46 46) u64 64),Z7087,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4254 u91 91),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1553,(R (R (R Z5029 u15 15) u109 109) u112 112),Z1553,Z1553⟩,⟨(R u16 Z2472 16),Z6129,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3428,Z7381,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3715,Z7725,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4670 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),(R Z5296 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6545,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z3876,Z321,Z321⟩,⟨(R u57 Z1250 57),(R Z4788 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2035,(R Z5583 u120 120),Z2035,Z2035⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z532,(R Z4066 u15 15),Z532,Z532⟩,⟨Z1447,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1447,Z1447⟩,⟨Z2223,(R Z5841 u112 112),Z2223,Z2223⟩,⟨(R u111 Z3245 111),(R Z7127 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4346 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5061 u86 86),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2601,(R Z6230 u64 64),Z2601,Z2601⟩,⟨Z3501,(R Z7530 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,Z7801,(R u68 Z163 68)⟩,⟨Z1134,(R (R (R Z4733 u15 15) u78 78) u86 86),Z1134,Z1134⟩,⟨(R u53 Z1877 53),(R Z5356 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2785 117),(R Z6628 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z3975 u15 15) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1311,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1311,Z1311⟩,⟨Z2083,(R Z5692 u112 112),Z2083,Z2083⟩,⟨Z2999,Z6930,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4114 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z4904 u15 15) u86 86),Z1495,Z1495⟩,⟨Z2253,Z5982,Z2253,Z2253⟩,⟨Z3323,Z7221,Z3323,Z3323⟩⟩,⟨⟨Z922,Z4414,Z922,Z922⟩,⟨(R u1 Z1672 1),(R (R Z5111 u86 86) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,Z6361,Z2648,Z2648⟩,⟨Z3568,Z7592,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3625,(R Z7651 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4554,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1755,(R (R Z5170 u86 86) u109 109),Z1755,Z1755⟩,⟨Z2696,Z6455,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z202 65),Z3803,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1173,(R (R Z4756 u78 78) u86 86),Z1173,Z1173⟩,⟨(R u110 Z1961 110),(R (R Z5466 u91 91) u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2880 u64 64),Z6737,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4014 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,(R (R Z4842 u78 78) u112 112),Z1344,Z1344⟩,⟨(R Z2157 u46 46),(R (R Z5761 u109 109) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7026 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4198,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1515 32),(R Z4991 u15 15),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),Z6074,(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3388,(R Z7342 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7691,Z35⟩,⟨(R u68 Z1016 68),(R (R Z4622 u109 109) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1813,Z5248,Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z6506,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z258,Z3858,Z258,Z258⟩,⟨Z1205,(R Z4774 u78 78),Z1205,Z1205⟩,⟨Z2010,(R Z5544 u112 112),Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R Z6805 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4036 u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z4864 u78 78) u120 120),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2189,(R (R Z5817 u109 109) u112 112),Z2189,Z2189⟩,⟨(R u110 Z3200 110),Z7108,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z748,Z4290,Z748,Z748⟩,⟨(R u32 Z1558 32),(R (R Z5037 u15 15) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6142,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3445,(R Z7391 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,Z7736,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z4678 u120 120),Z1082,Z1082⟩,⟨(R u68 Z1851 68),(R Z5316 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z6561,Z2753,Z2753⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨(R u121 Z1279 121),(R (R Z4792 u78 78) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z5662,Z2047,Z2047⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6847 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4082 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1471,(R (R Z4884 u78 78) u112 112),Z1471,Z1471⟩,⟨(R u111 Z2228 111),(R (R Z5848 u112 112) u120 120),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u111 Z3256 111),(R Z7144 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z879,(R Z4362 u91 91),Z879,Z879⟩,⟨(R u32 Z1608 32),(R (R Z5066 u86 86) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2609,Z6253,Z2609,Z2609⟩,⟨Z3527,Z7541,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3760,(R Z7807 u64 64),(R u68 Z167 68)⟩,⟨Z1146,(R (R Z4737 u15 15) u78 78),Z1146,Z1146⟩,⟨(R u53 Z1891 53),(R Z5383 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),Z6654,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3980 u78 78) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,(R (R Z4811 u78 78) u91 91),Z1319,Z1319⟩,⟨(R u57 Z2095 57),(R Z5710 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6964,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4122 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,(R (R Z4911 u15 15) u86 86),Z1499,Z1499⟩,⟨(R u60 Z2261 60),Z5992,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3341,Z7230,Z3341,Z3341⟩⟩,⟨⟨Z935,(R Z4486 u112 112),Z935,Z935⟩,⟨(R u65 Z1698 65),(R Z5128 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6378,Z2661,Z2661⟩,⟨Z3575,(R Z7617 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7659 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4567,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1763,(R (R Z5177 u86 86) u112 112),Z1763,Z1763⟩,⟨(R Z2716 u124 124),Z6469,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1179,Z1179⟩,⟨(R u110 Z1967 110),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2914 57),Z6742,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4022 u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,(R Z4849 u78 78),Z1355,Z1355⟩,⟨Z2164,(R Z5772 u112 112),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,Z4220,Z657,Z657⟩,⟨Z1519,(R (R Z5005 u15 15) u112 112),Z1519,Z1519⟩,⟨(R u111 Z2445 111),Z6094,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3415,Z7347,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,Z7699,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4642 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1818,Z5267,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6526,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3862,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4778 u78 78),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2018 111),(R (R Z5562 u109 109) u120 120),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2938 121),Z6823,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4044 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z4870 u78 78),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R Z2210 u47 47),(R (R Z5822 u109 109) u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7113,Z3211,Z3211⟩⟩,⟨⟨(R Z752 u80 80),Z4310,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1566,(R Z5042 u15 15),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7502,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,Z7754,(R u4 Z154 4)⟩,⟨Z1093,(R Z4694 u120 120),Z1093,Z1093⟩,⟨(R u68 Z1859 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6570,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1294,(R Z4797 u78 78),Z1294,Z1294⟩,⟨Z2056,Z5671,Z2056,Z2056⟩,⟨(R u57 Z2955 57),(R Z6868 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4094 u15 15) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1475,(R Z4889 u78 78),Z1475,Z1475⟩,⟨(R u111 Z2234 111),(R Z5859 u120 120),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7165,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z888,Z4378,Z888,Z888⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5081 u86 86) u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2621,Z6266,Z2621,Z2621⟩,⟨Z3534,Z7567,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,Z7821,(R u68 Z171 68)⟩,⟨Z1154,(R (R Z4742 u15 15) u78 78),Z1154,Z1154⟩,⟨(R u117 Z1909 117),(R (R Z5399 u112 112) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z6671 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z3989 u78 78) u91 91),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1326,(R Z4816 u78 78),Z1326,Z1326⟩,⟨(R u121 Z2112 121),(R (R Z5725 u109 109) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3013 57),Z6972,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z609,(R Z4134 u86 86),Z609,Z609⟩,⟨(R u32 Z1503 32),(R (R Z4930 u15 15) u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6010,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3355,(R Z7247 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z942,Z4510,Z942,Z942⟩,⟨Z1712,(R Z5136 u86 86),Z1712,Z1712⟩,⟨Z2666,(R Z6398 u64 64),Z2666,Z2666⟩,⟨Z3591,Z7634,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36971 ok36971)
