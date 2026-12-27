import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s13584 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 999913476552523798) (lf 155653) (lf 155653)) (lf 103366241058964) (lf 16980484301) (lf 8456552476)) (node (node (lf 9887797112474236461060) (lf 999913477223612448) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 918844288368394372) (lf 3195149) (lf 131953878614128)) (node (node (lf 14563877015) (lf 7969930296323065118788) (lf 14563877015) (lf 14563877015)) (lf 62128917192777) (lf 3359091) (lf 5682263785514463297550)) (node (lf 11879653541) (lf 193520556769312) (lf 131950455947350) (lf 7969687075554907602964))) (node (node (node (lf 7158066364012550996100) (lf 6789149501329412243482) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1515701) (lf 132507191877809) (lf 102266259308590)) (node (node (lf 3288604689) (lf 14765293604) (lf 3288604689) (lf 3288604689)) (lf 5436416069) (lf 3211553) (lf 1135030259721961558)) (node (node (lf 15944730714125) (lf 14899937368) (lf 15944730714125) (lf 15944730714125)) (lf 48933972254741) (lf 3383707) (lf 7010456380421731205134)) (node (lf 12685025421) (lf 827491) (lf 98961684070428) (lf 7010501419716539875348))) (node (node (node (lf 1630343) (lf 114359544709146) (lf 1630343) (lf 1630343)) (lf 16980091061) (lf 7852564565) (lf 112162668986444)) (node (node (lf 10134659219) (lf 104465416306736) (lf 10134659219) (lf 10134659219)) (lf 1663051) (lf 3260743) (lf 999880490532110348)) (node (lf 4228079631) (lf 15034163400) (lf 95666572017710) (lf 91268994875406)) (node (lf 105015240155303) (lf 66528037642281) (lf 112155823800348) (lf 7969930269934786052116))) (node (node (node (lf 1138699) (lf 96767761055776) (lf 1138699) (lf 1138699)) (lf 12416589985) (lf 139104060407996) (lf 119859250708570)) (node (node (lf 10256777027746147745798) (lf 104466221613116) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 114912724033677) (lf 3539291) (lf 999887087601975308)) (node (lf 8412526037914533249156) (lf 122060556427418) (lf 12483338360) (lf 999913476015652878)) (node (lf 16174686383) (lf 1663147) (lf 131948912214044) (lf 6789122477532624715798)))) (node (node (node (node (lf 548871) (lf 14899396630) (lf 548871) (lf 548871)) (lf 12416508055) (lf 7584210991) (lf 8456699932)) (node (node (lf 783705509597364358) (lf 14765260832) (lf 783705509597364358) (lf 783705509597364358)) (lf 1026932878649892996) (lf 3195157) (lf 1135019264605880396)) (node (node (lf 12416458905) (lf 118760409858116) (lf 12416458905) (lf 12416458905)) (lf 132506252353737) (lf 3408249) (lf 81373390077966)) (node (lf 1433771) (lf 123710025212065) (lf 1135032459349426276) (lf 6051252713483388846100))) (node (node (node (lf 565253) (lf 999900282681229338) (lf 565253) (lf 565253)) (lf 103916399583387) (lf 1085498367919390896) (lf 9298167915131978907694)) (node (node (lf 10805715087) (lf 8560081975002093977638) (lf 10805715087) (lf 10805715087)) (lf 7047094345) (lf 3309861) (lf 1135026961187274842)) (node (lf 33537319477269) (lf 48934106488855) (lf 3506559) (lf 999883789201260558)) (node (lf 846773498378748044) (lf 107598678076773038304280612) (lf 98964502642716) (lf 7969786154746709934100))) (node (node (node (lf 1187975) (lf 14899429402) (lf 1187975) (lf 1187975)) (lf 1564859) (lf 1693419988130267192) (lf 123157785346132)) (node (node (lf 46731190542357) (lf 118759067680816) (lf 46731190542357) (lf 46731190542357)) (lf 13758980291) (lf 3457359) (lf 6125012663782550487052)) (node (lf 1318945) (lf 123159866572952) (lf 1135002772535476270) (lf 7305739393590442262542)) (node (lf 131403519221903) (lf 131957033566376) (lf 1080976068271767580) (lf 14765162516))) (node (node (node (lf 10403029131) (lf 101165807632416) (lf 10403029131) (lf 10403029131)) (lf 104465954111648) (lf 210015244730430) (lf 123157785542752)) (node (node (lf 2214797335) (lf 118759872987196) (lf 2214797335) (lf 2214797335)) (lf 8707854109071898132676) (lf 3440993) (lf 990895281510252556)) (node (lf 3288670247) (lf 139103322218715) (lf 12483280903) (lf 14765113358)) (node (lf 1974449) (lf 8389533805) (lf 131948912230428) (lf 7969714098252183502870)))) (node (node (node (node (lf 1204359) (lf 6936696432321592819738) (lf 1204359) (lf 1204359)) (lf 1564823) (lf 16175194287) (lf 102266258964526)) (node (node (lf 1187857) (lf 8560081973902582349860) (lf 1187857) (lf 1187857)) (lf 109964519030918) (lf 3162391) (lf 119854821228628)) (node (node (lf 6107144219) (lf 14765572166) (lf 6107144219) (lf 6107144219)) (lf 1080978823225868432) (lf 3219847) (lf 7010438366023221690382)) (node (lf 12550758563) (lf 123709890961617) (lf 1135039056419192944) (lf 6936696429023057936404))) (node (node (node (lf 1613957) (lf 103364428267546) (lf 1613957) (lf 1613957)) (lf 103366643761306) (lf 13651140117477859147826) (lf 1008908583192756276)) (node (node (lf 11879456909) (lf 103365233573926) (lf 11879456909) (lf 11879456909)) (lf 14564270279) (lf 3211577) (lf 5682263784414951669772)) (node (lf 2214813719) (lf 53332287348821) (lf 8455946245) (lf 7674566188674247294990)) (node (lf 1062952877562298508) (lf 129757943210148) (lf 119859250413596) (lf 7010609506107596963860))) (node (node (node (lf 1646725) (lf 7305649331493499338784) (lf 1646725) (lf 1646725)) (lf 12819341497) (lf 1007707) (lf 12483280980)) (node (node (lf 83418980840614172431630340) (lf 7010609525898806263864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 981896882577490058) (lf 3424599) (lf 990876589812301836)) (node (lf 15100813457) (lf 1558312547387064346) (lf 98964973010996) (lf 103363622961166)) (node (lf 7010555477762724118670) (lf 893027) (lf 5637783580) (lf 6493947550754970746902))) (node (node (node (lf 11476787339) (lf 103364830920736) (lf 11476787339) (lf 11476787339)) (lf 13356277955) (lf 3514795) (lf 1080989267377651812)) (node (node (lf 3825410069) (lf 999906882167013438) (lf 3825410069) (lf 3825410069)) (lf 8707854109071898083468) (lf 3424613) (lf 999903580276637708)) (node (lf 3825541157) (lf 138553297944780) (lf 123154362794062) (lf 5903633724897170210836)) (node (lf 33538930286613) (lf 8389501005) (lf 1080983764853276700) (lf 96767089967126)))) (node (node (node (node (lf 1597579) (lf 990879889286758426) (lf 1597579) (lf 1597579)) (lf 66524279119913) (lf 13577312605488510992464) (lf 1008908582790103086)) (node (node (lf 5435957263) (lf 7010609514903689986084) (lf 5435957263) (lf 5435957263)) (lf 4899528773) (lf 3490077) (lf 131949449314388)) (node (node (lf 119859250946186) (lf 118761215164496) (lf 119859250946186) (lf 119859250946186)) (lf 5839167571) (lf 3441021) (lf 999881590177972238)) (node (lf 12684976269) (lf 8302034753247350751392) (lf 138547391611004) (lf 990879888884105236))) (node (node (node (lf 581639) (lf 7969885237237047148570) (lf 581639) (lf 581639)) (lf 12685107381) (lf 8121131061) (lf 102266662010932)) (node (node (lf 14027202705) (lf 101166881374256) (lf 14027202705) (lf 14027202705)) (lf 15638012101) (lf 3350935) (lf 6936642381429482881036)) (node (lf 4228128791) (lf 66526426865737) (lf 102266259431470) (lf 87970459942926)) (node (lf 26941189316623) (lf 62129454243941) (lf 12483231772) (lf 103364025614356))) (node (node (node (lf 1384601) (lf 6789194540624220913696) (lf 1384601) (lf 1384601)) (lf 12819308705) (lf 1711436586065690684) (lf 119859250511962)) (node (node (lf 810731505810817156) (lf 14765457464) (lf 810731505810817156) (lf 810731505810817156)) (lf 12249124497688531386380) (lf 3359067) (lf 6936696424625011425292)) (node (lf 1351717) (lf 122610379350171) (lf 12483354710) (lf 104463134605326)) (node (lf 1450033) (lf 1941707) (lf 8053702684) (lf 990876590483390486))) (node (node (node (lf 1155085) (lf 7674737335355692335136) (lf 1155085) (lf 1155085)) (lf 55531042086981) (lf 3227913) (lf 138550948364390)) (node (node (lf 5973155865) (lf 14765506622) (lf 5973155865) (lf 5973155865)) (lf 1712209) (lf 3408241) (lf 14765096972)) (node (lf 7046897705) (lf 1835231) (lf 131950321729620) (lf 5903651739295679725588)) (node (lf 101716973625493) (lf 1974509) (lf 1135030259721961500) (lf 103364159832086))))) (node (node (node (node (node (lf 548869) (lf 114359276273686) (lf 548869) (lf 548869)) (lf 12819308711) (lf 2072813) (lf 1135039055815114780)) (node (node (lf 918813498284261508) (lf 114359947362336) (lf 918813498284261508) (lf 918813498284261508)) (lf 8412634141899923931268) (lf 3244301) (lf 138550948364408)) (node (node (lf 10805780629) (lf 8560226106682844512324) (lf 10805780629) (lf 10805780629)) (lf 123709085556937) (lf 3424627) (lf 5903624714399380570126)) (node (lf 15637749925) (lf 193520556703776) (lf 138547391594582) (lf 990876590349172756))) (node (node (node (lf 106501) (lf 7969786158045244817434) (lf 106501) (lf 106501)) (lf 1515689) (lf 132507057660081) (lf 1135009372356706350)) (node (node (lf 5436088337) (lf 14899511332) (lf 5436088337) (lf 5436088337)) (lf 5973286981) (lf 3244321) (lf 1135039055815114838)) (node (node (lf 33537051025429) (lf 1818844) (lf 33537051025429) (lf 33537051025429)) (lf 12544308436063486623812) (lf 3408255) (lf 7674539167076483022862)) (node (lf 15906250893) (lf 1876069) (lf 981883680853491740) (lf 7231862348601457147924))) (node (node (node (lf 335879) (lf 999917874867535898) (lf 335879) (lf 335879)) (lf 2072765) (lf 7852564533) (lf 112162669117516)) (node (node (lf 10403094675) (lf 107763951239216) (lf 10403094675) (lf 10403094675)) (lf 5302231115) (lf 3342663) (lf 81373255860236)) (node (lf 4228046863) (lf 123159866572952) (lf 1026916381478387758) (lf 7674638246268285353998)) (node (lf 97318524477583) (lf 132506789388489) (lf 112155958018076) (lf 114359142055956))) (node (node (node (lf 1006739467) (lf 7305739403486046912544) (lf 1006739467) (lf 1006739467)) (lf 104466222612656) (lf 139104060407996) (lf 1026943872825852000)) (node (node (lf 83573018345606) (lf 107764756545596) (lf 83573018345606) (lf 83573018345606)) (lf 130306960662733) (lf 3318163) (lf 87970325725196)) (node (lf 11745435815) (lf 120960977551514) (lf 138550948438140) (lf 114358739402766)) (node (lf 11879702697) (lf 130857723052202) (lf 8053751836) (lf 6936696430122569564182)))) (node (node (node (node (lf 548875) (lf 127553416003606) (lf 548875) (lf 548875)) (lf 1515687) (lf 8523735143) (lf 138546921832476)) (node (node (lf 79174434898054) (lf 14899478560) (lf 79174434898054) (lf 79174434898054)) (lf 56630687948871) (lf 3277077) (lf 138546787287118)) (node (node (lf 14563942553) (lf 14765555780) (lf 14563942553) (lf 14563942553)) (lf 132506252353681) (lf 3424633) (lf 5682272792713718054926)) (node (lf 1532075) (lf 123710025179345) (lf 125353252077668) (lf 6125039689778361270292))) (node (node (node (lf 1155205) (lf 7010609509406131847194) (lf 1155205) (lf 1155205)) (lf 105015911211163) (lf 1085498367650955440) (lf 1135002771931463726)) (node (node (lf 11879456911) (lf 96768163708966) (lf 11879456911) (lf 11879456911)) (lf 7047159881) (lf 3211569) (lf 1135030259856408672)) (node (lf 33537319477261) (lf 1540279456911474758) (lf 95666437472284) (lf 84671925010446)) (node (lf 1062952877965000868) (lf 107598678076771388835266596) (lf 12482887708) (lf 96766955749396))) (node (node (node (lf 1253511) (lf 127553684439066) (lf 1253511) (lf 1253511)) (lf 12819325103) (lf 1693419988130136120) (lf 12483084372)) (node (node (lf 46732801187861) (lf 14765391920) (lf 46732801187861) (lf 46732801187861)) (lf 14698520779) (lf 3490127) (lf 6493947545257412608012)) (node (lf 6509830173) (lf 123159866572952) (lf 95666438127662) (lf 7674674275065304383502)) (node (lf 105015105904783) (lf 131957033337000) (lf 112158239719452) (lf 14899380244))) (node (node (node (lf 11476770955) (lf 7010609512704666730528) (lf 11476770955) (lf 11476770955)) (lf 103366442483872) (lf 1720444884832075838) (lf 1135030263882940512)) (node (node (lf 3825410071) (lf 14765490236) (lf 3825410071) (lf 3825410071)) (lf 8117504253868195217548) (lf 3514795) (lf 999902480764993548)) (node (lf 3825541159) (lf 139103322218701) (lf 112159246434380) (lf 14899331086)) (node (lf 1482805) (lf 7584194637) (lf 8053768220) (lf 990879889018322966)))) (node (node (node (node (lf 1335431) (lf 7010483408616565243930) (lf 1335431) (lf 1335431)) (lf 1368215) (lf 16108085422) (lf 102266259013678)) (node (node (lf 1140973581) (lf 96768029491236) (lf 1140973581) (lf 1140973581)) (lf 13423403142) (lf 3211543) (lf 1135026961187029076)) (node (node (lf 102264984453258) (lf 14899789894) (lf 102264984453258) (lf 102264984453258)) (lf 1080987069898653840) (lf 3375485) (lf 7305586271203111387150)) (node (lf 12550758539) (lf 123709890961569) (lf 131950321844336) (lf 7305631310497920057364))) (node (node (node (lf 122887) (lf 7969849208440028119066) (lf 122887) (lf 122887)) (lf 104466155389082) (lf 8389599349) (lf 102266661814324)) (node (node (lf 14026940557) (lf 990896382766727206) (lf 14026940557) (lf 14026940557)) (lf 15638012103) (lf 3227961) (lf 5903624713299868942348)) (node (lf 2214813711) (lf 66526426882133) (lf 8455946247) (lf 7969714093854136991758)) (node (lf 1062952877964951692) (lf 1062977070777794724) (lf 123157785346076) (lf 990895282047123476))) (node (node (node (lf 1253521) (lf 7674584212968361459744) (lf 1253521) (lf 1253521)) (lf 12819341489) (lf 1711436586065756268) (lf 123157785346134)) (node (node (lf 83418980840616371656237060) (lf 103366441533496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1679437) (lf 3178841) (lf 84671790792716)) (node (lf 123156108083344) (lf 1558312547386998810) (lf 112162669371468) (lf 7969849201842958352398)) (node (lf 8781505959783715651750) (lf 893003) (lf 5772001308) (lf 6936669408524805292054))) (node (node (node (lf 13624270987) (lf 7969849211738563002400) (lf 13624270987) (lf 13624270987)) (lf 13624713411) (lf 3383707) (lf 125356808847460)) (node (node (lf 5972893717) (lf 999907981678657598) (lf 5972893717) (lf 5972893717)) (lf 44535523106831) (lf 3457381) (lf 104463000387596)) (node (lf 7046766629) (lf 138553499295948) (lf 9060679758) (lf 6789077440436839301140)) (node (lf 31339638464533) (lf 16175177957) (lf 119854821228572) (lf 7674674279463350894614)))) (node (node (node (node (lf 1335443) (lf 999887088541499418) (lf 1335443) (lf 1335443)) (lf 1405154423310975000) (lf 13577312605488510992432) (lf 1026922981299617838)) (node (node (lf 2214731789) (lf 103365099356196) (lf 2214731789) (lf 2214731789)) (lf 5436416071) (lf 3522845) (lf 1135039055815114836)) (node (node (lf 18143888236565) (lf 14765654096) (lf 18143888236565) (lf 18143888236565)) (lf 6107603027) (lf 3473789) (lf 82472901722126)) (node (lf 12685025445) (lf 1013431976714764448) (lf 102266258702364) (lf 999887088138846228))) (node (node (node (lf 1171591) (lf 999907979262738458) (lf 1171591) (lf 1171591)) (lf 1548475) (lf 8389566565) (lf 981883683269722164)) (node (node (lf 1204243) (lf 103365904662576) (lf 1204243) (lf 1204243)) (lf 14564335817) (lf 3547567) (lf 7231790286609372577804)) (node (lf 4228128783) (lf 66526963769417) (lf 95666437734446) (lf 7305649321597894688782)) (node (lf 34637904994319) (lf 66528037642343) (lf 138550948364316) (lf 990896381558767636))) (node (node (node (lf 1646745) (lf 7674638256163890004000) (lf 1646745) (lf 1646745)) (lf 12819243169) (lf 16980476124) (lf 1080983769819512922)) (node (node (lf 98966046916740) (lf 14899675192) (lf 98966046916740) (lf 98966046916740)) (lf 12249124496039062568972) (lf 3391835) (lf 7674566187574735667212)) (node (lf 10773132748219717271556) (lf 121510733373595) (lf 119859250765914) (lf 107761669537806)) (node (lf 1369121227842846736) (lf 1941675) (lf 138546787237916) (lf 999883789738131478))) (node (node (node (lf 9887580933094851559428) (lf 7969885240535582031904) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 97926090784102505085681668) (lf 3260681) (lf 12483280998)) (node (node (lf 10268893333) (lf 14899724350) (lf 10268893333) (lf 10268893333)) (lf 62127843434573) (lf 3441009) (lf 14899314700)) (node (lf 11342766245) (lf 1827034) (lf 8926462036) (lf 6125012668180596998164)) (node (lf 103366442524836) (lf 16980484325) (lf 125352782102556) (lf 999903580947726358))))) (node (node (node (node (node (lf 90119) (lf 118757322850326) (lf 90119) (lf 90119)) (lf 12819308695) (lf 1941709) (lf 131949851967516)) (node (node (lf 1171471) (lf 999917875270189088) (lf 1171471) (lf 1171471)) (lf 1026930679425286276) (lf 3260685) (lf 138550948380796)) (node (node (lf 12416393365) (lf 999917877686108228) (lf 12416393365) (lf 12416393365)) (lf 132506252353741) (lf 3252619) (lf 7305577264003856629774)) (node (lf 15637815465) (lf 123710025212121) (lf 9060728918) (lf 999883789603913748))) (node (node (node (lf 172037) (lf 999895884634652698) (lf 172037) (lf 172037)) (lf 1515673) (lf 132506789224625) (lf 102266259357742)) (node (node (lf 5436219409) (lf 6789194543922755797030) (lf 5436219409) (lf 5436219409)) (lf 7047028805) (lf 3195173) (lf 9298185953719744233562)) (node (node (lf 33537051025421) (lf 15571058792) (lf 33537051025421) (lf 33537051025421)) (lf 12544308436063486623764) (lf 3441023) (lf 7969687072256372719630)) (node (lf 12684927117) (lf 57731139018789) (lf 1026919677798285340) (lf 8560027921910960783380))) (node (node (node (lf 598057) (lf 118757591285786) (lf 598057) (lf 598057)) (lf 1564735) (lf 66527500640313) (lf 12483084366)) (node (node (lf 10403111059) (lf 108863462883376) (lf 10403111059) (lf 10403111059)) (lf 6107537483) (lf 3457357) (lf 82472767504396)) (node (lf 1288047087359016974) (lf 15034163352) (lf 1080959577006932014) (lf 990888684574605326)) (node (lf 131403519221927) (lf 132506789388457) (lf 981896874993221660) (lf 999917874464882708))) (node (node (node (lf 1812045835) (lf 7674674284960909033504) (lf 1812045835) (lf 1812045835)) (lf 104466222612640) (lf 210015244730478) (lf 123157785395296)) (node (node (lf 1253401) (lf 108864268189756) (lf 1253401) (lf 1253401)) (lf 121510062301325) (lf 3375457) (lf 7674638245168773726220)) (node (lf 783718705347707014) (lf 122060489179290) (lf 138550948454524) (lf 999917874062229518)) (node (lf 16174686383) (lf 1941613) (lf 138546787287068) (lf 7010483406417541988374)))) (node (node (node (node (lf 548883) (lf 6125039693076896153626) (lf 548883) (lf 548883)) (lf 1515671) (lf 8523735119) (lf 837768498414780462)) (node (node (lf 95667176464518) (lf 127554087092256) (lf 95667176464518) (lf 95667176464518)) (lf 98530627489893313900199942) (lf 3293461) (lf 1135030259721961550)) (node (node (lf 14564139161) (lf 14899773508) (lf 14564139161) (lf 14564139161)) (lf 1080987069898653896) (lf 3449251) (lf 5903633721598635327502)) (node (lf 1400971) (lf 123710025179297) (lf 8926462054) (lf 6493974571253223391252))) (node (node (node (lf 1220741) (lf 990895282449776666) (lf 1220741) (lf 1220741)) (lf 104466222637226) (lf 1085497268139327664) (lf 102266661617716)) (node (node (lf 14026940559) (lf 8560118003799113007142) (lf 14026940559) (lf 14026940559)) (lf 13490512069) (lf 3244337) (lf 990869992742436876)) (node (lf 33537050976269) (lf 1540279456911474710) (lf 95666571690012) (lf 6493974567954688507918)) (node (lf 1062946280492531852) (lf 128108474179749) (lf 12482936860) (lf 7010591491709087449108))) (node (node (node (lf 1646727) (lf 6493992592248802672672) (lf 1646727) (lf 1646727)) (lf 1564847) (lf 1024123) (lf 131953878499412)) (node (node (lf 83417800140907063963435012) (lf 14899609648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 13758980235) (lf 3391829) (lf 6936669403027247153164)) (node (lf 10625756950164750401552) (lf 1794139) (lf 95666572345390) (lf 101164599672846)) (node (lf 105015105872015) (lf 1080992018976014504) (lf 1135019264605519900) (lf 127553281785876))) (node (node (node (lf 13624254603) (lf 990895282852429856) (lf 13624254603) (lf 13624254603)) (lf 1597507) (lf 1720444884832075838) (lf 123157785591904)) (node (node (lf 5972893719) (lf 14899707964) (lf 5972893719) (lf 5972893719)) (lf 8707800064226900869260) (lf 3375461) (lf 103363488743436)) (node (lf 7046766631) (lf 123160135155916) (lf 112159112495180) (lf 127552879132686)) (node (lf 31339638579221) (lf 8389501029) (lf 138546787303452) (lf 999887088273063958)))) (node (node (node (node (lf 1204363) (lf 7674566195271317061658) (lf 1204363) (lf 1204363)) (lf 104465954029718) (lf 1974385) (lf 102266259030062)) (node (node (lf 2214731791) (lf 7010591500505180471332) (lf 2214731791) (lf 2214731791)) (lf 13356253318) (lf 3277079) (lf 119855223881812)) (node (node (lf 119857170497674) (lf 999917878491414608) (lf 119857170497674) (lf 119857170497674)) (lf 1080987069898621072) (lf 3391869) (lf 7674521152677973508110)) (node (lf 11879669925) (lf 123709890896033) (lf 138547391594616) (lf 7674566191972782178324))) (node (node (node (lf 188423) (lf 999903581216161818) (lf 188423) (lf 188423)) (lf 1548349) (lf 8121131109) (lf 1080966177230815284)) (node (node (lf 11879587985) (lf 104464745218086) (lf 11879587985) (lf 11879587985)) (lf 14027399365) (lf 3277113) (lf 6124985642184786214924)) (node (lf 4228128795) (lf 66526963769431) (lf 810743599364210734) (lf 990879888481452046)) (node (lf 1433647) (lf 129757741613220) (lf 12483084316) (lf 999902481301864468))) (node (node (node (lf 1384593) (lf 6494001599448057430048) (lf 1384593) (lf 1384593)) (lf 12819341473) (lf 14020088513050675347516) (lf 12483084374)) (node (node (lf 810731505810817156) (lf 999903583229427768) (lf 810731505810817156) (lf 810731505810817156)) (lf 44535388872717) (lf 3227993) (lf 6125039685380314759180)) (node (lf 2617548835) (lf 12765696388194831515674) (lf 12483338318) (lf 990896381156114446)) (node (lf 8781442908838841073806) (lf 909387) (lf 119852807864348) (lf 7010456384819777716246))) (node (node (node (lf 11476885643) (lf 999903581618815008) (lf 11476885643) (lf 11476885643)) (lf 1613893) (lf 3178761) (lf 131953878499430)) (node (node (lf 3825475609) (lf 999913479236878398) (lf 3825475609) (lf 3825475609)) (lf 12322920481182758551622) (lf 3506533) (lf 114358605185036)) (node (lf 3825606697) (lf 15034212570) (lf 9060728910) (lf 7969669061156398088212)) (node (lf 33538661720085) (lf 16980517101) (lf 1135026961187029020) (lf 101165136543766)))) (node (node (node (node (lf 1597587) (lf 87971265249306) (lf 1597587) (lf 1597587)) (lf 11511308765289616048152) (lf 13577312605488510795824) (lf 102266259161134)) (node (node (lf 3288473613) (lf 104464611000356) (lf 3288473613) (lf 3288473613)) (lf 5973286983) (lf 3359007) (lf 8456699988)) (node (node (lf 18143888236557) (lf 14899871824) (lf 18143888236557) (lf 18143888236557)) (lf 6107619411) (lf 3506557) (lf 5903651735997144842254)) (node (lf 11879620749) (lf 1013431976446263456) (lf 1135002771930857500) (lf 87970862596116))) (node (node (node (lf 1237127) (lf 7969930273233320935450) (lf 1237127) (lf 1237127)) (lf 16980091067) (lf 8389566549) (lf 9298167918430513791028)) (node (node (lf 1543675923) (lf 990896383437815856) (lf 1543675923) (lf 1543675923)) (lf 15638077641) (lf 3227973) (lf 7969660049559096819724)) (node (lf 1812127759) (lf 103971162662587912732344344) (lf 95666571952174) (lf 90169483231246)) (node (lf 34637770711055) (lf 66528037642341) (lf 12483280924) (lf 999903580813508628))) (node (node (node (lf 1646761) (lf 990888685782564896) (lf 1646761) (lf 1646761)) (lf 12685090977) (lf 16980476092) (lf 119859250659418)) (node (node (lf 98966248267908) (lf 990896384243122236) (lf 98966248267908) (lf 98966248267908)) (lf 121509793849485) (lf 3440987) (lf 7969714092754625363980)) (node (lf 10773348927599102173188) (lf 122610245001371) (lf 125356808904804) (lf 999907978457432078)) (node (lf 1369155862660448272) (lf 1958091) (lf 5772050460) (lf 84672461881366))) (node (node (node (lf 81000833945388945089052676) (lf 999907979665391648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 97926681115943860034904068) (lf 3293449) (lf 131953878564976)) (node (node (lf 10805780631) (lf 7674737355146901635140) (lf 10805780631) (lf 10805780631)) (lf 62128917192783) (lf 3457393) (lf 127552744914956)) (node (lf 11879653543) (lf 1843297) (lf 138547391594580) (lf 6493947549655459119124)) (node (lf 103366442524820) (lf 15906676941) (lf 8053899292) (lf 104463671476246))))) (node (node (node (node (node (lf 286727) (lf 14765178902) (lf 286727) (lf 286727)) (lf 1564857) (lf 8523751535) (lf 138546787581980)) (node (node (lf 5301985295) (lf 118757993938976) (lf 5301985295) (lf 5301985295)) (lf 1026932878448541828) (lf 3326221) (lf 8855464088253328293964)) (node (node (lf 14563877013) (lf 8560262135479863541828) (lf 14563877013) (lf 14563877013)) (lf 123709085556881) (lf 3375481) (lf 990873291411587086)) (node (lf 15637881001) (lf 123710025212113) (lf 125353252028516) (lf 84672327663636))) (node (node (node (lf 303109) (lf 96767358402586) (lf 303109) (lf 303109)) (lf 105016045559963) (lf 1085498367919587504) (lf 981880382318821422)) (node (node (lf 9731956877) (lf 990888686185218086) (lf 9731956877) (lf 9731956877)) (lf 5973352521) (lf 3227941) (lf 9298239996915272777818)) (node (node (lf 18143888187405) (lf 15571075176) (lf 18143888187405) (lf 18143888187405)) (lf 12544308434414017740820) (lf 3473791) (lf 990876589946519566)) (node (lf 15906349197) (lf 107598678076773038304280644) (lf 1080962874132037660) (lf 6789149498030877360148))) (node (node (node (lf 79791760605869320014184452) (lf 14765211674) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 8523341871) (lf 1693419988130267224) (lf 138550948364366)) (node (node (lf 1220629) (lf 114361021104176) (lf 1220629) (lf 1220629)) (lf 6107553867) (lf 3490125) (lf 5903651734897633214476)) (node (lf 1288063580436119566) (lf 14564262040) (lf 95666438078510) (lf 96766553096206)) (node (lf 105015240155279) (lf 131957033566408) (lf 1026932871938015260) (lf 118757188632596))) (node (node (node (lf 9597722763) (lf 7969822190140798730272) (lf 9597722763) (lf 9597722763)) (lf 104466222547104) (lf 1720444884832075838) (lf 1080987068354396256)) (node (node (lf 1677910037) (lf 114361826410556) (lf 1677910037) (lf 1677910037)) (lf 130306960629901) (lf 3408225) (lf 96766418878476)) (node (lf 2751782949) (lf 123709890977997) (lf 12483338366) (lf 118756785979406)) (node (lf 1450153) (lf 7584194661) (lf 8456405020) (lf 7674566193072293806102)))) (node (node (node (node (lf 1138823) (lf 6493974574551758274586) (lf 1138823) (lf 1138823)) (lf 12819161239) (lf 8523735087) (lf 918836590242529326)) (node (node (lf 95667109314694) (lf 6789194542823244169252) (lf 95667109314694) (lf 95667109314694)) (lf 109964519030918) (lf 3326229) (lf 138546787582030)) (node (node (lf 1269787) (lf 999917877820325958) (lf 1269787) (lf 1269787)) (lf 1008921229187940496) (lf 3187075) (lf 6493929531958414721038)) (node (lf 12550791339) (lf 123710025113761) (lf 9060728934) (lf 6789122476433113088020))) (node (node (node (lf 1351813) (lf 999902481704517658) (lf 1351813) (lf 1351813)) (lf 855787295844155546) (lf 958547) (lf 981886985428484148)) (node (node (lf 10805715085) (lf 101166210285606) (lf 10805715085) (lf 10805715085)) (lf 14027399367) (lf 3309873) (lf 78074720927756)) (node (lf 10478020867438799962132) (lf 1777753) (lf 12483354652) (lf 7010483402019495477262)) (node (lf 1062952877965000844) (lf 129757943210180) (lf 12482953244) (lf 7969822183543728963604))) (node (node (node (lf 1384581) (lf 6789140497428692369440) (lf 1384581) (lf 1384581)) (lf 12819325103) (lf 1040507) (lf 12483231828)) (node (node (lf 83418980732527781374738436) (lf 127555160834096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14698504387) (lf 3424597) (lf 7969687071156861091852)) (node (lf 15100813465) (lf 1558312547387064394) (lf 102266662068276) (lf 999902480899211278)) (node (lf 131404458745999) (lf 909421) (lf 112158642372636) (lf 5903651740395191353366))) (node (node (node (lf 10403045515) (lf 999902482107170848) (lf 10403045515) (lf 10403045515)) (lf 4765294659) (lf 3416479) (lf 125356808650852)) (node (node (lf 2214797333) (lf 127555966140476) (lf 2214797333) (lf 2214797333)) (lf 8707854109071898132620) (lf 3391845) (lf 990896381021896716)) (node (lf 3288670245) (lf 138553499295962) (lf 9060401230) (lf 5682272796012252938260)) (node (lf 33538930286629) (lf 7315693645) (lf 8456421404) (lf 87970996813846)))) (node (node (node (node (lf 1335435) (lf 7969714100451206758426) (lf 1335435) (lf 1335435)) (lf 1515577) (lf 62129454063665) (lf 981886985025830958)) (node (node (lf 3288473615) (lf 8560118002699601379364) (lf 3288473615) (lf 3288473615)) (lf 1646665) (lf 3293463) (lf 1080989262411497556)) (node (node (lf 119859250946194) (lf 8560262142076933308496) (lf 119859250946194) (lf 119859250946194)) (lf 8855446076609772716176) (lf 3416479) (lf 990874390923231246)) (node (lf 11879669901) (lf 123709622460577) (lf 8926511224) (lf 7969714097152671875092))) (node (node (node (lf 319495) (lf 104463939911706) (lf 319495) (lf 319495)) (lf 68723570810909) (lf 8121131093) (lf 102266661961780)) (node (node (lf 14027071633) (lf 8560118009296671146032) (lf 14027071633) (lf 14027071633)) (lf 14564270277) (lf 3309881) (lf 6493920523659648335884)) (node (lf 2214780943) (lf 66526963769429) (lf 102266259415086) (lf 999887087736193038)) (node (lf 34637904994343) (lf 1908841) (lf 131953878499356) (lf 8560136008302017871892))) (node (node (node (lf 1646737) (lf 6789149504627947126816) (lf 1646737) (lf 1646737)) (lf 12819308721) (lf 1711436586065756220) (lf 1026940574290968666)) (node (node (lf 83572884127876) (lf 104465953177656) (lf 83572884127876) (lf 83572884127876)) (lf 12249124497688531386436) (lf 3277145) (lf 6493974566855176880140)) (node (lf 11208532131) (lf 122610379350219) (lf 12483338324) (lf 999903580410855438)) (node (lf 8781505959783715618958) (lf 1958125) (lf 131948912164892) (lf 7674539171474529533974))) (node (node (node (lf 13624369291) (lf 104464342564896) (lf 13624369291) (lf 13624369291)) (lf 46734412161093) (lf 3211529) (lf 12483231846)) (node (node (lf 5972959257) (lf 999917877283455038) (lf 5972959257) (lf 5972959257)) (lf 12322920481182758551566) (lf 3285391) (lf 118756651761676)) (node (lf 7046832169) (lf 15034212570) (lf 125353251864660) (lf 82473304375316)) (node (lf 103916265447573) (lf 16175177933) (lf 119855223881756) (lf 7010609507207108591638)))) (node (node (node (node (lf 1597603) (lf 6789140494130157486106) (lf 1597603) (lf 1597603)) (lf 1405189058262794264) (lf 132507192074449) (lf 1080966176828162094)) (node (node (lf 5435957261) (lf 8560172045895129923620) (lf 5435957261) (lf 5435957261)) (lf 7047028807) (lf 3490079) (lf 1135026961187029078)) (node (node (lf 33537319477275) (lf 14765719640) (lf 33537319477275) (lf 33537319477275)) (lf 46734814781461) (lf 3359103) (lf 6493947546356924235790)) (node (lf 15906250917) (lf 1013430876934635680) (lf 918833285130780700) (lf 6789140490831622602772))) (node (node (node (lf 1368199) (lf 999913476820959258) (lf 1368199) (lf 1368199)) (lf 1548469) (lf 8389566517) (lf 112162668970060)) (node (node (lf 1812111379) (lf 999903582692556848) (lf 1812111379) (lf 1812111379)) (lf 15638143177) (lf 3342661) (lf 990873291277369356)) (node (lf 4228079639) (lf 103972048137830297449857048) (lf 95666437783598) (lf 990883187016384526)) (node (lf 97318524510351) (lf 66528037642313) (lf 112155421147164) (lf 104463537258516))) (node (node (node (lf 7379454317793767374980) (lf 999895885037305888) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12685025441) (lf 16980345020) (lf 1135026965348057178)) (node (node (lf 1237015) (lf 999903583497863228) (lf 1237015) (lf 1237015)) (lf 121510062301381) (lf 3490139) (lf 990879888347234316)) (node (lf 15369412773) (lf 122060556427466) (lf 131953878671472) (lf 108861181181966)) (node (lf 1450159) (lf 1958059) (lf 119852807913500) (lf 6493974572352735019030))) (node (node (node (lf 9887797105876965343236) (lf 7969930276531855818784) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 125907840344261) (lf 3326217) (lf 1135039059975962736)) (node (node (lf 12416393367) (lf 7969885260326791331908) (lf 12416393367) (lf 12416393367)) (lf 62127843418129) (lf 3482023) (lf 5534689832924518449166)) (node (lf 15637749927) (lf 53332287299617) (lf 123154362794070) (lf 6936669407425293664276)) (node (lf 101167217803412) (lf 1941733) (lf 138546787434524) (lf 999907978994302998))))))
set_option maxRecDepth 524288 in
private def p13584 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28c04c872c8f47009401480270f45274e23e847693a3130c292493588ce24d41c149cf82160d0c02b8152939b02a404649cb80de0452397c13d0e5d26fe20189be9393091c4e3c40f08cd27161248221047209924e1c43d08ad270605a815288bb090422e49bf848611724dec189035d26ee0c483e2937304441a8c31b06a10eae13c83aa936f057c100495392aa254c23444cd899a148a4dac333064526ce11b843f08ad1a66219843d0d3126c62198988935f0f840d746358cfe08dc31a49ad80aa01640a949ab844e045a23ac48908e926a60af83ff0769140e25f84c30a060c940f6844a869f10cc1a749a78a4611bc4aa49a587da10ec4aa492d80e2023a1e9c18b07a5215e165885687a708e4116424b849624b21a7c3cf069e0f4c1ea895d12a9268e0438758865b04c4196440186d610024d0c1310ff9267e06280e2933b0c843e5499b887a26224ccc27b095e011a22dc3fb08b5265e1fd83ae932b01bc044499388de14224c8c47f08ed263e08280d8911b01bc0474869911a221c22288688a2f0fbc28b498d8a0a249a26cc4d908991146070849108a11006200845a931701bc045498987e225524c3c333124125e6056808c928f100422e4945866a2482494c0b702a50b1618e82c5069d215e1b3835e8d9b1ce409c871a8a4311dc23f81dc8a2f09e41d3450d826e222a285c0ab0119141646d844512411406199844689ff0b1449444fd804625e227bc03b130d13c6015894689df04a4366445587f21152275c3f910ad095e12c825689c701a44a243a787420e9a066c0250199056e013815a84f700a413d407f804601fa03dc02300f501f6011807c8103008c04040e1806a0382068c02501a1034e01280d284fb00a413e415d804e0572067c025019d0a3601c828c88d3113c23444cd8a2e1332260c51709dd10c62908430893b148424e448589ee121225ec4f7098112ee28284bc893712ec24d44c789d6131a24fc4eb093d12662758498899f13fc27e44c38a1a142a25fc50d099d12e628684f0895f12e425f44a98972130a23fc4e3095d11f627184a888631404218404788fe011a23bc47d008d11d623b804688a311d4023442f889e10ba1a9c45106a50d3e228834e86a311441a8435588a20d521d4c3a107510eae1d083aa930700ec4c141c582fa0712148c0410521253e016894e81ab00b406a4165807e059214ac04105290a3e020828e8527010414940838056020a06dc02d01b5035e01680d6811f00ec047493f805a24fa071c03d01c5023601d808c811300ec044408b8076022a06cc02d01b1037601680dc82c300bc0b0428380620a0a140c03105010a1e0188286850b00c4142428980620a224c2c03b130925ee1fc897a930f0224038807307c5132e1ac811688db233c464844511710f1e43888e706fe23a217bc44f081a0bdc23683c709952616056898380e6022a4c0c03b007e075247ac759037222d23f5c75711ea0bcc479473590321fac09e87348a2b003c008811489cf139c28a497f805600bc11a845583d206ca10fc0f1043d1136226845490af07a40c581ac9043226c3dc81f311a5203616389288f17203c3c681210dad115e22684568dab203436a81210f151e9e41087a70236215a4bec79d0dc6048440e44c989fe132236cc6cd0db2048440846cd8236049c366497b805600bc0f08189035925de4bb804692f3011c4bb8080884f10440f2842689e713fc27944798a0a11e402344a7808e129c0ad450f89e2143428c44918a1e1242288c3290add1226288848892ef120423b4975894605324b9c30b00bd140e28685030861135628284d48903144424044d7821602d402f44a7894a11da23dc33f008e11ec26b41198a0a129a08bc119002a045a268c50d09a1139e28b84e68817102c232418f831e259a235c34508d525c61fa845c92df062c118496d8a3e08c24b5c47b008d147e1f083628967141425944b789c612da239c40708e5137e203846489b710442144459889a1162237c46f0a2911ce1a2846488d711441a983d508c9114e02b805b02a510be206846a868b113428f852308e611bc28984db06a60d441e9842f08a50d061a0805b068911c623884de859b144c239851f12710b2628b84da80430b3416480208627119418984da92d3007408a4967849208ba262c4ff098924de1b5893692cb09244b1c18b047608b24b0c41b09f3145428b84f892bf101c233c44f08cd2576289895b88e6147c232495392a6147a4acc24312850cae18c832a92af0fa44aac44d08a51196227846489b313644a9c5210a25087e10f8047096a11ee27b847a852309c414841c5807e07140b24951805e05ec0ab816090f70e3c214487990f221ec14d887e90f30a74153887881ab030c06a435d86ba0f8a4a7c0c3020a03524a6c189080a0b2c1f1494b80820acc02f4949911a105c441425784ae21824a3c083080a06aa4a2c2270225129628884a486070c0c02f494387f611724a0c2bd00bd24fe06080da862711bc291430d861a015c189493d831608be11d822e92770b2c1b14939889e103423249378802118a49ac3c909c924ce124822c9263100c22e492f831608b2496c18f045924ae15c83ca879f113c26c84db08e611bc289852308a60f3c232492988a20c6c1a743c98a42147a1e3c4710a5101761e3805d0791) (ReplayFast.packedGroup 6 0x11160818152885b18f423184450ca6101c1de842d0a01194e4b286528cc7091c2cd446392ca198c4ac8462875f0c641d7468d80d228aa1e9c24907a5199e12089428c7b118c121863c89b7079426d463d88c625c44b286668583103c16045f987ea1182231c46313d617e2314c1e503a117e63468463136e18f435582470cd618a40c78a110bf2032c1a086a106661f1a346c4630cd626dc31e85f901962934525862912ce1a3449689a2949b063c525ca110f7d29261ff8950936f118c4db89eb849219aa4dbc46307a619aa4dac3df035d118e4b28445136a16cc3188463136526d62228463010226d2231c513079226da222c9650cd90fbe1fc81ae875706a41ff8160862723a4477844511a50b6e25f851913110806017802d04010b0618984fe82b30fbc13c83f5082207842318189058227ac0d7815900f20b6c1d54a478f92247c190890a9377211c08d87c8936f102c3324805910e20140988844929b10444a6407f91d2238c19087b880c7018c049807e88cf104423342b591121f2409386f8845308a41f14289856a0a224dac66b134a198a363c12d0d8d118e20189ba874f10dc1d383bd08c5208e018802f07690c9618c832485df0b2c17744f38236208a1d7c3330a020ebc19140c782be0ed406389b6875f0edc13a83ae883b055c0b243d589e60e9a17fc3ff07650b6617f809b083a0f5416c42d785f60b5a280c4370a01112e21b844a89370c644da43a784f20e9a193c49b025d031e13a80c7064d1a8e19986a2864b0ccc19242b7856e0a020d8c3d907c206c2522c02f005606a2521c019003a044a51ac7b30dd2049c4364a23825a21b2118c507046114261f3850892d301ac041492b803225a2225c33308950ec61d8892b076928860f48a1f87f210a2181c307060511ae088846a94070fe40c581aa93f3101c1f3895f077a27e2233c18907f20f8a0a3c40f010e051c23344318862106a4b9c30912e5000614e800093eb0a6451049e581e227d2001c2a100050bd620682f482b705c40ad42b385660a3a23cc18308f10e2e0858a2282030e2c08049e3830627924ebc2b9143d0e9e1f383a693ab02644eb4649814a27522cdc9650b35130608189e2890f00cc501434b92ca1922040c2210981003615f834a8007027c16a827d090e0202000c03906520034001800114692906056898a93b30ae44ec4479875a058213dc0f908f1002601484bb08f2002413d4a3f8156265251ec0b305ca277251dc3d707be06aa4a0c185128128ce0598a3289f30fdc1f1449f837e02ac27b42d785860b5a0ebc4f9083907460eb83df03a1051e24f8146947302a44c5449f893e14a24aec10313c60d8a3b1c2fd010e1d8a48ac43312b9243e3b2891505e6243a4f3c0e713cd28de031809300f928d624a80e094670b840414a3187120dd61ac837492ef0ac41a1c10b071a0d0a146c12100ca027c4bb8a26836707cc14641a983520f6c0d94a2f803a0a1200dc01b02c92816502814c855f0abc1474a2d86b20dba512c121144928ae0578082855b09c4156828094530adc1a14a27813e0b5403e4a2580ca01f20c3c18700bd123e16a848e814f12840a6406780ce029c041494b8306252a511c2bb072e0d22278c06909e1041e06181068507014c02b834a84e709cc1414a21807209bc4cc406d83ee263a035c06b00da0f8a080c2bb02020d0a50fc3ad05050a1615c8284819f00940674a1d8202267a0e4c02b015e017a0dfc1bf03920f8a4f2c2b913c9286e1c481529433040407149e188ee12f625b821a851b05c410d4107820e035a001c4bd12d6000c1464291855a0a424a0c0b912811ac615a89e089df13bc358811f0d71285e16a809f010103360f880f10199033e4b5848b019d28560538a1493a700bc01581b080f7019403d40fb81f6030406b44a793a605720aac155094d285603380889427040c06e4a118186036a507c0a10a4128360c18160820b041406e49919322076a0e9c95103a50d4e1638352940700d4501871a941707cc504c0d90e11281e08082b1068d281625084890199280e01b82130e8106460c8822c940310140d843a7886a0e9a4ffc0a91329256e211842107c5141e1f0836486ab0c741aa44c7898e2552216c95b0a0d10ae21683d7085527f607e80e2933b25544c9844692bb257422644c7898e144a4bac47912e924361de844689eb24344ce8920898f0f2420544c182be08fc0fd44ab813a076c03d84810955118e26084468893090c23144318892130c27d42db85b6131c27a41ed83da10c2264c2b905110bd614589390a4e132417a49f993f2149a4fdc15f07fe06aa284c3bd0752130422443a7877a0e9a260c4c10a1127e6267841a93ef10f44aa415b83e6056a178c0bd01a10bae17883d905d50b9e17382dd07c527d6066821b096e1232247c29904de033c247827a93e7040c06b49f18036005c08949ef86fe2482257c27b090f12bc24349ed85660a4a247c4af091d249e20b8926808f0fa402349eb87b20f840d544638806118a4f4c171004e00d4075896a93cf02f406749e5875a0f324f1c0c301ad0a161d6828493c30b7c14049df817e048406749dd80d2020a03ac0750229276e03380a70115258603584a98166020a023c96112a900364b58047092a12a4070800d051927661d6828893af025c04a885a93ab)) (q (ReplayFast.packedGroup 6 0x61a0dcc06906b2045202ac05700aa0f2a0d8c433087a1a42028c1bb037222ca023c7450e7e06dc3aa40318f72049c376402f81e6028c1bf8129140900b601482d505422662015c61d005a06c402885930056165c016802f00620edc1de82ff0b1500ae4df802d0b3210fc1dc854b0812011c015856683db10fc4ab402b83b200ac017853a83af07cc42641b1805a1542028c051047600b42b34051805600bc22a404f824e046c365402d840200b4121840313a6062c2b0402d840200b411e8403088100b6100804f005a076418f404f83da157a016c2010c3a06c41218a23009e07b4028820107f60f340eb840f005a10d41f383bd083610c427d854f09720bb41d442418242209a100c1b112ca158a0f6c02b005e115412181b1005600bc275856283af075c1dc81b10a92090410081d783620ee42a481ed0a8a0fd41c083b90a6a00b41d0853f03ae1ee21d0c3b90362090c2a441ed877207b429f4381877208d44e9818b0a6d0c7e1218a4483db0ee429a83b9036215241fd854307ce101c20a8443005a00ac017804f00a2090c0d481d90a8e0f340f683bd08620bb60f7838083db0ee40d8854907f6150c1f3841508860e84227802d005e00c402780510a8e0f341de850907521e9444f84ed063e07b20d8c5530ada06c20ebc0cb0a5506c62a9843b07aa0fa42038557036208d40eb82cb0ab6116c2aa41d787aa154c21d8407036208d4226851b099e0ed41f4855d080a00ac01882ed05f210641de8560836310141f4802b005e00c40d481b103b20bb417c81d712ad0ed61da8552887710f421d83b50aed15b6015802f031608ec500455392ca0ee429b8553048e15b22bcc0cb064915b61ea85571336144c1e4895e8a7708ec0d443d587aa25942ab44418316274a1eac44107a9116e21e845a88831104291846f133614ec4b285528a77148c23783f712fe270a220c9c9077224e429d43d592ca157a1dac02f00620ff41da43b9877215f43bf83d512f627ec2bc8235080e0fa448a43d5949628cc2be83b9086600ac017818912f6077c2af81ad089a10141ff851b0aa60f542ae43b98afa00ac017857b087a06244bd89fb03be192c11a81ad07d210141ff856d0b0e11041dc858c8afb1edc2ca857d0b120ccc2c145898afa165421b877f005e00c44bd859109be1394292858909860ffc4b9844688a300d422846dd8f2e1b740908816949708ec4fd47e587d211623c8c13d0fd91cbe409872f0fc91dfe4b285668d731ae43c8811d0efd1ebe07a87ae946708d44fd432b85160caa511c55d07f6158a1b5c36b0a01093e127811293f7077c522461d844218723dbc2430312100c4e9417d82fa096c10a438183e61eda166c2cd13110dbe1b9838106dd0a7e0818a1a81a70a7c4b540a781a6122405348dd8156237227ec2d309f909ee14e827a93d703f44cf499d8216054a4cac0af02a5264e0608a18929700544f941b381e206ca486c1f3043523760e38994901b18e43e3c5bd046e1a12082c1f702091eee07b897482ff05fc0b246ef92ca18e233ec24d03ca09a2300c6010c120eec302431d863a0d3a33dc03d0ed2201c09b888882b310cc0ac4679923a244c179876a8cef102c06342f585860bd233ac04b009a0d1a337c02f1295051e12381468cd30ca4404466581060fe4035422f848e23ea0c9c193045d196646e86ef025a1eea32ac0c51395135607f899e867f135419f464b92ca19f2322c1330ead190e4b28668889b0fa422646338ff204dc3a8461d805e00b40ff4155806e05522dac9650ca1143e1e986608a070fdc18282e985960d9c17443e187c20ba227fc9650d0113a61238622897b12f424b4337866e10b2272c4df13a2243226cc36507120d8a230c0b113b9116e26c880c8883140c287844c87030b2c1b2436b9326266a191c3e912aa059e28983c909bd05661f483bb1339031e32580c70cf219ec1c0866502ce0fd40ac845b08020da432185b50cb2045c27f8111109211c41c3852913920c8a0acc64b0cde1104063867902ce0e04332867b08c20dac1b486430cb20b0430e824302b11186063867902ce0fd4121846082cf19d433d80c70cf2192c33b84df0a4a195418c833302cd0e064f5864b0c66192c33d80c70cf20e0427484e509860f244e4861d0cee10dc26f84470f8e19d2319c3370ced031e2da867b0caa192c32289390a4611bc29284bf13f6190c18c843d1366115c4d28633046a1014063866e93f7192c4cd85130792191449c867a93d7052c2da49b780de044a1f7c1e907dd25661a68111022e211a0c3c2bd030d0c8e26d861c82cf10dc25f84c306462434223827512b219ba0aac16702a9268e46487ab0642230a4cbc10301a911d607980bf08e9034624580d092e70edc1d94961802a014c06c4517824e288a281c4410a2d11761fa845c887310e4281482380b6258216cc0a105b10fee1fd882292e307a411f89a902be27ec51d8455031a28cc510496180a60c423e3c3b70f8d25661db8996884f0fe4213490d886a24320d5c3f903d206a451d81ab12c228820cfc305033d11d623a80d08f8f0fd4213419f87ee136a0cac195033e0f8a355c1250dc5060e0c48a4507f2104426d8427035626040c18972875f10dc1d746a180221a82192c43706491a8602580d88ca704240a9463d857a0c3a231c9650b65) (q (ReplayFast.packedGroup 6 0x24ca36fc8eb0db7222409586f88c6b222409487c88b6f18d42db46d98166277236bc7c70b510896112822300bd0f6e219895283ab0f6c0ea442987b20f7421446cd8f961bec093888a8d97212437d81210f9501c605680708d8f0afc15d842a837f260c0df46bf826a23ea0dbc8f5036e06ec3a046bb8f7e1bcc0908836848309043d546b98d721aec09f81410e351aee39581430fb91ae63ac87fd027a20da2abc08b0a9d13ee2ab87aa88ab04cc0988712881f1154207417382e605e427d8951111d1ade45181f30f95124624885348d6723e440381430ed1001604f80048ab703bc2ad4455821e11520bec22302f90bc607382f08a6b039c29a456382ea158a356c10313291436077850c88eb009423a4227844e09a2348c85901e21e32324c0b7062918ce40388f9027e211a2aac09f0aa9187648e89271199159e2b3884d02e22162276c61d09da1e6408f878289db187409484ec8c3b1ecc436811b1059087e012821e8b331c1c35681210e4d165e4458849026220222bbc8890df2047442344f78aee2182204c40909ed14fe04e809f118d00c60188870897325f425c853f0f0d165609581290d85164e42387c902421be22c8c63310e116363f88139118107360e6888c8b170d644d54557824e1b9a275c11b025220c220ec0e701e21fd2027c04f0f1501462ab841d00a2046c27545498242048c376453f824e1b4a29dc5490a7d14de29b858b026614ea2c5c72302621c522a2c2fb0bb5142e0e3850a882f155c20e81310a8a0e8420b880a8b0f161c40e87ef027e21da2c4c6e70dfa105c37a45878b0e20dc09c87dc8b0f04d44d045838f561f3420b87c28af7246c2a9c8cb082e24922a7c54f0aa615ea2bec9bb111115ee39581370fb9154e09981310e3511362268553026604c438745538e5a04f43ef45378fce1cc409e881489d71eac20b87cc8743154c41340df89d6037c1d0873480a310742ab811b0f85011e02880470a6e22f22bbc7ab0236209a2abc94910c1013e2ab804f023a1ada29bc1bd114d13b60918818868f00d429b405780ae014c1a344eb81be1f62273c4ed09ce13ac36387788aaf013c3be402d82ea00b2028c051008d005e00b81608a970f644d7451787ae26d2270c51709c21e6228bca35025604a435f44e18a2e1b7a1a4c54b09c101ce039808e83af1e340eb88588053009401480230d75028605083488a6f00e429b455182ea05bc3cf44e18aae1dc4075878e814302842a843498aa2029404e86da85630ac41a444d789c2135a1f0c3db07c115b609f88108a9302842a444d78e5e135c38e81430f9d14fe29f85488a9703bc2a5456782de05d4427453f814a14fa2b1c17102f222422aec0350ab915863a38827027a1fc22afc8610e8e04dc3f8455390c204c43f843bd877a1d6443b81370ff9150e2a985428abb00cc386455b88b21eba2abc0f101de039c3f045558916121451245538aa604cc09886fe8aa71dc409e870289c3135c270813b02721c2a2a8c5510136028c37245518dae027c42d454f903a1ce409e87ee8a9703d407487728a9327543248742814f03bc053454781d61dda2a2c841110604c4401452b81de14aa2a1c7010ef204dc3b7453f812e1cc2170c2e113ad14ee09b87d68a6f00cc3894535817a0382295c0f301ce1fa2286c0e901ee1dd2069c03901a50f5601489988217042c514428d85420a32137c2a104de0f52284c0c113e513ee27d850902ee05a4456450989f622940b688b689f705ac0bc8175115113e64578169117113be0f881f5112913b6273812b09dd13ae09181250d65139e36c86b889c31f5440981370e41135e26b8141026a04fc38644d78e5e04cc09887108973047408d86c288ab12e422a81310e31072e0e5892c8973206c22a8736895f246c37c82d51215126e37b82d5121100161508004848309043734187821202dc0c3445b83120ffe1ff83e288b303cc07b80f90f1d0eb600a808884e702e421282bd062100860ab81c5007e0ae41d68195004209ca22ac1330f21113638f880f026e1f4206fc0df0e6a04c409b8726888702a4055826888831f2c08d888a864f032c0a589b902220c9c270443b928e0db221bc12d02561e6a17bc08705ed10d64f7891c88631bac3da812710dd10764138841082e212a20dc0f101f21f12207c81b0fb604dc3944409839626141f143fb848e18321fac89911a207cc3d843838706139c22c40cd817a03321f3c023013a25aa16ec3d907ba0b740358a2a87ab289c16a84ae879b05ec20e4317857a0c5a089c0b3062101a6034811285170a2c3ae430386d21122015c02b06050b460158940804300ac010405f8056017a0d7c249022506360d7818d0316044a03bc07705a10ef6366814302761fba16cc3eb05b109ee01c827a82ab009c0aa43b981fa054a1dac0fd14350b5e21b849a840302fc10041e3815a022a0b1c24d03c6058c0e8418583d208ec501418383c2060a000c0ed000100b601489f480170fac16b400980560afc0c284d6800b0b54004848300fa0014005802c8753222c47d813b0ed50e8609987168703104426d81e507b6260218fc03b0ed2010448d82f312210c3e3ff82f310010bb6020803b11021cdc179887c848700ec01e823d8ed61434404420182460332038c985011a022c18a830f00e2104427c41878056) (ReplayFast.packedGroup 6 0x150c29b844d004a154400382a7053621e422a8838820b079426d842b07e6132206dc073005207a40c289d90855035e06d80dd003a035a039c0730739035e02d828080e7259401484cb0d56035c039868081af03ec265817305720a0400c801d01ae014c2ab40a18222197a014c37100520e74082835902aa17b42f28607066602842dd4155889e055421981bd03ae266c4d289550b8616fc2e383d112720c6419989a90a4a10e42cf41d78a32144c26883c91272174c18c8333110e0cb442241bd8b820b342e8415592ca16e2082c5ef073a173c2f383590c120ccc4438845123204cc24d80670ecd02861248967031e24b4335408f85ea1712028c5cb0be60b142f5404f88660f3c235402986e201441ce835906ae119c0148235020900a60f4842b144227b41ef83f9082a023c08283e304a211640148067034a14ec3d1804f0882153c10780a109ed013e3d1853b04a20fdc2a7820f0a1a116402780a183ae001a027c4f302a900a622c81bd005206b4050804f08820f340eb852b006e1482082c1e904d6081c133408f83d203ec082820704d608fc047410581f60bbc26b8105088609a40f2808c85eb173c18e85c283db03ec0f6408f811e153a0f6c3bd0b0e06fe06189ca815702ac0df405180a207b427f80730739072e07d80dd01b6284402980150116103a039c0fb06e20d64039869b09d22012039c64b0b0e153c12682450396104c1ed83e500e507b602881ed02e60e72152c63512ad05ce07d837106b20dac20b405180a20a940288172854b18142e486030d32262428983c91272175a0b9c1730c0219920b9c17309be106429183bb08de178c2ff41738b9618242f585d905ea17f2028c05106e20e741ac84b900ce1ad411081a10d2209a2028c05103da0dc41ce835909720f8c32582a500ce048c12881a1034a1164434846d0f460bfc0b98487141d01461b881ed073a0d64028436b8a9e142c2c3405180a2048c0d084b883db07b41b8839d06b20daa274c6a30c950dae07d85870a9e093402a808c83db0edc274866506d607b435a8407046a11942928523098611bc3f285008833101c2328523083211bc2f1c957087a10cc2f141ed876e13a4332836b0a8a07b423245018c0e179428085ec86d7192c2e486030bc20dac2f446458d7a191440d81410e6d1af6322887489d313a41ce46b5844207f2355c4b90d560f8a274c37106b21ad41f1c4b909d2019c1f146b586e20d6425c86ab80ce1a46108854e8ccb182430585ef0b9e0dac2f341ed8a4611bc20c895703da10f42d04545880e10342eb44198b9a179430183eb87d6149c29184cf08de10644cd854487c709141f1441d842e10721f7c23b07dd0a36012828c8c8f2594265456d818a01a227cc0110096035a059c0b305ca19920fdc22103f5139e348826888830a9c385417782ee13e21fbc87f107a046c3e043e38dee04ec09a872a80e701cc1f1416582ca0852177c2ef07ee15b43f141238882048c323879c89c3139c1ac84e089d321dc3df811b106d0fee03480c513b60ef21fbc139026a1f4a177c86b0fee04c4415415b82b6203215ac2e50619023e0478961011908de1ac82b482b713a411b83fa82330fdc177400783ba14842568119007200cc00386eb02b61c122a8c56702ea15440b7811b103d13ce27987a88caf030c034411f823e195a348c20d09ad194e05786528a8f24fc2a74403802a036a035c403147601aa20ec41d0a8d047e08f86ab1039047e08f812b0da513ae51e8594824713ac091881c8b2b00c42ca86e3025a1e72323c11f0f0d0bf617e855a8ac71f24423812311d511460758450837b1ad436e4197836e230445581bd0e8d05563488154816302c40cb896883af05d40eb450d85420a6c47f40ed8a1a03b22adc5630c8d14ae2ad86d485531ba4381882c804f0094013878881db14ac38080ed0ee10a961548707122e0a9448046b58d6a1af408e87808d6b049c08d86ce8ab7156c35a811d0ef5156e093811b0d91075e0b487a682ab215442681d702a90aa615382a888b3156c22c886701e203d43cb42a985420aa4483470b853a0a8c47e415b82b61cea383c2a30556240a0f7c4ef0f4207bc3d646eb807200cc3a442e7905e1ed409086ea832f065c173470382421eca191c43306451be631182370c191b864a78436874f0ccc1d346c1897e0b5a32bc8710dda0474418464f8df223ac09687c8888f10cc2234635887a10cc327415f82be195a316c9a71271158e11b862c882308dc31742f585f60bd20f0c41103c2287a220c7b910e2046c4184431888221221ecc3d9086110de31a88ea87b310dc37081290d8105ce2b18173112e05bc45b42cb87b20f7416589688e031434295879682ef05ac0ba88aa82e705dc0b9445b80b6014c18a41d388b606240e944ab82ea12aa21ac43511150f160ba852087870f141e1805e8cd719ac38088728d7f1afc44547018cd6205c0a08732893f26142118421093d1bfe442813511ed078e0f18019055d1bf63b281331085191637e81350c891bf641a813b0e510c5e0f28a3e817302e421283168def207439c814110ed19ae335883302661d4a335c13502761c92318c8fb027220221f7c18b07dd17763ab87fb026e21d22d9c66b0b6608dc3184331866217aa19ac5e3066a1772372c91f100e0ca4488407580ea)))) (q (q (ReplayFast.packedGroup 6 0x12dc01b406f841a098a02dc8cb0c8e233201bc0f1046a085c0f88263006e086a017c1a90a2e152c0e9401f8946086419f401582562184006c149002a0e842af88cd001a276c27d80ef119500364658149002a157c04580150fe205241d0855f119a16341ac808501462904463805b00de024401a80e9001a233c056897506fa13f41b6400d802a1fc40a483a10abe233407787ab017a16342c588bb010a290446380d7001a23244d1802f03d607d44498285003e11e2006c10d070a0032077c359037d035e0428149002a157c1d087f11482231c037809101d202f44f38489094205341be837f119204341588a29118a123c46140ad82da080c4554085802a05242af80a3010a22e40a480150742157c05187f1119a2904463805b00de024401a858d01d20dfc4ed88c90dce232c083858b0f5607f445d80cd091612144f4896b112605dc0bc8157119e11e450b88c28147008c045c9db0dcd021600a87f10292157c1d0806f012203a452088c700b600d42c68975039a05da02dc29b0542231414888c2802b00544664037841e05da00ac01501c6016c01b88c7010a01c41c388ca810b03bc4648037118e021407d801501c603fc45c87ab004a03a42438747012a04cc09d88271182083c0bb89e1119607c42c588ba810b0a8c14e88c3118a09c4157405380a6022a01bc01501c6014c01b88c1026a04ec413898b0e8d00de07788c9054e0dfc00a80e301fe03ec074820f115605dc01b808501461eac01284fb12e90056062882702661d1c0a4801501de022c056803d01ae0de2077c8cd06f20e1446540918122022a074c0e901de1fc407d87aa810b02144ed8746810b052404281330abe209c46680c50372232a095c8cd0712232a068c0bd13d207cc068411d82a60d9c497811682270c3c38c405f82a2053c02f4105807a153a076c0290735036e06d86428163068c05840db885a0d2a003c389070a001a06bc029073d02ce0148398811f2594320407d848e16f203bc6f3024a20da039c3850051018635f884880af015c4c5405191ee23c419087bc805326fc003400b89d6048a003c0510052001c1c380610bea0d9c2e685db0586182c17c800b06160c24112867d01661672005c60b0c0e176c20685cd0bca180c00584df04ea0fac27a85050442072a030c06100a200a4003807306ce0c1434f86930d5203b4353407380c20144003838700e60c2c18482250cfa25e417c8077131a08f4139821104d101de344868f0c560b0c0594073904601cc0e5811d086101ce41189c504421a0c4c682bd0622044c056807d025501860828051800e0e1c047805100ee0c14184830b01ae01cc14080db00c210cc2cb81bd01f613d2030c0610b71036e2f785e70c12173c1998843110a241437f86fd04f225e40e7840907e617ea06bc007070e290411e8211075102ce12382f680ef001c047830906160e1c112867d00ee25e40c2840e80ef001c1c38a3d148205cc11e40618a0e259a028c007011e00a418280610bee1754028852312710186182830906160e1c112806100ee035c212841f04d209344bc840f01f602cc25c40d7931a197203bc249031e25e43224061822e24ac03080770842256c211822904560992047c029000e0e1c047836701ae17c42ef85f70baa0fa421e862c81af0b9436680fb01ae165a047c15f011e001c1c3837d01b6146c28c8513098a133c25f84c30792059c26f85e90bc2261c32541678a62173c29985ef0c0a179c33286090666112c1e083bf064a221c07882d912e9035e51e816701f6031406b859482cf08f403781670229057e0af8006830b03ec218417381f61b320b3c0c30d99057e4118387023a165c07d80e309720054254411d948201f64cf823c80c3089c1354029823a001c1c3837d00520b4c18382e51116248437d80f701360534250848100fa28dc030808b0ed50476003802905ca0e1c08e834d022e04ae25c80fb0b2d0476172888b0d9a1bec08e812b109223b411c8a1081af04544d5806f075100a61a68370800f001c01480d712ca0d9c2d840d7805225942dd8965005216b418d85bd069e16e2014c029000e0d9c06b89650cbd035e01480d70222057c238852908162594063415f86a60d44345402981ae001c1b380290362059c0cf896502be144c1e489c91272189a0afc9a508ae08d4208815f03f5059e4b2865b02ce0a92014c1110052013c1a2819f1392259431041558996207206bc0d7020b259434240d7800e0d9c06b86950a1e18ec0658661049207b43ce87bf026a04e409d87870eee195438440d781ae04442da835108e214744ab89a5136613fc37783d312e219ca014c04f0052192a076c33309be139429286a5097e130c1fe83ae81af10cc21e869c8053044423940078052001c4b280d704ea002c082866301da17b430385e50bb60b5c266842e81db16e421983db08d206f41f885250d82170a005c54508ca149c29184c508de03b40aa85cd0bb6002c3014155811e27da076c5c10bc2002c2e840d78bde182c2f3843d0b9e09d406b860881b725542f1869881af0b6c16b408f87d20fc42e4405188de0b2402889b1011d001e003839c80e70b3c1b2400780e600a406d84cb055a10541fc8a2103d20f7c21582b9099227641408971035606b400c801d01ae019c041853b09ce014c071825101da) (ReplayFast.packedGroup 6 0x23aa001c005041a234c03a8831001e0e344c98a190f7203c44bb88e5007204044738003003a1bb405783b88007234c0b5817502f205c401088b1117623bc44d800311c50076146810b11c5003e03a8005001e00743768093013e02743a888e7117626141c7807306c60dda007c00f0dda0076002804311d5003e10688d311d203e403a809b1062001407e800f11ca028c07180fb003a02ec3dc82af11ce007c04882d511c6018c01080ce803f0a4403f400f80ea20c4011820d11a623a404d800f04f6120c03d400f80ea20c4032809b041a234c00280fd02ea05e407d8021117623bc00f800f11cd01d647580c506b201d4265409b800a03ec3dc88310ac61524021c0af0769007e471807f04dd0016438809b000a23ac1be837510e200141be801f078e23ac41881330ea201cc135401f815a21c2002c8710136029c4728871012a02ac46980f5016623a405180b90522078c4ed80fb11c601fc47386ed003e010c00240b9814e239405988e9014621c404a80ab090e03ec00f40b3814e281c47240a790e2029c056ca1d106204d410888e0814f03ec474829d10e200e404a80ab003e026e26a8831026a026a00fc7b911d2007c03f80a70043234c0b88020814f23a43dc80250f7621c200fc871004a03dc4ba88d310e203dc0a6801f014d0086010889a81370814470402991d600a423140958136025437689db0ea102ae07d8123086e165406281b881470a9c00482af11cd0086469816b02ea05e445888bb11de28bc010406380720a444724009853a0a8c472827111c5000e004800304c2234a004c1810182030c00d81c303821ae2001c00911d203e410b82a302ae071413a818103fa01fc0b0819d032a0e8c376800311ce018c16980b9072a23aa031c27d0976120c03189850ea1000e376815702c20e8c3dc82d500060244327883106b6045c125801a812315544ef408b8bba276c3784073893e0c344bc82e3015501be32c859905520504368812d0f0501361ca8028800f001c30c8615009a1882003c62100de188c219861500e6187c00386250c2224e42928523097e11bc4c4860f0a0609d416b8612800f166c037800680e701bc31180730c25001e30b811702222564003884880e7188430a833302b2031a037c06f0c42185422e86670802187c309861b074e183a037c60d00de189430883030c4624e4291846f1366166a037c6110c2e185431082c70b3604441aa84dd097e184c2bc859a80bf036c045833480b7088407d8214809b0d041bc89448097259431f40018002016a024c00100e5011e00080ec8083000402f403f800202ca003c001000d00a60008028807b00040c3403b80020f0a004c001001100ae000802a802300040e4400f80020b42005c00b086d00060828001007600f42a780a3000300041c78389071a035c18f856e80030124026800100220c54025806f02a619d407f814b0afe003c2b84011807e011a007c67500820044007803b007a243c08983290eba04f40a1883b035e0362023c04d000201240238311008200f4008800f007615ac2b7858102260bec3b08087027a050c2a0883f049e1faa023c00f0022215c08a80ac807f19d40744013871a0e4c4914001820a0244020803f007600f4023825904b603341c68389071e004c0068177012e246c48f8911100e0bcc00040cd808e024412d8105019a0e5c21583b707020cbc020803b048a03bc33c85750ae614f422389d1138d03360488049020a003c0668305072a020c06b83ef0ab10336020803b0cf203a42b74047820a02440238389007600f43594047808e02440668041007608bc29e854101d20e2c33c4047819a15342c280470aea021c069858e808f0244066854d020a00fc01d838903d2011a082c091009601240a940918122028e051851481ff010401e887d0fda221417685108147090c051809081df25944df856481d3010401e89210cd2244a06cc041007a23cc3fd832911ed035e020803d0dc9034e020803b0515033601f803b0c5102b601d803d0026202409e884881470d6401d867a812300ec082408b866e0cc2042c9650c6d01b61bc884880b70e240394037906a095440d401380de00dc3a880130e7204a427c87088027004c3a6803f04c2096400681d1036e259429c403780de004c3a6825d0e7200dc009874d007a1c6c008806d0e1204e408d875909c61caa01bc0370e721abc025801100b60364384812700df2594297405b802608843a640378d5e004c3a68011006e1c244c781f903ee09840d4403780261d3401f825d04c209643a8800d03a204b40db852c802700fc3a0803d0e3603ac0b5805b002613e438484bd0a69004e025801103d600dc39e8013034a1d440f88a08802707ac00980370e7a016c01f803d0e8205ac38d80eb00821d7c24386af004601bc384853503e212543a8819b001a02741f380d305321db423c875a806f07ac01b406f83d61a8202dc03d0e3601043af83290cea1d9a01bc04b0022282a00ac2a701f211da006c06f001a218401b87f1002a016c2b08827027e230412c88b90152114c12a844513b601c445d87ab0dce14fc066848b090a01ea037c00d10c200dc02d85610152005422289db048100de07e801502a600dc12a88c100b6209c05481410e8d00de02d88270a121eac0a488bb00de095c45c8201091a)) (q (ReplayFast.packedGroup 6 0x1a42ca8437008602b4124856c815b002411e4069849203ec06188dd04a6000c0048069022e1b6c1ac823c8157071c50a40a993d61aca049c09312450136215804c811302a40c98088814f0554444406b86f2094c035800900c20c5c1d4406b80d6036c00480a7143a267c22d8434814f094c004806080d7094c004806a810704fc40440238026273a005c035004603ac00540738b7a16ac2d785b91272149426885ad066601ca033c8d70e9a050c3fa40659092202409e876a8073019425540198b2615f405780830032019c2438563034a068400688470f921da44508025012e05bc05580a70072247c079847508ee291c23e82870746057201cc57d0f92158c2c981a5114202ac0d0800d02de019c3b48097004a02bc0418019090e069c15b890b015a0aec36382bf1236154c49283b3074a1a5c34380c9007102b62be83431245029e14b828112160a8c15080a6815707ac0f9801111b1029e48d838b123d028e4df815a814326fc050409f937e1be204ec9bf0ab5026e4df880c813326fc2db4095937e16ca049c9bf06dd02464df8684811b26fc33f407f937e0dca03ec51f046501ee4df82fd0b6d0116523804480ef191403483d880eb009401186c280e70cac063407184aa000a037c9ed05260c24215406b8c62222a02fc0fb0d690176008801a80b702dc31e402b9426072a00ec01d127e284c06f402980120032008c1090021005e1eb81d48023097400b80290d1a088c0088259132a02bc08e802b00ba09fc4b189f102c2082c037805a80bb101417483e1045a045a015c017005226543468223005500be2c18589025a000a014c017132e097412c8009005e26fc4b28028802f01744ed8259002e082435c4017802e097412c893d0012000c0e8805e802f088c12e894300ba194c057825d126e01ac00b808280d70974004805d126e01ac041406f80121a3427889db126e062c0c4805f832e1be202ec25d0006096412e896f00ba26fc0ad807680bb0024017405b84ba000a026c98d0c3a192a025c0fb0a9d0126061865703190116257804a807b029404e86f48077053c0a88009007610aa01cc27904ee129a018c4c9051210aa010c3910099006e131800904c9002e04e83c4801302d4130825b0036085400486b903860232004c26104be02d4005844503fa006c12d899d006205f401080090072117c36b81df001e23e201cc4cb00be2482018c25f1262002c05a82610036096c12f844503fa0de44d680210012077c0ad88fa804306441258164803f003c31c401b81fa002c4e0400f848e001a005c0390042077c0a7825f04c2096c0ec80dd0016006c2cd807d001e250c49b80310b4216a42cf801f058217e41b485a2806307bc1fa401f8b4e02142d489f90b49003e00d803903be166c03e800b029e008406e825f04c2096c0ec81e90012235c3df889d0b721b5c2db84ef036605c44fc800f0961006e0f4825b04c2097c0a781df004200e4005803103ce007c50a8213003601a435c401f8346037410a856d0ac600041c983b100ba007a01cc25f04b624ba018c02103be097c12d80310892096c12f81df004200c40a780dd00020da408b86ca8063053c06e80288017053c01080dd001500a6001815b0de604b43df400b8042077c0a7825f016a098412d83cd042a267c4fe896f075a24c40ce8029000201bc2cd807d0012235c45a88370de61efc0b581f1001500a6014859b00fa23ea014c6bb02b60b9a010c1df04be096c0fd86b5079a016a00fc8db131a1adc042401d93b615dc00e8593015209344a58088803b164c07d8632801f12940ae400b817e04844f240038006002404a88708013000c00487510132024c04b88e70dda22ec476838f11d602c421082b48013276c00186ed013e239c476838f08a601c2002c37d06f1000e001837d06f223b2001c01d00520024001800b006200743dc89db1472003a001c00511d2000c3fc832901462392005c0290012001400188ed00421d4447487f90652239400f801d0f72039c01280350016234c068889b027a20c4518864f0d1a0674169800d02ea0a4423d88e306260f5413682b28043000c2c8400b80061fe40a18038801300240148003001601d42c8400b803a1ee447588ed0712194c021800e801300a400480030ff200743dc80bd004a234c228800511d2000c3fc801d0f72039c010807f067a12442694009800a23a400187f9003a1ee405e80e7008a0a9c15182ab0012239c47188ef001600f446980e1092e124c25b8489009220841788339043901264eb82e105be193a01cc25911c100a6475802908c60e244764029800a00a200fc00511d2000c3fc832911ca007400f400580e60014438809506fa000c3fc801d0f72039c01280350b2204c409c80751062238446e800d00f625d4002887100061fe409888310092239c14d82a100722392002c00500e501ee0b481751162080c4694075803a00c64ed803080e7000c3fc89cf10e204c441885910506262a024c00300e5007600e80030ff201244188075015204f43a8407591d6007414f88ec80c70e5449440498982007201cc29111c5007600e88ed000600e40318049073e01ce520859080c700e447688eb008728b41ac843a807320c4438800302621fe200ec87100061fe408381311061000e00188ec801f152441840058726) (q (ReplayFast.packedGroup 6 0x13400680550015000e1bc8001801e0f4c00880070d6a040c0fd8151000600041c7805f002a005c00980cd0009005e32b8034802b003c1e9837b0005004e1c780090025004600382210155000e00180108017236c37d8809123a2484153800a8027004c0a880010af619bc05c82eb095e1b940474005800a000c1c4801500fa09540254015800a000c1c7838900e600644ae8009018d0016001838d071e0e24260868d01a200ec01880448007259400b8005000600541108255098207f200bc965000a07ac00a8003148627ac51c88570d1a088410a8295068e13040ff802902f6019c0208175083a0a5c10d84b507ce1bcc35781430d89005600180151482015c01f4015847a000c50e80468023045c001c0170492005c00180fb002200540024017800603ec00b801b13b61b2a00dc06d1091005e008884900e6005c03640039092020c47d801104aa000c032801104b2236c0088009001a0044424801b024a00e40da89cc8037276c37d4017831e022200ac2550d6900462cb821100c1003e4b28004800f08fc11d8005800a01cc008801500e2001a002c017002a003c002805b022d005e003824d001e0054003825500060254039845300d5003e00a800704aa000c00780730023027c00a8149000a043c04e81470135003e00a8007000a27c408b800f1472002412a814f02a2062405f80110d1a0b2c278840506be0e3c17484790af500464de81a91492005a007c0150012001400a811706ce1a34010800706b601cc4cb89f104aa053c0c480bf004a00ba003c005002a265c0398011148627c408b8009004600741ac800706ce0084346800f00360acc026401b836a053c004899f14720d1c0b18041052e0034033803d02ea107403a8990801f00244cb801b11f6003c00f8651019605fc2c1808c803700444f58214800f001400a8a39003a01fc1698453022e0d6400d8023046a00244cb80730022290c087802b00c61ac406480e500b60a3c00380270eae235447988bf00a223c404b802c8057001400a801d08a626b408b83590036008c11a800900e600440878007009a02d402d88fb004f003c048401d802a001451c80a88037007400ac0150036099c0398005002a006c015802703be28fc0518a1100ee0f640628079011500ae00a8005022e01cc1ac86e10155009e05689b713b6030c1ec401b802a001408b80730036009c50884e0804f001432b811700360d6400a843700e5006e002801b0ada276c11e401b80860054039801b0b29009628b81a907fe283200dc015000a27c406a80590756012200ac025003600543668072804b006c0398015000a08dc08b401b9422001200ac1a1001a006c00281170ada276c0cc81a7002a08f41ae824d015d006e002856d13b6068432b801504a2006c0d2823d06f201bc01280990db1009601385670aba0d2429d81dd0a4212b4259802505361e5403481b310a500964318851121a1e4a00dc00513b615b411e801b026e00142b6811706b2201a00dc00513b615b408b823d06b21da200ac3fb000b0014015801513b601cc1bc8001000a151c2be401580e6001425c893f000a153c00280730972100c02980dc800b0174027801b00e600440a4800500f620a44178729006600240118037104a210c0a181bb02ea025c3ed81db127e03f423f878500c6009400a883e80f70014001805d00360954036c8fb02821daa02ec9db003601cc50986ca809f248c00dc37b06f2006c12a81510002013c35c898306c5013e0398379000224fc49d8018803b0174039401b8006001600d8005003a0de405980d1016e00041ee836306f5007603980050036034411a809d0126053c05f809f139a021c036804f0e51006e0028073003a025404d84070022052411a801b048a01ec49a406b813a03244e68763013d00760048235003a01ac036c08109b101ae0398849009f044420880a0806b0b2c26c401d80e608d4000801d0ac5001611a8073023e00ac11a807313b60014000854709d9001604a8005005701cc0158430800f000c035806d009e01cc06d814b010a029c0088255132e008c1bc814b11b61f2c47d89231242106c0ba802506b6001c0da80bb07d200d41c18323067602942b48990800f001c4ff81bb0ed5029e03980db0296222c03980db0296029a042c02910ba0d6442f403582ea052c1f487e50706144c28e80a50602127424c812f043e00d40198144809f013c317843f0cc202c422b404f80e602f4027846b08e214744d98084817b18e4039809b0cda0c9c328408186c20b742a5405b819e02f402d80c080f7105403d406f80de0202018c031010100ee01d808081a307a404040cf83c20202066c1190101032620a8648818f10a40404055882a0152060c427010102fe0c18080817b253404040bb88ce020205cc41513c502de43d8080816b10541e540b387f20202057c415082502661828080811b10ac040c9650c9a259427f808d087a02cc04c8081018e19c41f680ae816702344e184ff0163144c1e48676815702ac13540af898e02364b2808c815b21bc3a7813b11bd02ae021801a80d31d2c3f9813710c9012e4b680010461010e124807304a600240218123023e02ac02540438086094c004806900021b7c21b82490cad01a6124800904a6010c0238117020e165421b836708c1010e46e82530012) (ReplayFast.packedGroup 0 0x1001e004401180070d6a03ec0818929088a1ab400482210006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13584 : (runProg 6 (evenMask 217) (s13584,get4 s13584 0) p13584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h46 h47 h64 h78 h79 h86 h91 h96 h103 h106 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s13584 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7280 u47 47),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1339 u89 89) u122 122),(R u117 Z2787 117),(R (R (R Z4897 u78 78) u115 115) u127 127)⟩,⟨⟨(R Z254 u22 22),(R Z7476 u47 47),(R Z254 u22 22),(R Z254 u22 22)⟩,(R Z1760 u106 106),Z3373,(R (R Z5583 u29 29) u127 127)⟩,⟨⟨(R u68 Z581 68),Z7803,(R u68 Z581 68),(R u68 Z581 68)⟩,Z2047,Z3833,Z6885⟩,⟨(R u68 Z1008 68),(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z4608 u107 107),Z7063⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7321,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 (R u91 Z1421 91) 96),Z2895,(R (R Z5232 u29 29) u124 124)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1831 4),Z3470,(R Z5800 u107 107)⟩,⟨⟨Z657,(R (R (R Z7847 u47 47) u64 64) u128 128),Z657,Z657⟩,Z2151,Z3881,Z6923⟩,⟨(R u86 Z1116 86),(R u57 (R u53 Z2512 53) 57),(R (R Z4789 u78 78) u106 106),Z7086⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1539 96),(R u57 Z2954 57),(R (R Z5523 u29 29) u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R Z7659 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1871,Z3647,(R Z6745 u47 47)⟩,⟨(R u15 Z719 15),(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z4220 u107 107),(R (R Z6970 u64 64) u128 128)⟩,⟨Z1160,Z2684,(R (R Z4839 u78 78) u106 106),Z7158⟩⟩,⟨⟨⟨Z175,(R (R Z7433 u64 64) u128 128),Z175,Z175⟩,(R u96 Z1649 96),(R (R Z3208 u125 125) u128 128),(R (R Z5565 u29 29) u127 127)⟩,⟨⟨(R Z517 u27 27),(R (R Z7740 u64 64) u128 128),(R Z517 u27 27),(R Z517 u27 27)⟩,Z1963,Z3741,(R Z6790 u47 47)⟩,⟨Z914,(R (R Z2344 u105 105) u125 125),(R (R Z4410 u29 29) u124 124),(R Z7024 u47 47)⟩,⟨(R u86 Z1212 86),(R u117 Z2751 117),(R (R Z4864 u78 78) u106 106),Z7191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1375 91),(R u53 Z2810 53),(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R Z1764 u106 106),Z3413,(R Z5705 u124 124)⟩,⟨⟨(R u68 Z589 68),(R (R Z7811 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2073,Z3859,(R (R Z6900 u64 64) u128 128)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2484,Z4686,Z7068⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7350 u47 47),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1481,(R Z2909 u128 128),Z5296⟩,⟨⟨(R u68 Z365 68),Z7576,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u4 Z1837 4),Z3495,(R Z5835 u124 124)⟩,⟨Z664,Z2198,Z3885,(R Z6929 u47 47)⟩,⟨(R u86 Z1123 86),Z2582,(R (R Z4798 u78 78) u127 127),Z7113⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u96 (R u91 Z1580 91) 96),(R (R Z3074 u59 59) u64 64),(R (R Z5544 u29 29) u106 106)⟩,⟨⟨Z453,(R (R Z7681 u64 64) u128 128),Z453,Z453⟩,(R u117 Z1903 117),Z3684,Z6766⟩,⟨Z758,(R (R Z2293 u107 107) u124 124),Z4246,Z6985⟩,⟨Z1165,(R (R Z2714 u115 115) u124 124),(R Z4845 u78 78),(R (R (R Z7169 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7443 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R u96 Z1657 96) u128 128),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R Z5569 u29 29) u124 124)⟩,⟨⟨(R u4 Z551 4),(R (R Z7762 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1971,Z3760,(R Z6844 u46 46)⟩,⟨(R u4 Z976 4),Z2377,(R (R Z4419 u29 29) u127 127),(R (R (R Z7033 u46 46) u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R u53 Z2755 53),(R (R Z4872 u78 78) u107 107),Z7197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7297,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u123 (R u91 Z1386 91) 123),(R u117 Z2836 117),(R (R Z5224 u29 29) u103 103)⟩,⟨⟨Z334,Z7510,Z334,Z334⟩,(R (R Z1814 u103 103) u115 115),Z3422,(R (R Z5765 u106 106) u124 124)⟩,⟨⟨(R u15 Z603 15),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u15 Z603 15),(R u15 Z603 15)⟩,(R Z2079 u103 103),Z3868,Z6908⟩,⟨(R u117 Z1067 117),Z2491,Z4714,Z7072⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1498 u89 89) u125 125),(R (R u57 Z2929 57) u59 59),(R Z5333 u29 29)⟩,⟨⟨(R u68 Z372 68),(R (R Z7596 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1853 68),Z3582,Z6732⟩,⟨(R u15 Z706 15),Z2243,(R (R Z4045 u78 78) u127 127),Z6940⟩,⟨(R u86 Z1127 86),(R (R Z2608 u113 113) u122 122),(R (R Z4818 u29 29) u78 78),Z7128⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7404,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u96 Z1633 96),(R u57 (R u53 Z3122 53) 57),(R (R (R Z5550 u29 29) u106 106) u127 127)⟩,⟨⟨Z464,Z7688,Z464,Z464⟩,(R Z1919 u103 103),Z3719,(R Z6775 u46 46)⟩,⟨(R u96 Z804 96),(R (R Z2318 u46 46) u47 47),(R Z4310 u127 127),(R (R Z7000 u64 64) u128 128)⟩,⟨Z1176,(R u53 Z2722 53),(R (R (R Z4849 u78 78) u103 103) u106 106),Z7176⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7452 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u65 Z1689 65),Z3337,(R Z5573 u29 29)⟩,⟨⟨(R u4 Z560 4),(R Z7773 u47 47),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1976,Z3778,(R Z6853 u47 47)⟩,⟨(R u4 Z984 4),(R (R Z2399 u78 78) u106 106),(R Z4528 u103 103),Z7038⟩,⟨Z1300,(R u53 Z2761 53),(R Z4879 u78 78),(R (R Z7237 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7303 u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1409,(R Z2880 u64 64),(R Z5228 u29 29)⟩,⟨⟨(R u4 Z341 4),Z7522,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1822 4),Z3456,(R (R Z5783 u106 106) u124 124)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z7836 u64 64) u128 128),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u57 Z2086 57),Z3876,(R Z6914 u47 47)⟩,⟨(R u86 Z1110 86),Z2502,(R Z4730 u127 127),(R Z7078 u46 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7378,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 Z1527 96),(R u57 Z2950 57),(R (R Z5339 u29 29) u127 127)⟩,⟨⟨(R u68 Z379 68),(R (R Z7642 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1860 68),Z3613,Z6738⟩,⟨(R u15 Z711 15),Z2256,(R Z4200 u29 29),(R (R Z6945 u64 64) u128 128)⟩,⟨Z1135,Z2667,(R (R (R Z4823 u29 29) u78 78) u124 124),(R (R Z7136 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7423,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 Z1638 96),(R (R Z3182 u46 46) u64 64),(R (R Z5561 u29 29) u115 115)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z490 u106 106),(R Z490 u106 106)⟩,(R Z1948 u46 46),Z3733,Z6783⟩,⟨Z864,Z2325,(R (R Z4388 u29 29) u107 107),(R (R Z7008 u64 64) u128 128)⟩,⟨Z1182,(R u117 Z2740 117),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7184 u46 46)⟩⟩,⟨⟨⟨Z228,Z7468,Z228,Z228⟩,Z1729,Z3353,(R (R Z5579 u29 29) u115 115)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z2030,Z3827,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩,⟨(R u4 Z990 4),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z4574 u106 106),Z7053⟩,⟨Z1328,(R u117 (R u86 Z2783 86) 117),(R Z4887 u78 78),(R (R Z7256 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7282 u64 64) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1372 91),(R u117 (R u86 Z2788 86) 117),(R Z4899 u78 78)⟩,⟨⟨(R Z276 u78 78),(R (R Z7478 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1761,Z3375,(R (R Z5584 u29 29) u124 124)⟩,⟨⟨(R u68 Z583 68),Z7806,(R u68 Z583 68),(R u68 Z583 68)⟩,Z2067,Z3837,Z6886⟩,⟨(R u68 Z1012 68),(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z4614 u107 107),(R Z7064 u46 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7338,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u96 (R u91 Z1425 91) 96),Z2901,(R Z5233 u29 29)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1833 4),Z3471,(R Z5812 u107 107)⟩,⟨⟨Z658,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z658,Z658⟩,(R Z2157 u46 46),Z3882,Z6926⟩,⟨(R u86 Z1118 86),Z2560,(R Z4791 u78 78),Z7087⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z7389 u47 47),(R u4 Z146 4),(R u4 Z146 4)⟩,(R u96 (R u86 Z1541 86) 96),(R u57 Z2955 57),(R (R Z5527 u29 29) u115 115)⟩,⟨⟨(R u65 Z418 65),(R (R Z7666 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u53 Z1874 53),Z3651,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u15 Z722 15),(R (R Z2290 u106 106) u107 107),Z4230,Z6976⟩,⟨Z1161,Z2704,(R (R Z4840 u78 78) u107 107),(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7437,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R u96 Z1654 96) u128 128),(R (R Z3209 u122 122) u125 125),(R Z5566 u29 29)⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z7747 u64 64) u128 128),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,Z1964,Z3756,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u91 Z948 91),(R (R Z2346 u105 105) u125 125),(R Z4414 u29 29),(R (R Z7026 u64 64) u128 128)⟩,⟨(R u96 Z1213 96),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z4865 u78 78) u106 106) u124 124),Z7192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7292 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u123 (R u91 Z1376 91) 123),(R u53 Z2817 53),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,Z1782,Z3417,(R (R Z5715 u103 103) u106 106)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2076,Z3860,Z6901⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2485,(R Z4690 u127 127),Z7069⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7353,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1487,(R Z2910 u128 128),(R Z5310 u124 124)⟩,⟨⟨(R u68 Z366 68),(R (R Z7577 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1838 4),Z3546,(R Z5852 u127 127)⟩,⟨Z666,(R (R Z2210 u47 47) u59 59),(R Z3982 u78 78),(R (R Z6931 u64 64) u128 128)⟩,⟨(R u86 Z1124 86),Z2585,(R (R (R Z4815 u29 29) u78 78) u103 103),(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7397 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u96 Z1581 96),(R (R Z3075 u59 59) u64 64),(R (R (R Z5546 u29 29) u106 106) u115 115)⟩,⟨⟨Z459,(R (R (R Z7684 u46 46) u64 64) u128 128),Z459,Z459⟩,(R u117 Z1905 117),Z3686,Z6767⟩,⟨(R u15 Z762 15),(R (R Z2294 u106 106) u124 124),(R Z4250 u127 127),Z6986⟩,⟨Z1169,(R (R Z2717 u115 115) u124 124),(R (R Z4846 u78 78) u124 124),(R (R (R Z7171 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7444,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R u96 Z1658 96) u128 128),(R (R Z3235 u47 47) u64 64),(R Z5570 u29 29)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1972,Z3763,(R Z6845 u47 47)⟩,⟨(R u4 Z978 4),Z2388,(R Z4480 u107 107),(R (R (R Z7035 u47 47) u64 64) u128 128)⟩,⟨Z1288,(R u53 Z2756 53),(R (R (R Z4873 u78 78) u107 107) u124 124),(R Z7198 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7298,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u123 (R u91 Z1387 91) 123),(R (R (R Z2857 u103 103) u115 115) u127 127),(R (R Z5225 u29 29) u106 106)⟩,⟨⟨(R u4 Z335 4),(R (R Z7511 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R (R Z1816 u103 103) u107 107) u115 115),Z3424,(R Z5766 u106 106)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R Z2080 u103 103),Z3873,Z6910⟩,⟨(R u117 Z1069 117),Z2493,(R Z4718 u127 127),Z7075⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7365,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2947 57),(R (R Z5335 u29 29) u115 115)⟩,⟨⟨(R u68 Z373 68),(R Z7601 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1854 68),Z3583,Z6733⟩,⟨(R u15 Z707 15),Z2245,(R (R Z4047 u78 78) u127 127),Z6941⟩,⟨(R u86 Z1128 86),(R Z2609 u113 113),(R (R Z4819 u29 29) u78 78),(R Z7133 u46 46)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7405,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 Z1634 96),(R (R Z3179 u46 46) u64 64),(R (R Z5552 u29 29) u107 107)⟩,⟨⟨Z466,(R (R Z7696 u64 64) u128 128),Z466,Z466⟩,Z1924,Z3725,(R (R Z6778 u64 64) u128 128)⟩,⟨(R (R Z806 u78 78) u79 79),(R (R Z2319 u46 46) u47 47),(R Z4374 u29 29),Z7004⟩,⟨Z1177,(R u53 Z2724 53),(R (R (R Z4850 u78 78) u103 103) u107 107),Z7178⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7456,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u65 Z1692 65),Z3341,(R (R Z5576 u29 29) u127 127)⟩,⟨⟨(R u4 Z561 4),(R Z7779 u47 47),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1984,Z3780,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u4 Z986 4),(R (R Z2400 u78 78) u106 106),(R (R Z4544 u103 103) u124 124),Z7042⟩,⟨Z1302,(R u117 Z2780 117),(R (R Z4880 u78 78) u124 124),Z7242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7304 u47 47),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1415 u27 27) u32 32),(R Z2881 u64 64),(R Z5229 u29 29)⟩,⟨⟨(R u4 Z345 4),(R (R Z7530 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1825 4),Z3458,(R Z5784 u106 106)⟩,⟨⟨Z653,(R (R (R Z7839 u46 46) u64 64) u128 128),Z653,Z653⟩,(R u57 Z2089 57),Z3877,(R (R Z6916 u64 64) u128 128)⟩,⟨(R u86 Z1113 86),(R Z2503 u128 128),(R (R Z4770 u29 29) u78 78),(R Z7079 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7380 u47 47),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 (R u86 Z1528 86) 96),(R u57 Z2951 57),(R Z5396 u127 127)⟩,⟨⟨Z387,(R (R Z7651 u64 64) u128 128),Z387,Z387⟩,(R u68 Z1862 68),Z3620,Z6740⟩,⟨(R u15 Z713 15),Z2259,(R Z4210 u103 103),Z6952⟩,⟨Z1137,Z2671,(R (R Z4824 u29 29) u78 78),(R Z7141 u46 46)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7428,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u96 Z1640 96),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z5562 u29 29)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R Z1949 u46 46),Z3735,Z6787⟩,⟨(R Z885 u22 22),Z2330,(R Z4390 u29 29),(R (R Z7015 u64 64) u128 128)⟩,⟨(R (R Z1203 u22 22) u32 32),(R u117 Z2741 117),(R (R Z4857 u78 78) u103 103),(R Z7185 u47 47)⟩⟩,⟨⟨⟨(R Z249 u22 22),Z7469,(R Z249 u22 22),(R Z249 u22 22)⟩,Z1734,Z3355,(R (R (R Z5580 u29 29) u115 115) u127 127)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2033,Z3828,(R (R (R Z6882 u47 47) u64 64) u128 128)⟩,⟨(R u68 Z999 68),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R Z4578 u106 106) u124 124),Z7055⟩,⟨(R (R Z1336 u89 89) u122 122),(R u117 Z2784 117),(R (R Z4893 u78 78) u127 127),(R Z7262 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7286 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1373 91),(R u117 (R u86 Z2789 86) 117),(R (R Z4900 u78 78) u127 127)⟩,⟨⟨Z281,(R Z7480 u47 47),Z281,Z281⟩,(R Z1762 u106 106),Z3376,(R (R Z5586 u29 29) u127 127)⟩,⟨⟨(R u68 Z586 68),(R Z7809 u47 47),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2070,Z3854,Z6894⟩,⟨(R u68 Z1015 68),Z2481,(R (R Z4620 u107 107) u127 127),(R Z7065 u47 47)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7340 u47 47),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u96 (R u91 Z1426 91) 96),Z2904,(R (R Z5234 u29 29) u127 127)⟩,⟨⟨(R u4 Z353 4),Z7567,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1834 4),Z3489,Z5826⟩,⟨⟨Z660,(R (R (R Z7851 u46 46) u64 64) u128 128),Z660,Z660⟩,(R Z2159 u46 46),Z3883,Z6927⟩,⟨(R u86 Z1119 86),Z2576,(R Z4793 u78 78),Z7093⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7391 u64 64) u128 128),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1553,Z3072,(R (R (R Z5537 u29 29) u103 103) u115 115)⟩,⟨⟨(R u65 Z424 65),(R (R Z7672 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u53 Z1879 53),Z3675,(R (R Z6763 u64 64) u128 128)⟩,⟨(R (R u15 Z727 15) u47 47),(R (R (R Z2291 u106 106) u107 107) u124 124),Z4238,(R Z6978 u46 46)⟩,⟨Z1162,Z2705,(R Z4841 u78 78),(R Z7164 u47 47)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7438,(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R u96 Z1655 96) u128 128),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R Z5567 u29 29) u115 115)⟩,⟨⟨Z546,(R (R Z7753 u64 64) u128 128),Z546,Z546⟩,Z1965,Z3758,Z6823⟩,⟨(R Z966 u115 115),(R (R Z2347 u105 105) u125 125),(R Z4416 u29 29),(R Z7028 u47 47)⟩,⟨(R u96 Z1217 96),Z2753,(R (R Z4866 u78 78) u106 106),Z7193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7294,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u123 (R u91 Z1377 91) 123),(R u53 Z2820 53),(R Z5194 u29 29)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z7488 u64 64) u128 128),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1787,Z3418,(R Z5736 u103 103)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z2077 u103 103),Z3861,Z6902⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2487,(R (R Z4698 u115 115) u124 124),Z7070⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7358 u46 46),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1495 u89 89) u125 125),(R Z2911 u128 128),(R (R Z5329 u29 29) u103 103)⟩,⟨⟨(R u68 Z367 68),Z7586,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1848 68),Z3547,(R Z6727 u46 46)⟩,⟨Z669,(R (R Z2212 u47 47) u59 59),(R Z3984 u78 78),Z6934⟩,⟨(R u86 Z1125 86),Z2602,(R (R (R Z4816 u29 29) u78 78) u106 106),Z7119⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7399,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 (R u91 Z1584 91) 96),(R u57 (R u53 Z3110 53) 57),(R (R Z5547 u29 29) u106 106)⟩,⟨⟨Z461,(R (R (R Z7686 u47 47) u64 64) u128 128),Z461,Z461⟩,(R u117 Z1907 117),Z3708,Z6769⟩,⟨(R Z784 u32 32),Z2295,(R Z4252 u127 127),(R (R Z6991 u64 64) u128 128)⟩,⟨Z1172,(R Z2718 u124 124),(R Z4847 u78 78),(R (R Z7172 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7449 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1659,(R (R Z3237 u47 47) u59 59),(R (R Z5571 u29 29) u127 127)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1973,Z3775,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u4 Z980 4),(R (R Z2396 u78 78) u106 106),(R Z4502 u124 124),(R (R Z7036 u64 64) u128 128)⟩,⟨Z1291,(R u53 Z2758 53),(R (R Z4874 u78 78) u107 107),(R Z7199 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7301,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 (R Z1388 u89 89) 91),Z2859,(R (R Z5226 u29 29) u107 107)⟩,⟨⟨(R u4 Z339 4),Z7513,(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R (R Z1817 u103 103) u107 107) u115 115),Z3427,(R (R Z5767 u106 106) u127 127)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z7834 u47 47),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R Z2081 u103 103),Z3874,Z6911⟩,⟨(R u86 Z1103 86),Z2495,(R Z4722 u124 124),Z7076⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7367 u47 47),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1500,(R u57 Z2948 57),(R Z5336 u29 29)⟩,⟨⟨(R u68 Z377 68),(R (R Z7604 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1857 68),Z3585,Z6735⟩,⟨(R u15 Z708 15),Z2248,Z4190,(R Z6942 u46 46)⟩,⟨Z1129,(R (R Z2611 u113 113) u122 122),(R (R (R Z4821 u29 29) u78 78) u115 115),(R Z7134 u47 47)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z7411,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u96 Z1635 96),(R Z3180 u64 64),(R (R (R Z5554 u29 29) u107 107) u115 115)⟩,⟨⟨(R Z487 u78 78),(R Z7702 u47 47),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1937,Z3727,Z6780⟩,⟨(R u1 Z814 1),(R Z2320 u46 46),(R (R Z4378 u29 29) u103 103),(R Z7005 u46 46)⟩,⟨Z1178,(R u53 Z2728 53),(R (R Z4851 u78 78) u103 103),Z7179⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7458 u47 47),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1712,Z3351,(R (R Z5577 u29 29) u115 115)⟩,⟨⟨(R u4 Z563 4),(R Z7784 u47 47),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1998 u47 47),Z3782,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u4 Z987 4),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z4552 u103 103) u127 127),Z7048⟩,⟨Z1305,(R u117 Z2781 117),(R Z4881 u78 78),(R (R Z7247 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7306 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1418 u27 27),(R Z2883 u64 64),(R (R Z5230 u29 29) u115 115)⟩,⟨⟨(R u4 Z346 4),(R (R Z7538 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1827 4),Z3460,(R (R (R Z5787 u106 106) u124 124) u127 127)⟩,⟨⟨Z654,(R (R (R Z7841 u47 47) u64 64) u128 128),Z654,Z654⟩,(R u57 Z2095 57),Z3878,Z6917⟩,⟨(R u86 Z1114 86),(R Z2505 u128 128),(R Z4782 u78 78),(R (R Z7081 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7383,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1530 96),(R u57 Z2952 57),Z5401⟩,⟨⟨(R u1 Z389 1),(R Z7656 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1863 68),Z3635,Z6743⟩,⟨(R u15 Z716 15),Z2264,(R Z4212 u103 103),(R (R Z6958 u64 64) u128 128)⟩,⟨Z1146,Z2677,(R (R (R Z4825 u29 29) u78 78) u127 127),(R Z7142 u47 47)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7430 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 Z1644 96),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z5563 u29 29) u124 124)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z7737 u46 46),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1959,Z3737,Z6788⟩,⟨(R Z890 u22 22),Z2336,(R Z4398 u29 29),(R Z7019 u47 47)⟩,⟨(R (R Z1208 u22 22) u32 32),(R u117 Z2744 117),(R (R (R Z4859 u78 78) u106 106) u107 107),(R (R Z7187 u64 64) u128 128)⟩⟩,⟨⟨⟨Z250,(R Z7471 u47 47),Z250,Z250⟩,Z1738,Z3357,(R (R Z5581 u29 29) u124 124)⟩,⟨⟨(R u68 Z577 68),Z7797,(R u68 Z577 68),(R u68 Z577 68)⟩,Z2038,Z3829,(R (R Z6883 u64 64) u128 128)⟩,⟨(R u68 Z1002 68),Z2454,(R Z4582 u106 106),Z7056⟩,⟨(R (R Z1337 u89 89) u122 122),(R u117 Z2785 117),(R (R (R Z4895 u78 78) u115 115) u124 124),(R (R Z7264 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u123 (R u91 Z1374 91) 123),(R u53 Z2808 53),(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R u15 Z301 15),(R (R Z7482 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R Z1763 u106 106),Z3380,Z5694⟩,⟨⟨(R u68 Z587 68),Z7810,(R u68 Z587 68),(R u68 Z587 68)⟩,Z2071,Z3858,(R Z6897 u46 46)⟩,⟨(R u68 Z1016 68),Z2482,(R Z4682 u124 124),(R (R Z7067 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1476,(R Z2907 u128 128),(R Z5260 u103 103)⟩,⟨⟨(R u68 Z361 68),(R Z7574 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1836 4),Z3491,Z5833⟩,⟨⟨Z663,(R (R (R Z7852 u47 47) u64 64) u128 128),Z663,Z663⟩,(R Z2161 u46 46),Z3884,(R Z6928 u46 46)⟩,⟨(R u86 Z1122 86),Z2581,(R Z4795 u78 78),Z7096⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u15 Z1573 15),(R (R Z3073 u59 59) u64 64),(R (R Z5540 u29 29) u103 103)⟩,⟨⟨Z440,(R (R Z7677 u64 64) u128 128),Z440,Z440⟩,(R u53 Z1885 53),Z3677,Z6764⟩,⟨(R (R u15 Z729 15) u47 47),(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z4242 u124 124),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1163,(R (R Z2713 u115 115) u124 124),(R Z4843 u78 78),(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7439,(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R u96 Z1656 96) u128 128),(R (R Z3233 u59 59) u64 64),(R Z5568 u29 29)⟩,⟨⟨(R u4 Z548 4),(R (R Z7758 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1970,Z3759,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u4 Z973 4),Z2376,(R (R Z4418 u29 29) u127 127),(R (R Z7030 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R u53 Z2754 53),(R (R (R Z4867 u78 78) u106 106) u127 127),Z7196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7295,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1384 91),(R u53 Z2821 53),(R Z5223 u29 29)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z7501,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R (R Z1813 u103 103) u107 107),Z3420,(R (R Z5750 u103 103) u124 124)⟩,⟨⟨Z599,(R Z7824 u47 47),Z599,Z599⟩,(R Z2078 u103 103),Z3866,Z6905⟩,⟨(R u117 Z1064 117),Z2489,(R (R Z4708 u115 115) u127 127),Z7071⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7359 u47 47),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1497 u125 125),(R u57 Z2917 57),(R Z5332 u29 29)⟩,⟨⟨(R u68 Z371 68),(R (R Z7587 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1851 68),Z3550,(R (R Z6730 u64 64) u128 128)⟩,⟨(R Z675 u46 46),Z2242,(R (R Z3996 u29 29) u78 78),Z6937⟩,⟨(R u86 Z1126 86),(R (R Z2607 u113 113) u122 122),(R (R (R Z4817 u29 29) u78 78) u107 107),Z7123⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7400,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u91 Z1590 91),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5548 u29 29) u106 106) u124 124)⟩,⟨⟨Z462,(R (R Z7687 u64 64) u128 128),Z462,Z462⟩,(R u117 Z1914 117),Z3710,Z6774⟩,⟨(R u96 Z803 96),(R (R Z2316 u46 46) u47 47),(R Z4258 u29 29),(R Z6998 u47 47)⟩,⟨Z1175,(R u53 Z2721 53),(R (R Z4848 u78 78) u127 127),Z7173⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7450 u47 47),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u1 Z1663 1),Z3331,(R (R Z5572 u29 29) u115 115)⟩,⟨⟨(R u4 Z557 4),(R (R Z7768 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1974,Z3776,(R Z6852 u46 46)⟩,⟨(R u4 Z982 4),(R (R Z2397 u78 78) u106 106),(R (R Z4520 u103 103) u107 107),Z7037⟩,⟨Z1299,(R u53 Z2759 53),(R (R (R Z4875 u78 78) u107 107) u127 127),(R (R Z7201 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7302,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1394,Z2878,(R Z5227 u29 29)⟩,⟨⟨(R u4 Z340 4),Z7520,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1818,Z3428,(R Z5775 u106 106)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z7835,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z2082,Z3875,(R Z6913 u46 46)⟩,⟨(R u86 Z1105 86),Z2498,(R (R Z4726 u124 124) u127 127),Z7077⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7369 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1519,(R u57 Z2949 57),(R (R Z5337 u29 29) u124 124)⟩,⟨⟨(R u68 Z378 68),Z7641,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1859 68),Z3586,Z6736⟩,⟨(R u15 Z710 15),Z2254,(R Z4198 u29 29),(R Z6943 u47 47)⟩,⟨Z1134,Z2666,(R (R Z4822 u29 29) u78 78),Z7135⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7412,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 Z1637 96),(R (R Z3181 u46 46) u64 64),(R Z5560 u29 29)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z7704 u64 64) u128 128),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R Z1945 u46 46),Z3729,Z6781⟩,⟨(R u65 Z840 65),Z2323,(R (R Z4382 u29 29) u106 106),(R Z7006 u47 47)⟩,⟨Z1180,(R u117 Z2737 117),(R (R Z4855 u78 78) u103 103),Z7182⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7460 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1723,Z3352,(R (R (R Z5578 u29 29) u115 115) u124 124)⟩,⟨⟨(R u4 Z564 4),(R Z7788 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z2001 u47 47),Z3823,(R (R Z6877 u64 64) u128 128)⟩,⟨(R u4 Z989 4),(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z4566 u106 106),(R (R Z7052 u64 64) u128 128)⟩,⟨Z1326,(R u117 Z2782 117),(R (R Z4882 u78 78) u127 127),Z7248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7309,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1419 u27 27) u32 32),Z2891,(R Z5231 u29 29)⟩,⟨⟨(R u4 Z347 4),Z7544,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1828 4),Z3465,(R Z5794 u107 107)⟩,⟨⟨Z655,(R (R (R Z7845 u46 46) u64 64) u128 128),Z655,Z655⟩,Z2145,Z3880,Z6920⟩,⟨(R u86 Z1115 86),(R Z2506 u128 128),(R Z4787 u78 78),Z7084⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7385 u47 47),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u96 (R u86 Z1537 86) 96),(R u57 Z2953 57),(R (R Z5522 u29 29) u106 106)⟩,⟨⟨(R u1 Z392 1),(R Z7657 u47 47),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1864 68),Z3641,(R Z6744 u46 46)⟩,⟨(R u15 Z717 15),Z2268,(R Z4214 u106 106),(R Z6967 u46 46)⟩,⟨Z1158,Z2683,(R (R Z4838 u78 78) u103 103),(R (R Z7144 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7431 u47 47),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u96 Z1646 96),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z5564 u29 29)⟩,⟨⟨Z493,(R Z7738 u47 47),Z493,Z493⟩,Z1961,Z3739,(R Z6789 u46 46)⟩,⟨(R u86 Z908 86),(R (R Z2342 u105 105) u125 125),(R Z4406 u29 29),(R (R Z7021 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R u117 Z2745 117),(R (R Z4860 u78 78) u106 106),Z7190⟩⟩,⟨⟨⟨(R Z251 u22 22),Z7474,(R Z251 u22 22),(R Z251 u22 22)⟩,Z1750,Z3359,(R Z5582 u29 29)⟩,⟨⟨(R u68 Z580 68),Z7798,(R u68 Z580 68),(R u68 Z580 68)⟩,Z2046,Z3830,Z6884⟩,⟨(R u68 Z1006 68),Z2472,(R Z4596 u107 107),Z7058⟩,⟨(R (R Z1338 u89 89) u122 122),(R u117 (R u86 Z2786 86) 117),(R (R Z4896 u78 78) u115 115),(R Z7275 u47 47)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13584 ok13584)
