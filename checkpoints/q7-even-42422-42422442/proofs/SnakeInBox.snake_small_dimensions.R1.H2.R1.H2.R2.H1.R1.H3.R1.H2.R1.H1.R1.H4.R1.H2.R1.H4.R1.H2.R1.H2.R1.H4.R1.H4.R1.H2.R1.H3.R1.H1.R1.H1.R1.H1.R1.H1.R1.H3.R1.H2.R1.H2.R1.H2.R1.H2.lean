import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 13960183888) (lf 57349)) (node (lf 3288670217) (lf 1116985074618007580) (lf 3288670217) (lf 3288670217)) (node (lf 12249124504285802479684) (lf 9298276005921082507318) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16846282987) (lf 12617613324) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187370117) (lf 109962102112284) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 7084306415907579953182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 950367282910494732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 846773496901402644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 532505) (lf 100066832859176) (lf 532505) (lf 532505)) (node (lf 9224371956932425629850) (lf 1827004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 936846589766008882) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282395) (lf 9297933715856727310360) (lf 105014166282395) (lf 105014166282395)) (node (lf 581699) (lf 9372026947921477763116) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 846773498377797674) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3441009) (lf 130855843250256) (lf 1335443)) (node (lf 8560081976655523119240) (lf 16107044892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113813078204559) (lf 9371900858127027437632) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 747685508603494414) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 927831144039825438) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607913) (lf 109961766567966) (lf 132504104607913) (lf 132504104607913)) (node (lf 778263) (lf 1062965520469164052) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 12617678868) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1080980466318344259) (lf 1237015) (lf 1237015)) (node (lf 16845873323) (lf 8265006128515753967656) (lf 16845873323) (lf 16845873323)) (node (lf 794719) (lf 6124949611188743929864) (lf 794719) (lf 794719)) (node (lf 1711436586065690716) (lf 1071986464424575084) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1008911880453079192) (lf 8855256894083166552088) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302198343) (lf 131954281152576) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 7231790286609372577804) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 9003074050948594499626) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 1116998268757737500) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 9298167929425630068808) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 8707800029585975410702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11543879818) (lf 1080956277062393896) (lf 11543879818) (lf 11543879818)) (node (lf 303125) (lf 7600923336363444011038) (lf 303125) (lf 303125)) (node (lf 5973385289) (lf 950373881590972452) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 103365100175396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 927825091356753944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 738678308946083848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902398014) (lf 6567833613938326896676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 8855392002071987912728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 136353669906516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 6493992581253686394892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 107763951239216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884139) (lf 1008922871206674460) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353737) (lf 9372063014101892137072) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 1098966279941685268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288457225) (lf 14228676692) (lf 3288457225) (lf 3288457225)) (node (lf 1107989974220161190) (lf 9150512888952648220702) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007643) (lf 1044957720908464176) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 103365502828586) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302683) (lf 9150296712871999160344) (lf 1302683) (lf 1302683)) (node (lf 1144019871287656606) (lf 9371765739143089799212) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 7010555456314998652936) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 114360215797796) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 864777994168942620) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747592) (lf 8265006136212335362102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 6567833600744187363340) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391829) (lf 114361155321906) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 16376103028) (lf 1106053)) (node (lf 97318121824421) (lf 900814488306286620) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802430476) (lf 8265042170506912530496) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9224444023324234301610) (lf 8707745985290935238668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803497552822404) (lf 116561319460892) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288703017) (lf 9297915704756752678942) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206549) (lf 1098994316951322636) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 8781442893991406600212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946361877) (lf 900827140743299136) (lf 1946361877) (lf 1946361877)) (node (lf 991257) (lf 123156577386536) (lf 991257) (lf 991257)) (node (lf 8389402717) (lf 1062965524495695952) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 107764757299268) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014031999119) (lf 109961363914776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6493893502061884063756) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8560090984400371990570) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 130857453863016) (lf 1409359877)) (node (lf 1342096881098178570) (lf 864791188308672540) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8191291231262545068174) (lf 9150666030031676768320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 936836692953399310) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 1134993975837745182) (lf 11476885643) (lf 11476885643)) (node (lf 131954281685160) (lf 136350046027806) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038938879508502) (lf 122606553661476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 8707908119275567382548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 16845889707) (lf 9371810772940340330536) (lf 16845889707) (lf 16845889707)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 6494001601647080685604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 7379562404179991855128) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 116561655005256) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 738678309214519308) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 846774598292095024) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 954873077803057180) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 9371900865823608832078) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 129751902421006) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5301854223) (lf 1008913530458210348) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 9150449838557864919070) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 14161313828) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863572) (lf 1044925284241702948) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88520954912905) (lf 1134990677302804504) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 116559775957036) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 855771899257929736) (lf 876645) (lf 876645)) (node (lf 140204578889919) (lf 9002803831672416895012) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10847144912192706764834) (lf 9150593950447406153752) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147973) (lf 136354475212896) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8707601870102859120652) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 114361021104176) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1144030862041055260) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430990) (lf 1004392885984198664) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 6567779561946705330196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435924489) (lf 16912769148) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 9150539910550412492830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 14966718512) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 1098971778305130538) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164980977407000588) (lf 6715371531134182948888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 9150485875051465343020) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990819) (lf 9002812823478508863496) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 130852890460196) (lf 3457297) (lf 3457297))) (node (node (lf 3288670247) (lf 1008893184392282140) (lf 3288670247) (lf 3288670247)) (node (lf 614411) (lf 7822320307239519846454) (lf 614411) (lf 614411)) (node (lf 8855486620552901755048) (lf 7674638245168773726220) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539285) (lf 127555295051826) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 129755526299716) (lf 1597573)) (node (lf 128104984289447) (lf 1116987273641295900) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 7822347334334842257472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 114358605185036) (lf 8389533805) (lf 8389533805))) (node (node (lf 900812294652502148) (lf 139651063988252) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362477609) (lf 7379472335485979164702) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364884) (lf 122606285078542) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587504) (lf 8707664924895688933396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83418980732527781374738436) (lf 1135014321366990912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819341491) (lf 139649252048936) (lf 12819341491) (lf 12819341491)) (node (lf 6241820701) (lf 15973638254) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 936856485370658884) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 131951596797976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 131953610063926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8781289767206029213708) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 882808892466692138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1342130965958639626) (lf 1116992771199516700) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1712209) (lf 9372081002112122585152) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 7674638246268285353998) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 106507) (lf 1144021518340046878) (lf 106507) (lf 106507)) (node (lf 16308920467) (lf 7379517371482252951582) (lf 16308920467) (lf 16308920467)) (node (lf 1827015) (lf 122609506451536) (lf 1827015) (lf 1827015)) (node (lf 8389599349) (lf 9003074038853966594068) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1144052856904466556) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065121946) (lf 9150539916047970631720) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 6493893499862860808200) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 91270471270436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 9371810764144247308312) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 103364831576076) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9002812845468741419056) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292645) (lf 1135017065582231580) (lf 97318390292645) (lf 97318390292645)) (node (lf 925777) (lf 9372062995410194464846) (lf 925777) (lf 925777)) (node (lf 1144046262788374758) (lf 765699907515662356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394254614662) (lf 1144021519279570988) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7986405415) (lf 7822320294045380313118) (lf 7986405415) (lf 7986405415)) (node (lf 8120901657) (lf 122608164323366) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 765703206855852070) (lf 2023543) (lf 2023543))) (node (node (lf 87971199107208) (lf 86871619387416) (lf 87971199107208) (lf 87971199107208)) (node (lf 17114341567) (lf 138550008840236) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 6493992579054663139336) (lf 1925349) (lf 1925349)) (node (lf 1148555359906676926) (lf 9002812838871671652388) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875314855) (lf 9372026936926361485336) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 91268860657676) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490125) (lf 8781713125362212110384) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899151881) (lf 107213658325020) (lf 4899151881) (lf 4899151881)) (node (lf 103915460010125) (lf 1117024657037197340) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 1044957718224109576) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 90169885884436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080049508360) (lf 878307492667850806) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 991287) (lf 9150666011339979096094) (lf 991287) (lf 991287)) (node (lf 2056415) (lf 14161428530) (lf 2056415) (lf 2056415)) (node (lf 8121131113) (lf 936845490254381104) (lf 8121131113) (lf 8121131113))) (node (node (lf 1279072873654419468) (lf 9150341748868272947224) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 869299194305052832) (lf 9371873825534146887724) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 12617580552) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 1044938478783889446) (lf 3408153) (lf 3408153))) (node (node (lf 7046766631) (lf 1144001175226662940) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 7822347328837284118582) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976939) (lf 8560090967907697573900) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 130853829984306) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 8781695128555888640080) (lf 1597575)) (node (lf 128104447385737) (lf 13422362652) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300559) (lf 8265096213702441074752) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 129751768203276) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333661736) (lf 9297933719155262193694) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974937) (lf 14161133582) (lf 974937) (lf 974937)) (node (lf 1085497268139327664) (lf 936852086518841364) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954846693886673028) (lf 1135017070347386952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685041835) (lf 8264961092519480180776) (lf 12685041835) (lf 12685041835)) (node (lf 15101305045) (lf 16376389748) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 13959954512) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 7084369463003828371480) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026930679425286276) (lf 109964048269376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 6272559594774731063308) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 107763548586026) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 927847081589604380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 663631) (lf 9150512912042392404040) (lf 663631) (lf 663631)) (node (lf 69826438324303) (lf 12617629710) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3020136461) (lf 878301994170105896) (lf 3020136461) (lf 3020136461)) (node (lf 958515) (lf 9150404802561591132190) (lf 958515) (lf 958515)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 747687708834709540) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 10200776728) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 6567707497755597504520) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 7674611236765148987428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552453) (lf 9371846792941266337816) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 138552290541646) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 1044923083876270092) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 1062952877964492848) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 1080977167783411740) (lf 103915460059301) (lf 103915460059301)) (node (lf 7584096337) (lf 9371954912317672259668) (lf 7584096337) (lf 7584096337)) (node (lf 1144045712696983758) (lf 882793497827508244) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617327796375) (lf 9298059819944828796958) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 14966669354) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 1062940782262845478) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 7600770210677578252312) (lf 1946378259) (lf 1946378259)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 6494001586253917896712) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 1098981674178215972) (lf 3252619) (lf 3252619))) (node (node (lf 1035920284480454790) (lf 756691601501437980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035209) (lf 139654889193596) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 7674611223571009454092) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 134152230699056) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001325703) (lf 100066497314844) (lf 92919001325703) (lf 92919001325703)) (node (lf 6936768500368374268044) (lf 1144050653250650140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 1004396184787566604) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 8707628896098669903892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 3691323417) (lf 9372062969021915398174) (lf 3691323417) (lf 3691323417)) (node (lf 1728667) (lf 129757338894444) (lf 1728667) (lf 1728667)) (node (lf 16712122612) (lf 1098975076840013872) (lf 16712122612) (lf 16712122612))) (node (node (lf 10551960982613777399822) (lf 6715389545532692463640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624206496) (lf 9150593961442522431532) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128485) (lf 900812289282998300) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315529797) (lf 9371900852629469298742) (lf 7315529797) (lf 7315529797)) (node (lf 16040960235) (lf 882808890453426188) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 1044942878306795588) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 15570796648) (lf 90117)) (node (lf 7046832169) (lf 1134999473395925020) (lf 7046832169) (lf 7046832169)) (node (lf 12249052440094292082700) (lf 9372062982216054931510) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943819) (lf 7674701295563557027852) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 109964249595932) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488437388) (lf 7379454321087469649950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726246480931749908) (lf 950373879980359692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074417) (lf 7231916391796985692180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 991297) (lf 105564391079976) (lf 991297) (lf 991297)) (node (lf 1810525) (lf 950373883738456132) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1062947379332612146) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 9371720692151699734552) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 720654015100207116) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 8707655929791062081578) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3457393) (lf 134154378182736) (lf 1597587)) (node (lf 1044928033423917192) (lf 16643981340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 8855446067257749012544) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 765699907113009166) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403045515) (lf 954870333990141982) (lf 10403045515) (lf 10403045515)) (node (lf 105564995944616) (lf 116558836432926) (lf 105564995944616) (lf 105564995944616)) (node (lf 974919) (lf 1062972117538930708) (lf 974919) (lf 974919)) (node (lf 16846348531) (lf 104463537258516) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080579607) (lf 1135023667417153620) (lf 2080579607) (lf 2080579607)) (node (lf 12819259563) (lf 8855301938875533361192) (lf 12819259563) (lf 12819259563)) (node (lf 778319) (lf 6493884492663606050824) (lf 778319) (lf 778319)) (node (lf 1711436585663037532) (lf 15839002732) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 123158188531870) (lf 9150404799263056248856) (lf 123158188531870) (lf 123158188531870)) (node (lf 6912860231) (lf 136352327729216) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 8707529812508821061644) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 129753781469226) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1135012667535654940) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 9371954905720602493000) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090831) (lf 8781587005880947834894) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 94567463469188) (lf 1116999921246863400) (lf 94567463469188) (lf 94567463469188)) (node (lf 958501) (lf 7822284265248361283614) (lf 958501) (lf 958501)) (node (lf 8120901717) (lf 1004417077119418404) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 855774099891798052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954929301) (lf 954846689523630104) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 105564659515436) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958095008) (lf 765699906710355976) (lf 123709958095008) (lf 123709958095008)) (node (lf 14093884496544365527102) (lf 846773497975144484) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026913085091496068) (lf 9298113859841822457880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877768) (lf 138552693194836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 6567779557548658819084) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375433) (lf 8560226095687728234544) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 1008913529116033048) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 1080980466318344220) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670280) (lf 9372081028500401651824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 10738630676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435940873) (lf 15033983072) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220161174) (lf 9298086841542593069086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608356753915930) (lf 1071972721602969648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 882798996190953514) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 9297870665461944008728) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 7600959372857044434988) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 127554355527716) (lf 3326217) (lf 3326217))) (node (node (lf 2751782949) (lf 900806791724777500) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249731208) (lf 9150449851752004452406) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835670185) (lf 846773496364531724) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424597) (lf 8707908135768241799218) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 114361960628286) (lf 1138821)) (node (lf 92919941079177) (lf 927836086473162780) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 123158389325852) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477613) (lf 9371702681051725103134) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 1099000914021089292) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 9002803822876323872788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362412057) (lf 131952670539816) (lf 4362412057) (lf 4362412057)) (node (lf 6510321693) (lf 14966980688) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 134153036365940) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 113259898847256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5704851525) (lf 113261912113206) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 846754804666581004) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 8707664936990316838954) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 134155988795496) (lf 2483101701)) (node (lf 1342130966025822242) (lf 900819985864507420) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092566125297806) (lf 9298239982621621616704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 1071944681774759950) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 1134996726899245086) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 138549069316126) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728711) (lf 122607358967856) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 8781695095570539806740) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1117024662070427760) (lf 10671562903) (lf 10671562903)) (node (lf 855787295240175770) (lf 7822320299542938452008) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827023) (lf 8707493781512778776584) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 846768000416923684) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 123158724870216) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 747685508469276684) (lf 16577781927) (lf 16577781927)) (node (lf 3326257) (lf 8560090987698906873904) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1008916274136809500) (lf 59926672416805) (lf 59926672416805)) (node (lf 663625) (lf 8855446074954330406990) (lf 663625) (lf 663625)) (node (lf 140203773485263) (lf 130851414065166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955787) (lf 1080971124496269356) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228309043) (lf 9298023791147809767454) (lf 4228309043) (lf 4228309043)) (node (lf 6510288921) (lf 14966620196) (lf 6510288921) (lf 6510288921)) (node (lf 1117027414004498644) (lf 1062939682751217700) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 720660063086346376) (lf 1143997876691763224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1432179870104207390) (lf 123156845821996) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647)) (node (lf 140204310388927) (lf 96768029491236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10847144904496058220550) (lf 9298167903037351002136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 9002749775282748817420) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 8707908134668730171440) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677795335) (lf 1144021517937393688) (lf 1677795335) (lf 1677795335)) (node (lf 103915728511117) (lf 1080987063388209180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 1004399483054063624) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 846766899831537684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219405) (lf 16913031292) (lf 5436219405) (lf 5436219405)) (node (lf 532535) (lf 9298113863140357341214) (lf 532535) (lf 532535)) (node (lf 2056413) (lf 950373882530496562) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 11409817642) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1279072873654468628) (lf 7084306412609045069848) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691421857) (lf 9371846803936382615596) (lf 106115691421857) (lf 106115691421857)) (node (lf 8929278100447367282850) (lf 882808890184990728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663433) (lf 1080950779503951900) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 8265042165009354391606) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 8707655913298387664908) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359063) (lf 8781713126461723738162) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 130855037943876) (lf 1138823)) (node (lf 128104447402121) (lf 1144008871808172060) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 8707908114877520871436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 878294296917508126) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 7600833264370896437278) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 1004392886386851854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8892402629997261095088) (lf 9002812830075578630164) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117108257235091) (lf 1144019869408149568) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819341483) (lf 7084369471799921393704) (lf 12819341483) (lf 12819341483)) (node (lf 1024093) (lf 15973736558) (lf 1024093) (lf 1024093)) (node (lf 2089211) (lf 1062957274937262148) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 136349643374616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377182341) (lf 136351656640566) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1062952877561839658) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 1135007169977434140) (lf 11611234443) (lf 11611234443)) (node (lf 5436465225) (lf 7822347338732888768584) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399366828) (lf 96766553096206) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020136461) (lf 11275624488) (lf 3020136461) (lf 3020136461)) (node (lf 1089971177395601554) (lf 7600878300367170224158) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 1728672) (lf 2023647) (lf 2023647)) (node (lf 8121131093) (lf 129752305074196) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 711652306021744664) (lf 12282159251) (lf 12282159251)) (node (lf 1126003272882405530) (lf 9298113868637915480104) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 12986944728738600517712) (lf 846754804398145544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 6494019616045590200356) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 7822320290746845429784) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 855771899526365196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 97868346441776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 107212584484888) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511147) (lf 1144024264971190300) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 8855446078252865290324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 792721505279934484) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113259295359110) (lf 12215148598) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841255) (lf 8265042151815214858270) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 14966636582) (lf 761931) (lf 761931)) (node (lf 8523817079) (lf 792724804620124198) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971199090824) (lf 6715326495137909162008) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691372703) (lf 139649520484396) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885)) (node (lf 1148553160883421374) (lf 97867541135396) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 127005875298439) (lf 9298275989428408090648) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 139654083887216) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 6494019602851450667020) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359055) (lf 9003074054247129382960) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899282953) (lf 107213926793244) (lf 4899282953) (lf 4899282953)) (node (lf 130304812884133) (lf 1135039055815114780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728707) (lf 14161084424) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 6494019607249497178132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1225023082331226124) (lf 900819991971561526) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362526761) (lf 9298239963929923944478) (lf 4362526761) (lf 4362526761)) (node (lf 1826971) (lf 14966734898) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 1044931881311469616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 9297915701458217795608) (lf 1302559) (lf 1302559)) (node (lf 106115624304816) (lf 8265096202707324796972) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 104462731952136) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 12617826342) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 11274616860) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315480645) (lf 9298086854736732602422) (lf 7315480645) (lf 7315480645)) (node (lf 7315742763) (lf 8707664920497642422284) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 134152364916786) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 127557308317776) (lf 1204363)) (node (lf 128104984289417) (lf 13825064988) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405666967751) (lf 8855392024062220468288) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 878307491057238046) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 9371720695450234617886) (lf 106114751766697) (lf 106114751766697)) (node (lf 729111) (lf 14966439950) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 1062952876085444628) (lf 1990771) (lf 1990771))) (node (node (lf 116558434312338) (lf 1144024269602144328) (lf 116558434312338) (lf 116558434312338)) (node (lf 12685041819) (lf 9297978760649094119464) (lf 12685041819) (lf 12685041819)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1062977066146562152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454617) (lf 7379517368183718068248) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 113262583201856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 6493920523659648335884) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 8707800044979138199594) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 954868679756480540) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9298113886230101524552) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 8781505941087655018510) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 94567463469188) (lf 900827139132686376) (lf 94567463469188) (lf 94567463469188)) (node (lf 3422855189) (lf 9297978755151535980574) (lf 3422855189) (lf 3422855189)) (node (lf 2023575) (lf 1004399484933111844) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 765702107344224292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6715326495144419672198) (lf 819738698689249304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091053) (lf 9371954888128416448552) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 846758102933078024) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139544861982818492) (lf 8707628904894762926116) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125905692598437) (lf 9150512885654113337368) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 139651802185806) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 1062937482385784844) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 1098981674983522352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 878301993096364056) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 1117005965339246620) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 9298240000213807661152) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 1044923084413141012) (lf 1974385) (lf 1974385))) (node (node (lf 1006739465) (lf 13423370312) (lf 1006739465) (lf 1006739465)) (node (lf 135801968418983) (lf 9371846796239801221150) (lf 135801968418983) (lf 135801968418983)) (node (lf 679963) (lf 1004400585250062384) (lf 679963) (lf 679963)) (node (lf 17114800375) (lf 1098969579281874982) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946378251) (lf 7822131139562495524888) (lf 1946378251) (lf 1946378251)) (node (lf 17114325175) (lf 8855256905078282829868) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 12617809956) (lf 3326211) (lf 3326211))) (node (node (lf 8486322021408760414342) (lf 774706000279355420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 7379562420672666271798) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474212521) (lf 8707628891700623392780) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490127) (lf 12617924658) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187370119) (lf 107214597963804) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 1144052852273938460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135043605) (lf 950356287794053132) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 9002776801278559600660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 8120623145) (lf 9372080983420424912926) (lf 8120623145) (lf 8120623145)) (node (lf 2056395) (lf 1540179) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 11812470832) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777367054) (lf 7822194189957278826520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115489988768) (lf 9371954890327439704108) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 129753513033766) (lf 3473693) (lf 3473693))) (node (node (lf 2751766537) (lf 954855485616750620) (lf 2751766537) (lf 2751766537)) (node (lf 5436383245) (lf 9150593966940080570422) (lf 5436383245) (lf 5436383245)) (node (lf 16846266603) (lf 936852085981970444) (lf 16846266603) (lf 16846266603)) (node (lf 3440993) (lf 13154877508) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 15839232108) (lf 90119)) (node (lf 57727649128457) (lf 1144006672784883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688330010636) (lf 9372080996614564446262) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16040943787) (lf 104463000387596) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261243017) (lf 113260637044764) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 7822176178857304195102) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 1062965519932293132) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 8560081965106489327636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 1144014371850010678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 335897) (lf 113260972589096) (lf 335897) (lf 335897)) (node (lf 6510321749) (lf 1062965523690389572) (lf 6510321749) (lf 6510321749)) (node (lf 8523833459) (lf 1098976176351641650) (lf 8523833459) (lf 8523833459))) (node (node (lf 105014166282391) (lf 100065759117336) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 9002803834970951778346) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8781713156148537688168) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 16912449564) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532684431) (lf 9150593972437638709312) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 792721504877281294) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476787339) (lf 1008895937332641822) (lf 11476787339) (lf 11476787339)) (node (lf 131953275011240) (lf 123155906297886) (lf 131953275011240) (lf 131953275011240)) (node (lf 581655) (lf 14161182740) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 1080987068958376032) (lf 3691192343) (lf 3691192343)) (node (lf 12819259547) (lf 9150449844055423057960) (lf 12819259547) (lf 12819259547)) (node (lf 1040479) (lf 846753704886501384) (lf 1040479) (lf 1040479)) (node (lf 139105067245805) (lf 15973220462) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123158188531864) (lf 9297978751853001097240) (lf 123158188531864) (lf 123158188531864)) (node (lf 13893181639) (lf 138551351017536) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 9002677717688710758412) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 130853293113386) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 1144019866924613660) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 9150666034429723279432) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 114358739402766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11543879812) (lf 1144021519011135528) (lf 11543879812) (lf 11543879812)) (node (lf 958485) (lf 8265006123018195828766) (lf 958485) (lf 958485)) (node (lf 5973385241) (lf 1044957720103157796) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 882795697656070180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84122774184073) (lf 1080947480969052184) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 109962706092076) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 792721504474628104) (lf 123709957996704) (lf 123709957996704)) (node (lf 14093884494345342271550) (lf 8560081973902582349860) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1026915284114751620) (lf 9371900836136794882072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 139652204838996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 846766899294666764) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408201) (lf 8707800048277673082928) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13356032135) (lf 1080971123154092056) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 1117009263874179100) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751240) (lf 9372081032898448162936) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856913457) (lf 6272631656766815633428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219407) (lf 16107724912) (lf 5436219407) (lf 5436219407)) (node (lf 1107986125593821334) (lf 8265096195010743402526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 1071979318672736304) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1044928582776586282) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 9371657641756916432920) (lf 1269899) (lf 1269899)) (node (lf 4362592305) (lf 8265042159511796252716) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 8707655911099364409352) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 9003074047650059616292) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 927828389891653660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 7010555458514021908492) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473749) (lf 8781695112063214223410) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 114362363281476) (lf 1204357)) (node (lf 128104447402149) (lf 1008900880973791260) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 9150485886046581620800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194667) (lf 8707800028486463782924) (lf 7584194667) (lf 7584194667))) (node (node (lf 7379454317793297612932) (lf 131954482479132) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446957) (lf 94568603549726) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364932) (lf 14161117196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 96766955749396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 1008913531800387648) (lf 5704458261) (lf 5704458261)) (node (lf 8120705049) (lf 136350717116456) (lf 8120705049) (lf 8120705049)) (node (lf 761941) (lf 15571083368) (lf 761941) (lf 761941)) (node (lf 2072827) (lf 1540256) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7674485122781442850828) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 9002812842170206535722) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 130857722298476) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 927841584031383580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125265038) (lf 9298276011418640646208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 10738581518) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7453250302387237781643) (lf 1134993975838007326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 2023635) (lf 122607493185586) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 127553281785876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893319) (lf 1135039060579942512) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065187498) (lf 7822347321140702724136) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 76974940848136) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 8560036937906308562980) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 131954818023496) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 765699906978791436) (lf 15503777959) (lf 15503777959)) (node (lf 3211583) (lf 8707664940288851722288) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 1080973869248479260) (lf 59926672416781) (lf 59926672416781)) (node (lf 7584096337) (lf 9372026966613175435342) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 738678309751390228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124955783) (lf 1135014320024813612) (lf 113810124955783) (lf 113810124955783)) (node (lf 3691405351) (lf 9371810767442782191646) (lf 3691405351) (lf 3691405351)) (node (lf 8120901705) (lf 1004399485067329574) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980628) (lf 1098968479770247204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87971199107220) (lf 6198817661073102192664) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953575607) (lf 131952938975276) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 10738532360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443678942) (lf 7674647265562168016932) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88859811120682653817520134) (lf 9371954879332323426328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 139653010145376) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 8781695110963702595632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1677795333) (lf 89620801110044) (lf 1677795333) (lf 1677795333)) (node (lf 130304812916909) (lf 1117015860944044060) (lf 130304812916909) (lf 130304812916909)) (node (lf 131956429430984) (lf 116011094310920) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 7674584206371291693076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219401) (lf 17047249022) (lf 5436219401) (lf 5436219401)) (node (lf 450601) (lf 9371900839435329765406) (lf 450601) (lf 450601)) (node (lf 1810587) (lf 1062965522482430002) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 801737501433020464) (lf 2039929) (lf 2039929))) (node (node (lf 1279072873654468620) (lf 7822176175558769311768) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691323553) (lf 8265069181109560524844) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 936852085713534984) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8560081975002093977638) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128487) (lf 1116979577059786780) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 9298059833138968330294) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 9002803818478277361676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 9003074055346641010738) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 134153572876356) (lf 1204359)) (node (lf 97318121808009) (lf 12214255644) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644899552838074382) (lf 8855365002464456196160) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 127552744914956) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 8855211861385427648542) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 1044957718626762766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 97866467393556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819341467) (lf 7379517376979811090472) (lf 12819341467) (lf 12819341467)) (node (lf 761885) (lf 16375513171) (lf 761885) (lf 761885)) (node (lf 2056435) (lf 13154648132) (lf 2056435) (lf 2056435))) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276696404162) (lf 138550679928886) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 720657313635139596) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1098981674580869162) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1144014369366392860) (lf 15772000427) (lf 15772000427)) (node (lf 6510223439) (lf 8265069196502723313736) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 882808890587643918) (lf 1957999) (lf 1957999))) (node (node (lf 237581) (lf 13087604776) (lf 237581) (lf 237581)) (node (lf 417829) (lf 7822239229252087496734) (lf 417829) (lf 417829)) (node (lf 1826967) (lf 1826976) (lf 1826967) (lf 1826967)) (node (lf 8389566549) (lf 130851816718356) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 756688302966538264) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372394033306) (lf 9371900844932887904296) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 6567806592340562624548) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3020234789) (lf 8265042148516679974936) (lf 3020234789) (lf 3020234789)) (node (lf 57729259987013) (lf 123159127523406) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 882793497290637324) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 882808892869345328) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 734173610880778264) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 954876376337989660) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 9150593983432754987092) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374734) (lf 801728704534691860) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113260302033034) (lf 13087719478) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642841239) (lf 8855337962174994251806) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 122608164356138) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 801732003874881574) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 7084261376612771282968) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 7379517379178834346028) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 8707601867903835865096) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 1044938478649671716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819747502366670982) (lf 9372062965723380514840) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 138555109113976) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 6567806579146423091212) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408207) (lf 129754184122416) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40134926082057) (lf 1335324) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1144046255204073500) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 122606285062156) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 6567806583544469602324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023082331226120) (lf 900827140072210486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362526745) (lf 9372026940224896368670) (lf 4362526745) (lf 4362526745)) (node (lf 1728715) (lf 127557510332520) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 1062946279820984368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960965571011592206) (lf 9371702677753190219800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304800) (lf 8855392013067104190508) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 7674728314962298044424) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389))) (node (node (lf 3288670245) (lf 819747494782369820) (lf 3288670245) (lf 3288670245)) (node (lf 5033730061) (lf 9371873831031705026614) (lf 5033730061) (lf 5033730061)) (node (lf 7449960491) (lf 9002812825677532119052) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 12752224318) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 8781713142954398154832) (lf 1335435)) (node (lf 792726454291169416) (lf 14227767324) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912858267791) (lf 9150539929242110165056) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 134149814779916) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403029131) (lf 900809546275553310) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 100066161770526) (lf 132503030833321) (lf 132503030833321)) (node (lf 680007) (lf 116009215361044) (lf 680007) (lf 680007)) (node (lf 16577896691) (lf 1071960075340202004) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 1008922877850550356) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845873331) (lf 9371765736944066543656) (lf 16845873331) (lf 16845873331)) (node (lf 16980353237) (lf 720652915320127496) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756268) (lf 1071984265401319528) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105563922088088) (lf 7822239225953552613400) (lf 105563922088088) (lf 105563922088088)) (node (lf 1026937276495052932) (lf 116561118134336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 6567707499954620760076) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 114360618450986) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1008911876090232860) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 9371900862525073948744) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573222) (lf 7674728318260832927758) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9463480452) (lf 954870334661230632) (lf 9463480452) (lf 9463480452)) (node (lf 7852154917) (lf 9371765731446508404766) (lf 7852154917) (lf 7852154917)) (node (lf 1108007568218308758) (lf 116011094540324) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 139104933028069) (lf 792723705108496420) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 864774695634042904) (lf 1253401) (lf 1253401)) (node (lf 139101174472877) (lf 9298239969427482083368) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890896033) (lf 9002677715489687502856) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089087) (lf 9002776810074652622884) (lf 2089087) (lf 2089087))) (node (node (lf 774711505958748292) (lf 9371873814539030609944) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 10738565132) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 12617908272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 1135020364117164060) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 9372026976508780085344) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 1062937482922655764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288457229) (lf 13826023502) (lf 3288457229) (lf 3288457229)) (node (lf 135802505322663) (lf 8265069173412979130398) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 116011094638640) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 11141382182) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 8264852997332330070040) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 9150404810258172526636) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 104464611000356) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 10603446300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 7600923349557583544374) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803273) (lf 9002776796880513089548) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539279) (lf 8560172053591711318066) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110512261111943) (lf 105564055535644) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707655931444491223180) (lf 92369580261406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632900) (lf 116011094343692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 93468420816916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 1080971125167358006) (lf 10134659219) (lf 10134659219)) (node (lf 8120623129) (lf 94569274638376) (lf 8120623129) (lf 8120623129)) (node (lf 1663131) (lf 1728700) (lf 1663131) (lf 1663131)) (node (lf 16712122600) (lf 103366039699506) (lf 16712122600) (lf 16712122600))) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 129751499767816) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 1008898681950502940) (lf 7046766629) (lf 7046766629)) (node (lf 7315529741) (lf 9298167919530025418806) (lf 7315529741) (lf 7315529741)) (node (lf 15906726091) (lf 1062952875548573708) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 1044949475376562256) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 15973449838) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 11543085084) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285802479628) (lf 7600959383852160712768) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15772246187) (lf 7674728317161321299980) (lf 15772246187) (lf 15772246187))) (node (node (lf 756688309476966532) (lf 116559171977244) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 1062972117002059788) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 8707655917696434176020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 116559507521576) (lf 991273) (lf 991273)) (node (lf 794717) (lf 14161576004) (lf 794717) (lf 794717)) (node (lf 17114833147) (lf 11946688562) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282383) (lf 105563317338136) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6272532573176966791180) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 96768432144426) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3506545) (lf 129757942218856) (lf 1089541)) (node (lf 1044931881915941000) (lf 17046683676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125297862) (lf 9298167925027583557696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 103364831592462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 1080971123556745246) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685164) (lf 131951999451166) (lf 131954281685164) (lf 131954281685164)) (node (lf 974871) (lf 14966489108) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 1135030264486920288) (lf 3691241495) (lf 3691241495)) (node (lf 12819194011) (lf 9298023796645367906344) (lf 12819194011) (lf 12819194011)) (node (lf 778271) (lf 7231754255613330292744) (lf 778271) (lf 778271)) (node (lf 139105067245757) (lf 16375873652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 303139) (lf 9371765728147973521432) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 134151828045866) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 927851479636181020) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 9372026963314640552008) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058063) (lf 127552879132686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 878301994438541356) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8855301933377975222302) (lf 7852040213) (lf 7852040213)) (node (lf 6510288969) (lf 1062972118612672548) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 936838893184614436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520954929289) (lf 1116976278524887064) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 113261241024556) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 103364831543304) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 8707655926492527198244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10846928731713944436742) (lf 8855446045267516456984) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614661) (lf 131956428636256) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 7674584201973245181964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424585) (lf 8781587024572645507120) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 1116999920173121560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1135023662652096540) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773448) (lf 1004380791356112904) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288440841) (lf 16644595832) (lf 3288440841) (lf 3288440841)) (node (lf 1107989974220062870) (lf 8855392005370522796062) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 14161412144) (lf 1810643) (lf 1810643)) (node (lf 17114783927) (lf 1062942981286101034) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279038238836817932) (lf 92369177608216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 8855337969871575646252) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 96766150443016) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 129753378816036) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 954849988058529820) (lf 57727112241189) (lf 57727112241189)) (node (lf 647243) (lf 9371810780636921724982) (lf 647243) (lf 647243)) (node (lf 9150666052579048063144) (lf 7231916387398939181068) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490133) (lf 9003056040948131495986) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 127556503011396) (lf 1335429)) (node (lf 97318121824393) (lf 1080958476085461020) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 9298059838636526469184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194661) (lf 8781587004781436207116) (lf 7584194661) (lf 7584194661))) (node (node (lf 900812294652502150) (lf 138551552344092) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703085) (lf 6715389548831227346974) (lf 7583703085) (lf 7583703085)) (node (lf 990909030104334484) (lf 14966423564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587536) (lf 7674647256766074994708) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704491029) (lf 1080971125838446656) (lf 5704491029) (lf 5704491029)) (node (lf 8120508441) (lf 138549740404776) (lf 8120508441) (lf 8120508441)) (node (lf 8389369941) (lf 15839518828) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 12751994942) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104910) (lf 123155503644696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 123157516910646) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8707502790911056789516) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 97867943788586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 134156257230956) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 1008906378532012060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 9372062987713613070400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399415980) (lf 846773496498749454) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7084369466302363254814) (lf 16308953267) (lf 16308953267)) (node (lf 1728663) (lf 116012436684880) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 8781713109969049321492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 1144046259834699888) (lf 12282175639) (lf 12282175639)) (node (lf 1126004373065187482) (lf 9371873823335123632168) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826975) (lf 720654014831771656) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 9002758795676143108132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368227) (lf 9150449835259330035736) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 138551887888456) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 792721504743063564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8781451916583824146480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1117002666804314140) (lf 59926403915789) (lf 59926403915789)) (node (lf 794705) (lf 9298276019115222040654) (lf 794705) (lf 794705)) (node (lf 9372026984762366017742) (lf 747685509006147604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86871016292486) (lf 1144008874291871788) (lf 86871016292486) (lf 86871016292486)) (node (lf 4228309031) (lf 7600959365160463040542) (lf 4228309031) (lf 4228309031)) (node (lf 5973286937) (lf 116011094556710) (lf 5973286937) (lf 5973286937)) (node (lf 1135043461982748884) (lf 11007164452) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 84122707067016) (lf 6346391613663047041048) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 136350985551916) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 1148555360443547838) (lf 8707664933691781955620) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100616656707719) (lf 9298239960631389061144) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 136355548954736) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 846767998806310924) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 127555160834096) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2751668233) (lf 107212987154460) (lf 2751668233) (lf 2751668233)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 122608164077576) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 9002749779680795328532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225005487863463944) (lf 864791194952532022) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 450585) (lf 9371954882630858309662) (lf 450585) (lf 450585)) (node (lf 1827019) (lf 1062972119552196658) (lf 1827019) (lf 1827019)) (node (lf 8121147497) (lf 855780696961564720) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164980977407000588) (lf 8264898033328603856920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557105825) (lf 9150512896649229615148) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726437) (lf 1044938476770623496) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 96768163708966) (lf 3178773) (lf 3178773))) (node (node (lf 2751782921) (lf 1134993975837704220) (lf 2751782921) (lf 2751782921)) (node (lf 15772246155) (lf 9371846809433940754486) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 96766418878476) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473751) (lf 129754318340146) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 8707908152260916215888) (lf 1335431)) (node (lf 128104984289445) (lf 12885426204) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967755) (lf 9150512907644345892928) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389500973) (lf 9003074034455920082956) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 878296495940796446) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 9150359766565317345310) (lf 7583834161) (lf 7583834161)) (node (lf 729159) (lf 1071972719321268238) (lf 729159) (lf 729159)) (node (lf 1085498367650955440) (lf 882808890990297108) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83572884127876) (lf 1008916280780783688) (lf 83572884127876) (lf 83572884127876)) (node (lf 16845889725) (lf 7822239234749645635624) (lf 16845889725) (lf 16845889725)) (node (lf 8389369885) (lf 16376291444) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1062963872007028816) (lf 2056427) (lf 2056427))) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 954873085387358340) (lf 139650191573046) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 6051198665889813790732) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 12617859114) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 900825483422728220) (lf 15771984011) (lf 15771984011)) (node (lf 7583965263) (lf 8855365006862502707272) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 936852086116188174) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 368653) (lf 819747502097350696) (lf 368653) (lf 368653)) (node (lf 417813) (lf 8264961087021922041886) (lf 417813) (lf 417813)) (node (lf 2023623) (lf 1004393987374891044) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 774702701744455704) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 9150593959243499175976) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 720657313366704136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548160517701820) (lf 846770199440212004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274378863047984037892) (lf 9298059816646293913624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 136353267253326) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 936836692819181580) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 936852088397889584) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 878294296514854936) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 1008919572671741980) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965257) (lf 9298167936022699835476) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788341966) (lf 103364831641620) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113260302033030) (lf 12886237248) (lf 113260302033030) (lf 113260302033030)) (node (lf 135802505322675) (lf 9150485867354883948574) (lf 135802505322675) (lf 135802505322675)) (node (lf 761883) (lf 1062972119015325738) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 1044926383753330726) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080612379) (lf 7379409281792660979736) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117023) (lf 7600878308063751618604) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1062952877159186468) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981128999074) (lf 9372080980121890029592) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595131529) (lf 139654620758136) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 846770197829599244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440975) (lf 130853695766576) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869319544422404) (lf 1597468) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 1135043453861691420) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728659) (lf 1004392886252634124) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 846770198366470164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1225023082331209736) (lf 954870335600754742) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8120705079) (lf 9298275992726942973982) (lf 8120705079) (lf 8120705079)) (node (lf 2056403) (lf 127558315638888) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 1071953479075741744) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777399830) (lf 94568200896536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 8855446056262632734764) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 114360350015526) (lf 3391773) (lf 3391773))) (node (node (lf 26940786647049) (lf 864783491727163420) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315480589) (lf 8265096208204882935862) (lf 7315480589) (lf 7315480589)) (node (lf 7181262891) (lf 97865930522636) (lf 7181262891) (lf 7181262891)) (node (lf 3375457) (lf 936856487249707076) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 129756331606096) (lf 1597579)) (node (lf 1044931881915957412) (lf 15033171996) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131405666967695) (lf 9298113881832055013440) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 738678309348737038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 900827138461597726) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 974931) (lf 122606285127700) (lf 974931) (lf 974931)) (node (lf 16846332147) (lf 1098981673104474132) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558434312324) (lf 1080980466318344227) (lf 116558434312324) (lf 116558434312324)) (node (lf 12684976283) (lf 7379562412976084877352) (lf 12684976283) (lf 12684976283)) (node (lf 138553499295956) (lf 6051162634893771505672) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436586065756252) (lf 15570567272) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 123156108132504) (lf 8264961083723387158552) (lf 123156108132504) (lf 123156108132504)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 846758103201513484) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 127554758180906) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1080969471201902620) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 8855446071655795523656) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 107761669537806) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 94567463469188) (lf 1008913530189774888) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852154901) (lf 7379562407478526738462) (lf 7852154901) (lf 7852154901)) (node (lf 6510288981) (lf 122608164306980) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 801730904363253796) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677893641) (lf 900803493189877784) (lf 1677893641) (lf 1677893641)) (node (lf 138551351550124) (lf 9298275998224501112872) (lf 138551351550124) (lf 138551351550124)) (node (lf 123709958095056) (lf 81372987424776) (lf 123709958095056) (lf 123709958095056)) (node (lf 14093884496544902529118) (lf 93469494558756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026915284316102818) (lf 8265096191712208519192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485877828) (lf 131955623329876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 6272631652368769122316) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 7674701315354766327856) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059277) (lf 1144027563506122780) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353743) (lf 9372081019704308629600) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 1071944682177413140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435940877) (lf 14228414548) (lf 5435940877) (lf 5435940877)) (node (lf 855784546461073558) (lf 8855364983772758523934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 614427) (lf 122608164405296) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 792727003643379754) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579275) (lf 8855148807692109463576) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 9297978762848117375020) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 846773496096096264) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8707800041680603316260) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 819741997224149020) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 7822284278442500816950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803241) (lf 93467883945996) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375445) (lf 8560226096787239862322) (lf 3375445) (lf 3375445)))) (node (node (node (lf 92919001325701) (lf 107215269134364) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488486540) (lf 6715371534432717832222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762089264516544363790356) (lf 122608164110348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 6567833605142233874452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 1116992774085738550) (lf 10403094675) (lf 10403094675)) (node (lf 532521) (lf 9150359772062875484200) (lf 532521) (lf 532521)) (node (lf 2056347) (lf 1540191) (lf 2056347) (lf 2056347)) (node (lf 16712106216) (lf 855781796473192498) (lf 16712106216) (lf 16712106216))) (node (node (lf 88521357615247) (lf 9150359763266782461976) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 9298239971626505338924) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 130851011411976) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 6567833617236861780010) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 1080956277062172700) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315431437) (lf 9371954895824997842998) (lf 7315431437) (lf 7315431437)) (node (lf 15906726059) (lf 1098981672567603212) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 1071971073140834384) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p38533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c40181770f171eec3c551bb9e160b0c76051b989fe1cd28dbc7fb0ee720bc3b951b58c2240ba8d9c6dd0db215aa82fd05f22ed46c63868734a35f1ec43db884510021e043ff817709ae14da89ad1351085462e8c58780a35b1c44387856aa35700f408b801b0185461e23a870f0d511e263c4918706cd46a6296871306ba1d528d3c4710921469628485210f621fdc41a83670a7219b439051a38afe18aa8d0c4710919467e40087fe8ee305ac3bb87708123055c091912d02ed023e04780090121467628d8734a28b174c8a250e98b3a15fc874519b8182466605a8e00a32f126c29b51958b621bf28c7c6db0a5a1adc35e8707231d464e085914b88de452a8c8c6fd0b021b328c7c74d231b1904322856aa2a714948a9518b908a1fda8a9c5370fee21143c0884322a520de2928836a2ab145c8aa51738a5245ca8c4c8010efa05aa8c3c8010f6d45ee282917aa30b177437e51838fee46064228842a2ff036c0b4517d8a4a1b5c1a28740a2f704348ae5179821e457a8bbc5250dae0d243a0517586b204dc8265155868e45528b1d1630ef945ce28c8542a2e30d1c29388378a1244c48ad8837093220e43fc8536a2df1b5c1a2915aa2db14a489b516b874a0f8283ad0750e3d45a641c8836a2cf20ec3f18480a2cb1f9c8b1c801107e1c7a8b0c0b50c2236ea3f0c3c50fc21f1641c87c48fc720bc3f1515f8a22457623784bf09024204823515b8a4a1c0c898874122b320dc41c8846a2af1f8441c8770a2ab14943819131106e20e43c1884722a705dc2538740a2a31c4c36d914f8a5a0d443a7514d8fc220e43c1514b89021f8c417877902d545262ce874ca28f1c7c29b9075a0ea20da8a2c6db0a5a171c2b587110c821d328a1c12f0299450623886c10c0215aa89fc4e10e3d44f635b86bd0ad544ee4008788a27341dc0b5477790721dda89bc51b0a8544d642287b0a26704bc37382e2a2631c0c38f512f82ae4144896c16b22571e044228774a25304ac826512787de1402319c5290c6506de01981b6a24b027c85851238b5a16ac25e51218c0a194288fc713223b1b9c3a7511b807a030a88cc09f0175445e2c6848b0d9d44562bf85e6a1fb0b3c2cc90fca1cb168c87251138e56161c31851118b521942062c5870e690306060800b018942de2d48605216e0772887c4bb029d44362c686c6a21717d411651098b46084486c5107819e017425e51058b3a1942116c0990459440e28c8490a2031b7c87fc5e30df543f60d381e3039143ee0528238a1f31e743c647f58012033a3dfc7f50f7d43de3ca878ca1eb1cac19f50f3820200f408b50f18b3e15aa30cc65d0c3143be1bf847b071920663c78819053118662f88618a1db16042f450eb808a122c08e50e98cf617a2842c045210920a63d2866b053120464148810a1cf05940b18024a1cb017c0ee50e38f421d6485747578eae001a870c189019d437e2ca86650b7940de86886308e7706b481b47338e6613ac39d439d87060e7286ec0650979205e30c82991032205a86dc1ad007e09c40de50d980be076240cc8330f4d1d763ae88188f2b20c43ca4799835a011c2c881c28eb31d643cc480b8a9a1d7440550d7870a018421285a7076143562f9822aa1a718a4868c5fb0bfa1402867c299219b1e5441887a4a19715ac01281d30ad6009437490c982720b9a863c3af004943160d6858f0d42071400682b2a1871a8436350c18f2e1e7e419879ea17308240d690bf0382153c2a890b8a17f002400581d90ab208e285ec5ff047142ee1c180470b220e623cec8310f3942e60ec90b7802608e285ac1ad008e16440e0479190521e42404c75910121532859c0a52163181411c46338a321502317c62f0aa218ca857c1ab009e072a856c765215721143c050a98b06179206bc5890e61035606a801301ad429e35086caa14b112c2288439186d1f263e483bb20292bfe0268597039516de57f85b716d1428e112821d0b0a1792850c5e5042e15fc140509f815614026c0c6a10b021b123e4c6f11b0117be41287c88bdb17bc2a785eca13b0a5c4c8509b8a52426623884bca12f07b40f08d52a12b14a42a150698a5641a2849c09f04aa02ea848c3c90979423e3028652a11b1d2c32a508b8666422638b87150ad5057e82d819302be0092843c3a707520772842c383091616341ce46018c061804280508387d61404300842ea1031fe42e2c8390fc1170e2e285470b8541fe288847f20fb05a483dc7e3105e1de283cc50b02d214d483bc77720eb20e43fc507387ce100a838c3ed085d1f6e29684bd0e9214023afc75f0fb541be0cd89e0a0db14a422d906709d214fa835c359171d128625384a10e8141a61d2842ca0cf0e94294845b085141963898750a0c71c3439c46579ab207c46b146558cae156432a50618e82417e3c4880110990cb6303850086570cb427f832aa0bb16542fa863ea0b704c40ae8192a0b3192c06950578b02179282ac29708a2414e05a80f2a0a3149c0ab9048a09f187c313856aa09b05840c6504b896e02141ef50498686410a823c521097e141429b5045a08a0c041778be2a08b26bc17589a2a087049c0bb50418a0e113c201503f8a421164265853aa07b1484299c44f099614ca81dc09d0142140281cc5650aa240de02181c4a06b04041595033834e06da818c03d0179) (ReplayFast.packedGroup 6 0x1e06290878082bf14bc0af506f88de41fa57fc52120f12116282915c9073145c8e548338a56420a143c287241120c629091c0836f15f40db482f8a2e44c2416c52123ad18662b78618845b06a41164825836242da40ec1eb212d206e0f98afe902b06ac86a4807836242fa400c19720dd05e62938178838f06a40e3453b8a4214ea0e5c1a9039507260d481c8845306ac114422f835608ba115c1ab045508c60d58230871b0dfc1c6440f8a46103a240c46f090111f6237847c890711bc24145398a4214e23a0c5250e8105f6293817c82eb149c0ba417b8a4e05ea3a1c5250e851cfe292873e8e8f14943a344158a461052209c52308251036291840c8823148c208476b90021daa3bec8010ef91fbe41987ee8f7b20cc3de478f90661e3a3e7c8250f9d1da641287688eb720bc3ad4805905e20b23f6c8390fd91f3641c87cc89c7211427147af8f5e20723f9c7af10291f063d787c08a9b20c42a6475790621d5a3f8c83110351536402854c8fdf201c2a644e38fe2138a3f6c7f309c512a63f784a88eb71fb425440078eb6001a945c597039b06a40e65289824e05de2938176a50f132c29ac5210a694a16095818c8e8b14943a250498a4e41228a4c52d229144a62979128a26f14b489b50e5835e4392885c1ab221543ee0d890faa1b306bc86c512583624492853c58f214d421e0d79086a50716a484750658a5a4192838c52b20e107160d681c4838706b40e1439587060e521cdc38307351aa623a86a8820b11dc08241bf835a06fa0e0c1ad038106f60d681bc83b706bc0ed41dd835e07722a0c5290a8114fe294853e83b306bc0ec41d7835e075a0eac1af03a912562388494891f11c4247449388e2124a1f8c38707e10e5e1c1839687330e0c1cc44298a5610a22a2c5290a890ec61c283b0847306c411c442b8a5610aa213c52b084d10b6295842c885f14ac21747558a5a1d523a6c52d0e991d462968750856706cc1595035836640d2940c12f02a106462978190831714bc0c5418d8a5e06320c7c52f031d1d3e296874e8ea714b43a9520586b2481293fc707241949f61aa91f8a21306bc88450b984a242e282dc52f20b549ee01d8086a38b1be437f92110db247120c9c52f032549e61d384bca4ef113493ac611203d49ce0ba84df081d49c63088f22a4df177437b51498dca4522936c52b074a12f21e8c3d1097949ae1ac813705c5459e35a9166a4d314a42308544a4cf1b7c8ca52598d6a4962932c15720bd498e41f87d190021f428b3c46f0a2e459a930c7e7107d497e35586fe8f8b0e8483983c10f8a1f3292ec5850bd1496e097814ea2cf1c7c08791668a67148429951f589a2145c8fa52598a2e48ca826c12b209914de2908536a4af065c8ba52558a52065c894482b90561bca929c527024605da8e1c1ad238549463d88366a49f1c2c384856a8f8f20bc3e3522da45a1bfa3ddc621249d1dfe3dd877ea49f186c2b5524d8a36479a421c8450a4a210c3a0524b816a34b28a5c5110982452a8a9d1530936126483052498dbe1bf288ec52f06be44723e1c7d30f8511fe237847ea48f02d40b6448d816a113c708438f891a0e3c31645438a5206742a15245816a01cc07b524381922d1a920c7770f6548fe2fc91ea96cf02d407b45b98b6a16e45b352038a2a480a91ed1f316f548ee8f98b40a47314448a55237820e068c8a152358dfa168425e5233821e452a918c6db0df148be087816aa37b142c0ab8527237942c60d890b0892311c4248522d8cf61cca915c10702d5410e2938349208547ce29691f2a453081c6ab52278eee1d9a90ac51524291f9e40087e6a44b030405a8dee8edb1eec3b647d3908a1f4a911cb4305fe2bf2910c0350175487e28d921d8a52065c2a150bd836242f28c3c6db231e1bdc8c39144a437138426a816aa41711c4905521988de130c08786b30a22120290bc0b5087203ca411c8251045485605a8170a42712ec37c52118dba171c37b520f897a1bdc2ee83b0a41b14b436d874ea1671b9c85991a8a4171afc248520985262d3232bcf6d040e195a859c71306b605848599204a0c314948304771828214543b852078e06451a8fac46f021647d2902c52f026e05840c951478d62451a901c0b502d148060898024a3ff1aec2b551838a4214243819182a23f043c28886b322950b861a68529223d0b7e16f84bb05c147f63be8801107d47ee358871ea0c341840bb51f98dce477e29691dea3ef13ac276832ea3eb1abc24051758a5e45d28f9c35b223d47c620f80d4a26b44d41b351ef8da6456a8a3c521099214248a351ed88de0e2c23e47eb908a1fac25451eb8dc21b942b551e989c245da8f3c52908c214fa3dcc7bb0f71479642587d9904a1f628f1d04123c3137c0b651df8e0e1d3a8eec4b707bd476e05a8dbca0bf149c1a4905ea3b302d46dd51d78992142c29b51838e82460c29b50b3a1660cc2826c52f06ba41328eac4750a01474e2d185e8a3a340ec01251cf8dbe1be28e6c70322ed47162e991c50ad546c619c91b0a39704240b551c9894a05028e3c0710281471630d870b0e61470e2c281bea32f14bc8cb505f8e06417c82151c1898e115429a51bf896612ec8cbc34f2099124628e84908fff2114421917c8a67142c29947818f621edc42288010f021ffc8cb8176a20711c488151bd8a66)) (q (ReplayFast.packedGroup 6 0x2d5a5b4c123098a042c28d851116d62dbc5b4904380e24f2c8ab4b6f82ae14fc22d80b5258a2dba5b8c0c925852dae0918157098a042c28d85110a7e410c05a816920de0e2c3ba8b6b2156116c5b88174a08749fc9f983410d5605dc8a6848093034ff48218980a7fb06649fe9401a58e4b229ffc2fd16bd4b2617e8a8ea58f2d4494cc12302ae4b248fa929901b64b1a9fec19927fa4ffc5c18a9724ca2d729ffcb7326032a64821c65b26012dce262810b0a22055c09180b502d21dd43bc90ab0ee61f8c8218141090201bc03886ab16e54ff632d93fd26022e0a9fec65b22a22e1c980c62f26014fee01f80baa7f30d341b953f78afe1cca5b0c2ef16c14fce93f836b0dfe1ccc2bf87330e0e1b6c997874ca7cf2d0c9f393f3140d4fd62bf86fea7e70ce48cd53f18b620a1433c53efa2a22dea5bccb5905fa2de29f6c5950a994f9e5a4897712f6281c9f38b4aa7d7107c23553e98e06459a9f3cb510a661eb63fc85c526310d2e3d6834a96e72bf45b98b54a7cb042c2888157227344e429953e3a5fe104a9f0c4e90a7d48b6383918f0db649fc3a6836b24594f7e04f8238a7bb4bc43fb53db88621a629ecc6890dfd4f5e01d839ca7ab0e1c28053d385420dca9e8c07301e94f3e401876d01e94f362828534a317462c82353cb8d5646c29d8c7070db649fc3a6836b24621bf439b86bd0d6e16749d851918dce464491853c98b6219da9e3c59d23594f1625d8192a7871d3c3a992310dfa1c4438793c18b3a16042b553bfa35a1d329dec607015608e29ddc03f03894ee62a88238a76f17442ed856aa76b161c36553b38b0e4ec62fc856aa75f1c4c197533981924ce420853ad8bc61bf2999c0c901e12dc60648b70a51b03240ba4b7380d204fc999928c92f74eb44bd84cb16e54eb626284bf12f94eae3e08792a7531934325856aa74f469c8d08731022a4e962c48398a7470e2c087906ea743055c82153318c6e1c0c8c093310e86031c1a08190a73f055c0bb539d876212f29cdc38b20214e660878ea0a58b0324962539781924b3a9cac47d257a10229c9c50d20e64af423e50b7a16e101a9c8c7d110994e3e36486b5021e3a7a9c6c77521561f4c99fd33f02e94e2e90b8661080d4e262c09057270f156c36353858716382c9c1c58d07294e062f0846107c14dfe9b590770a6d4df68cf8536a6f71a7c3635379825a022a9bbc76d1081471628e86bf23894dd61d28426a6e7493c39853718ff24abe3bb9169255d4dbe26e8406a6db0b047ad5295900a1f1c94a531b8c224c6c200536b82ae05aa9b4d19f0a714d9e03c812d029d4d960208396a6c74d749b0c4bb02994d7e1d09290a6bb177c37e535b8a0a12fc223838b25754d662ef86fea57f4afc240535780be07729aac6db0df94d4e38393518db61d329a7c2af0d51381e05a8e06a69b12e40a7534b8dae4aca9a4c5d90ad54d1e2c8839ca68b12ec0a853438fb21ff29a0c12b02a14cfe252840ea67b10d4948533b88261044252933989be05d299bc3a508d14cd62d88678a6670e2423f5331a3021f4c38186370e7e128c209532f8bf218b2996c0b507161f12995c059043d4ca63bb8168a5ef02d497b532780d203ba992c38908054c8e2ce86528fc30e2c28687e108fd4c860208398a63f048c06481410ee6420a98ec4bb03194b4622e92d087870e8406483c32105455e8ab848087871f1c1e151c9821a455c98c43c5878a0f0c23d91c8a637137438d53198a1e043435a8480a62f074437485aea62b00ec0445313818e064a988c407261f1f3c3bd530d8bc617641cc530b80aa022297dc7030da64bea980c0c10c224c02984c35d26054c1e0449305802a045a981c7130e9d4c0605a8e18a5ff1f643c352fda5f20f7a97dc6370e7d4be625b86fca5ef14543bb87cd02d2137c20152f589ba1cfa979c4e10e810e46041839107b94bc6855918123d347a482152ef8ad64bb61f58643084d4bae3ec8410a5d342fc80652e78e061b4c39f52e58b8a11f2971c16103254b8601b8088a5bf006c08b52dd87120f6a96dc0a521614b663ad90838f0a1f5c841475f8ebe20fa965c349259645da96bc035017e004c04452d58da61d02969c60108460fc2968c3a508514b3e1d0840ea59b16f43f7880ea17f00ec1cb40c38136030a09cc139217d4b2e426913b02f54b1e96387dea593145c085907d23e94206840847ca58f42ac0ba52c582d24b0e8958174a58311fc95fc5c50ff214da95ec7cf0fc94aee23f85c50ff214d295cc75f104d4ade0988024a56b1b4c959c7030e814ac60b0818aa55f486c38f52ad8c2219d2946c5e3251a0f7a955c83b0e3d1b3e2c683988d931b3c2a986c8a5530f9c20752a789be103a952c53521021202951c13102094a862d481dca53f1c1c3a8529d8dce1d3a94dc58307314a66268810b23ea455e8ab8140a193073c8645295a52a1bca3b7c7570edd4a5e023859103894a5625183bea5271c1c3a6529187ce1032947c77710714a3625b86faa4e71bfc8d091a70bb248ce0228398a413160c1ca51d78dbe1bea8e5c3a507b54706355871aa35f00dc01d848ea32704e48aec05b0979450628c853ea1ab010c24950bf8266009285bc7d30f95428635c9140a12f42842f650838a4649ca1c7c471071d41fe28892328a4314848d740918a4e024283cc5112325) (q (ReplayFast.packedGroup 6 0x51de12082451e8151d600d811c9e6b3e2c7bf824b1e693d4681d942d01753a4e1788309130939a67498f51058a39a2749c2c305823a4aa39d4731b8608f46f05473848608fc7a054719baa3dfc1248f34a6af162c0df4b79807a04720b8c5a926ad059e0b384d702e1268e39e8b79134551be08b80250706123aa36c51d0c421b0c398546b882251a62698534a8cf1d443a986e523592a3e2f08a8ea8cb0334a31c0cb004951860608dbca8bf0104a2ec09b0179478e3fc87cd0eee142c8f1545b813e02f2a2cc46528af1a6420f8690a8ab010c023848ea8a715742b18652a8a3155c0078569022e1b1c8d3544f8aa2194aa26c1dd0dca16a43aa4b5b824e1b54264834916b64f769ee8536a897208c33a478586560cbc0b2823889b31e1c3ec87850a4e03241d0875b09b2103a994c783016a1454994544989ba10329c8c3e70c6e101c9c8873ea87b1464a1d86a1206a50f2a23c6a1288b161c36354438a3250e68d09439234d51068278736a87f05840cf543d8d8e1634247543ba34e46840809439808a045aa1bc4eb09da0cc29bdd24f26f550d689181dca86702d422580f0a863416ca18819302be13f41d68428a86312e409a8429285f0fb4012542d807a01042474b83807e2e0aa15c09b01a550a67e480e71c21453e389914ea84f16fca12c7f30f25508e2f08696a8430d3c0b0832e831f05840c7541f89720f7a8c5d18b251150762ba9033283743dc0e554198d663c9aa0bc5610d95057636b918282630574098818ca82b1ad442252bf8a0a4afa951c15d2545504e1a7818ea8230acc00d8238a81f107c234540d813e502e01a80bca8130f9c2085407821e398a8f0d1e1080d368605a838b1b4150163128736a23f130c88f54038a364ed2a00c16305654ed68ef87070dc21cd49da8736a7ff1a9c15952b7826a4ada9fec6b518014c7684a84ed09d60d5c98e83570e9d4fde0848e62895317bc25453f38216398a929c15724a54fbe3128732a7cf158431653e387e214020bed3e302f94e56286838b27294af61d092bca2cb459424053cb9bda090c7c253b9a0463f8415e8f60a763185c390532da65a4ee49d88f80a77308f41248dd6a763090c6f1532d9e864cb479b5373847a092c7c9536b848a3ee2996c23f1b89377611e82491bb94c7e07e813aa593010c963c58f0389268e36b89a2a57b01c498f529989aa14da1e6c3cd097948b62d0859f097926d625f84c5098226d28fac50d080e4af424051578b024fda837c1ab047a06da821d0091fb60af47ad4b838b1609d40e24b81871611fa5bfd26122612de636986d5134d2dce352903496e3002c11c4b69813208a25b0c26321792d7604f93b896b7135c26a906096b30a6c1414b57846a15aa54cc6b30d62270a549cd831a5e039c7124a8f874a11741f0498188b214e24bdc50b26d523460429280823f047c5a448cf811e34b244bd3d707b522563ce822e823f047c4bb47ad816a0e7e1c58e0a823f2d0c08f8199140e26043d6839f112a25ec8218309152d2256926851b098a0664288853f0862117c44a8a91152601c4996489596ae146c0cc889520de2d6a44ac51b033214fc44a8b6f0d56484437f92310ba61a1c46788d126e50e7e5a18511112e0e7c4bd8a8f15322a5c8fa87030d5e4592547c4c516f22d3c3578b5092f7131408591cf0dbe1aac8c286fd0b62177c57e8b6f152201bc22587e0873f1494262810b0a2211bc5ac897b0d5612043ef8b6f151e049436b82f922ae1fac57e806900e20e7c9c08a9096b32d645add2c9152d2d665b78b590d5e4ffa5acc15716ba417c5c1497b96e64ec45474897912e25ec5a791cf0d562dbc5b88a9a92f7225c9638b68912f50045a7915116c11eb60cc8a9516de1aac3d68b7f0a3646c23d6cb6f0d56055c94c8b7d239e48c45ad905f1701047e08f8976878b1b7c8c2411f8f5a25ec5038b43112e0f1419c834d27a60c1457e411b823e003408d4b5586724fe21e2c3c505de2d621e2cb43078a067c1778b5d061e2bf419c82a115ff0d3c1b9497f889e02d457f489793022d3244aca9b112a225c91647ad940e1eb44bf8b50930717741ed497f92f64fa21e2c10b0a22411c3fc87fb0b8a1f1c3b984810d561bfc2d885df0bba2bf417c8b5508aa01bc1e247ad940e2d0c3d6897d130645444bf923da08e2e1e3fc8b5f8b8a48623d6c97b16be1eb48f98b868f5b1eb491e4b5f940e25ec4c08b5f16854c062d181dc96f3055c83c4b5f96be2de43d693ff17052d7e98093ef0216144482387f90b8a120435587ad27622d7a3d6c7ad208d4ec617c935915f94c068a88b80a58b144482387f90eee4daa4c0c98116914b0e15786cca323002c044498196864f9c503898112ee066428d906f151945fe31b8e1aa0df4f2c5b7504396de146c9e54981930225da5b8c6e706aa1d3c387919093032d0c50393e703324c041848157098a26045b786ab239e49645c14b6f8246055c262810b0a22455c24087df0fd242ac3bf917f02e92dae10882a496d30b8454d4981930225dc0cc865b16d22d5c1778a8e96af1314085851b0a22048c5b58b5720862d525b5c10b0a220d240484b6983322da444a8897151e2a6c5b582fd152d2dae28d93b096d32da409184c50216146c28882fd16ae2d5403886b322ad2d5e09181570a7e02d422d816916e2) (ReplayFast.packedGroup 6 0x88a63fccf918fd53f60d981b106652d8604f8b60903706a440d4c6b80b2021a634cc6918d532fe11e8cbea93300fca4c54fb80820e7266bc585190f00fc0e04c7999ae31e41228c8699af090c1278cd6a9f331dc65c8247198d53de66c8243191d53d6a618c9aa9e7168c0eb54f186c20cbaa77c0130471343e1278d0ea9db43dc0e354eb8b0a0864a74c0390381076e10981da99f332fc1278cf899c31fc44064cc58ab218b2638ca7713de29bc53d8b5b146531a66348c7103ee3312634c1f918d133361ec808a98d732ec63581ff19c132de65b8cbb03c6333265bc1e903ea32da0edc5a300b2076aa73c5f3045d31a61028c68992b18dc5dc4c938b52075a633c1df192607f40fd8c9529ae319aa72c5f51129334631b8a1a98df337c6378cd0a9c72a7c0648b9aa9c30d1c1a48b88a9bf537c10381fb1989537e63881fd18d1537601b808aa9a3168ca6854dba9ba07d40f181fb29b55376a5281df197607a41008cb729ae31a2a6dc1df294a3334a6b8c6aa9b301640ec4cf780b20752668c1e919a131be0ef8cdf0402080c6378cf729af0164a6ac5a303b1534e27884e528092c16295852d162218dc58254d183b200642b554cf8e06454aa66c1d305c9532e02694b4a993083c02c85a903b1531e294852f0345531604c822e839b01340e654c38a5614bc06a54c18a5614b432a54bf8bea08baa5ec665297716542df54b9809e52d2a5bc5f30f1a1e7411554b58b32072aa59c04f0b2e072aa57c605295d52c62ee8464a79b12fc9e654af8b521962a56c5bf29571fcc3cd54a98b524362a53d0f9045d0366295852f014a017c06c4f5985823d62a52d4a519c207f465d54a583ea080c662531f828a4c7aa51c02b206552862ff825721f5509e2ca8575284e00be0179032a92b42ec1cc803b044d52461ea90baa913025c1174c458992131c622545d8d420aca7a6c03528b93a3e16082b71e8139b67368e8f05823d32736c2b5056e39b2a3dc10305aa0aca61bc435088e30daa37c5f90c51512e73182c11d9d504675382c11ec1023602b814501194e5628e86bf23414cce32383ab084d4a5631a842ea47f10e49994f2189824e5278ec57f0b0e1bda77bc4c7087614d26e7c0ff014600926a9c4c70a752fee02f944c966313342d99294881b2cc439f8499094614d49a1840c9663212c42687d9233e103424b85349257378c7a1824f1f7124062ec86fa91fb00ec2c183d70731230e2ff858b04ba18b245fcf211dee19ac78e48b984b64fea438c25d26ad215e1778bfa8b731c1c19c923f0b72007c2b188570e6e21c41b9829f117d21c68ef927f067248fc2dc80190dca49f446181db2912239c00f8011017a23f445c8b3110e123f600f8011017a0bec47e887b0b6a373a461c33910ae48fc2dc87070e6e158c00f9497117f08e4a1b485790ae48fc2dc85550ac6230c316833906e6219e12b943690af477c42b948d247e16e41c387070c16158c00f855500320ce43a886350dca12dc93f927d06ea0dcc0ca82850cfe18b4a4b8653019e10a421888e511ce504447d82fb117d215e91f85b90022008c00f801928de230c91f85b924fe49f442b88671255230e19c87070ea219fc1b9486791fa0bf44324857867249fc296923f0b720e1c8ef84ad0e0e14040b087350d5600442b1855500321b9493e865b0c5a5254a4b81db2912219c04388570b6a224e4498f2d03de354a449c1e303f6356a42bc8bd112621c45b7885690cf240443382f911855046264853b28961ff2a01c51d073948fe0d8833903660caa8abc5890b1a1cca6accd5903f207b41028d4e9ab3455c0ff81e71ab13a6e74d8fbca2af51ec6a84e9b9eb6092470047f58fea02f22dcc3390b720dca3c2c00d017916e6a01833923be1b9437087072922455c06b94a128221e14827829b0e6616342c785b92005373e05a8e148b730ce4383873709da477c370927f24fa0cbc81a85b91d3616d46e781e71ce22f040878a229b9f373c05a8a229d370ce451080b51b9e079c6cb810f177d2cc605a8dd1059e38122dcc5b91662043c74d8ea507fe369a598ca0105e227d22dccb3105e22c5a2dbcafd0b7216dc5be408d806e02323c2c785067250dc91f4785a9221c1c8ef83390aa21b8493e8784a8231c1c8ef83390aa21b843a8927d0cfe0a7ca0854a18e0e524419c94a10e6e030412a9436a943189c060548fa91e3d6aa08c737286e1e16a088784a9230ce48ef87070ea252448f553b5a9424ed46eb82451b894ed612393b4a94337f47ab82431f25500e19c87070ea2500ca48c5f90c0a50dc39b5403a3be47ac38391df01ae1d4493e81710dca52440eb944d041e002400a9402a93f50dc39a540386720dd48ef84bb24fe48fca01811d09da053c0c9819ea93b002c00d8118a93747dc39b51158cf644520bfc17f0146033aa4cc58b0381525e14d8372a92b09a41b952a5897e4a92a49c76d1005524619c8372a91f38041218f96a91b066c8b6548b8b1e06faa44d1570bcd4ed61278f36a47f0ce48ef87070ea249fc9da873701ae48faa43c03d029d521681d911aa9073ecc15c82b7056a3f6474692c91e95035e28e86c301ae4682a40d07702d93d9679e8f6504823d22a3fcf4b1b9a09347b3547d856a3b3aa3dc1f31e5151e615a8ec2a8ef08540de4f359e6a51dc7d6823d1e9d)))) (q (q (ReplayFast.packedGroup 6 0x58fe77d8d4d03ee3b3a9c6c0c907ce4e340b6563d852227cab1cc4c30d6658e2988c0b52622491ab1dc61114d550663649418ac73055c83f56378716130c286847c875304b41d4556daada1402b1acbc70c922ed2b19cdef1ace036c7194a8f810a2a3a93cc6e924f158c614b8bc6ac2303241f39610ac5f096c88c562da35e053ab15c6e706b61d4ab14c5890729589e0348152ac4b04bc042814ea763144c9d856238d621acc62b562188be4502b0fc81d15f9587630a8dbaac37116c29f560da17658341cc561182f64bfcb085619868e265aab6c7132ada0cc4b0bc60707e1585621c9072ac2718d43a956118872103a9cbc44b07ce4e5ab07c3a508b60f72b06c58904f5582e3b280f2ac13041c9e15607a85a56e2b02c0b71c3157b692795ec912f116c1d288972ac5580e22d8c14ac030a5c5e855ff88a202dc30a8406a15b42b407955fd88be14fa24ec527093946368c6874c893b0f9c06484392ac205d424e87ed0f0557ee1c486ab2a6545960869164abf308f47ad55f78afe1792afacbc7051a2d2aaf9cbc705262c22af8c347179957be3728754abdb1cdc39a86bb209d57ae2ab85690d8d57a601f958aa70f153c9c355e78aaa159c36355e583ba0eac2d4842eabc715542ae85e6ab43153cad055e18aba159c3759556abbf48b42f2552d8aba0e142b183872a595776a6c8150abb7026caecc055019d329e6658ca7057633caaebc07312d9575614d837aa68f011c9a355d38cfa1d32ae8c0711a99573e8ab8394ab9b010c0e155cb8086563aae4c09b019d571e37486e3209d57162ab85650c59570e995807d044d57061d684bcab7f4b24aded0bb2a6556ee0ea81d700c6448aadcd1030d9e4f0aadbc1d900c60b8aadac3d5235e0e62ad9c615051e56c605b8dea87530ea484c53e78aa64f9aad7cb051a2556b60d681b104f156ae11393b72b5510260d982ad2195101620284d3081156ae113821d0b46415aad3d5a70b12140438b8628a5370f4c94d55a982020cbaad3c5890bfa18a2ad2c5ff0c51568e2bf85e52b431564314559f8aa21584363559d8192103aacdd5912889566602a8086ab2f27141c589b8a53b0d5494e55959cba04fc6a5558984d218baab4c21f2ad2089a16bd5912b110b5616b82d50979564e3509570ab23154c2b08628886b10d429d558f8b160712ac6c2330661562e2c781c2ab13161c36255878e0e1cdaac2c52b074a4262ac1c35120c94cae9958226a103132428386b3210156060da8f5aaaff0a7c1b9557d8c3a15aa995d32b011155ee1a88374aaf3185c05b8406aaef0d441b9533787be4cdc1f1557587164032ab9c05901154206223838b210214d2ab8c58f0d8d55be215842f074a11b2ab6c52d0e26427c198556b8c2e1c72ab4c05903b9505e2a8941693430c2417889a0aacf46bc0a555658012002c067556388b645aa143c28705162bf2ab0c3e7019205d497f840eaabf1c849b7c4d526dd557637483ab21351fbe358860f8c221c72306c60f0c1a1fbaaadc7d1104d4fc610e93f10445556635886b3183d555e1c2847309793f4e30a86749f433f3c3438fd49f0b387415e8df69ecb3d947c2824b047a3e827c2cfd3048a3e12aaac1290209554e9ab81bf0b1e1cc2aa8c1b3035e0b92aa7cfb51f7611ec740554d87c20f742c1839caa97015401a808a910f221c4448024aa9321ec43c8024a573502495c8676aa8f18dc3a291e5281122ae45588af00495516369834722b5550e37386e10565550631b84370ce92e062868b80a9a306bca68553f8a164f72923c515248d472626291c8a597049c96547e189821f82a85c5ff2a152c165828b0aa91308fca444c37889a30da952c50525493d661628f58a6d708f49b5515582ae4552466c52d11990e6e2c6839aa63f1c0c8be51158b3a445202bc057263d22e604f88b8a8ef00e4a3b5319898a4c620dbc1a7036d1a9e35285610ab6194c3538754a57712fc28292baa32f04ac8cb531d83324c72a9ec51b0a7d54ee2619166a89318dca248742a58b043c96255398e060d1c8a9542f8f1205e2216c42d08560eb4a175537833645ca8cbc195232d54d637286e1235a46343a852d38a02029c9695167a4b213848b348cd88e60e1436d84bc9197232c46686151259248e35986b11245459635a91649197184430b88caa72310dc9c855338a324682a98c3830ace155436391a0aa5f051425e5019810a54aa80bd0171f86198480c4e6f9cd20ad4737552d8ca210baa89c215038113fe27f87369ab3239431b88ec903b3564a89881d1e5a07dc6ad552b87060e141ef5529a83e0542a93c7412a4b129c0bb55238542177c112552185420deaa8fc3270a015476260907eaa371c3439b55198a5a11cc1c295178dce543aa8ac70d0a01544e6ac8d631e8a07947b6498387060e144c1551188e60e1436f950f825e12f2a86c13705cd542e12b862caa13043c288912eaa0f071414d81c2aa0b0e2c4855503a8de18a42fd874ca55b114495651cb88ba472a9e1c519091d0e6e245839aa693002408b50798b9e4d2266fc4c520f11c8e36d93c28e3b1c7426a872299ab14ac297924315192db62948b4a96cb14a4297819e96c714ac2948b6316da10fc5b24b63888611545b14cbf99be32fc66a4c69a9e631a2a80c04129ff16241ce48e991d223ac2b54cf983ba) (q (ReplayFast.packedGroup 6 0x37129e2c35d02c21c4c296956ca5a74b4c9e2523b889635e25fdd44d17f604d40c951638e06145c8b1883899632d2c5a7923b151932be6578cb10a01210e381834702ae1e241b384a710855d76264853aaeb71f4c8c08410ae4f143cb9356f58dba1b642b5913d2de95d6632493528bf717fc2fd8330aeaf109c21583ad019d5d5624786ccaea707e401757519d7a080c764492baea224ac1248dfcaea3093c1258de29b8b3d5c6e2892aae9f07d40fe8ef29d8b3b34726847b1d895d36891939cae971c1c8ce476f86c60c0c822409182120242088c76f02215d26095819502a14cfe3e990ab267d5d1e283844f0a715d1628e87070e615d0e75b82c11ed55c4e07f8116a5eb11c423a86cca3cb065c09592b08e8f178c391c0852ac5134e1ad872288271b9c3aa44118826104425192f4894b110c99d87f72e26134a20ac17b02f2129425384df09c210548f28746a8d7110cb86946b2d931fdcb64538b87ce10e40648515016a055c0ba967f0f061e1c3e6876927155d06389874cae7f0974ac756e5adca302422b8c22ae7b147435f91b0ae770d1489a931eae730d0c093973782ae1e22b9aca070182476ab98c6db26b954fe24c915aa6ff17fc87d523ba6fe2d448a3870316a60bc491d537f940e0c244bb9731099216e45a9953f247a2d045a4812f0a3a0c1c57e937f020e5cce24791a7029e589401d86cea6ff13249bf8a06ae63465c546834d06a22d045ad8b52ae5f142c29b572d86aa5cae3739302ae5303048ec55b785be156c37195b6ae4f042c04844a1868e1282b92c8ef2e2b04bc36f95508943460485584a0ad9305ec0bc849b2d914cee3e990ab26754f4614893d0a8d71e1ca3587d9092e104a269c5390a76134cb8a57238a1214e2b90c44325ff4a9c3fb92fe91a706cc0d782df11a555560b19554adb312fcb6c534f8dc64d3a5c0c4c11701483e908920e9ea311c47a85451804251429d3c51d274d54e6284953889b310fc26c53a389824e8a3e2c4330f895c7e2e686f6a8d3131c22a80c928d15c7635086ccae371afc8e7571981aa39125dbc0c9176d5be609396f8ae170d0c1a38bf8a5ff0324221970b0a76135c269849702f24bfcace5717814a5962b8ac49b2cfd5c4e26b8538acff0324b3f8410a6730324221970b0a720d043fb875521561f4c31a9338accb59944015701a5e25c02b88c211055151a61d09468ae1f174c37d570d88864a9a250c17902f613842504d5388aa354ab85c4430a724a9c3fb570988863132b83d0b10669210e42187b0ae0b42ac8c087430e8a1384a9252998b1e1b32290c3470f621edc2909181233e4a642504dc5849a3712b81c0df0a715c063fb8538a36f41e41134b2b80e22caa0a0d1b702815bfe2c386cc88130abc20456fd8c2638c638187209b1b36340738e30adf711dc23a82b2a8931d142519448ad830d2495356b1ad825ac460556c188a65b02b7cc6d720c14da628491cd08b24da442656f78032007c1c280cf08515bd62e986fea54f1f4c85580c902f605e425292a6ade7132cb2456ed810a5bb2b78c3092ddf0bc44cc56eda83e053a9eac47327a95bae14580f2add3052411256e788b214eab72c45508b2302ab71c5b30ce15b8679f8f67048e3732b6fc07924b51f263e4902aadbb14248985555855a55528c9d19301155b6e03d814eadb3141423e56d78c261c82b6ac28b05222bf2b69c069029d5b4614f8238ad9b0a7cabb5339ad9a4ce2b67c7bd101d4ce62219338a677032499d4fd3851e3f4ab66c4a508255b2e356880aa8d31e1c85587d90fee51a420754238542508a8eac56b21124752b64c4d70a695b1e37383550ea55b161f3933f81924cfaa35c78721561f643fb946aad8710ec73656b188a65ac29bfc50b26fd5b062208c06ad7f12bc09691d0ad7b0eac25e56bb8c6e28e2b5cc10b09015ade0078021022d5ad6383946d2a695ace3ad87faaa6b54d43a756b188763052b57c44717315ab6184830712d55aae080804302395aa61a38bd2ad4f4524afb90570e610e6e022839aad4b0a341b356a3849e3bd2b50c4530a755a7e3d7879aad3b123c36791a6a67b0e846a987f70fa64cf29bed37d0f6d5a6e02181bcad33353476781e51db95a5e1a38b96ad2b0d1c5135693824e0d0c0bd522ba456469ab48c1b3035e0ba2b47c6bb269d5a360f594ca92fb0a344be568b821a29a2b44c1b303620caab43c4eb0e9d5a163fc877712f55a0e1d0843307815a062c48587234159fe3ee878b02e959f6b3d966b261e4dbab3dc5170c2e59acb3cd1fd0e4159de3558492a64b0f9c99256758ab218aa8b2c50f22c959ce02a8024a637144c98d567186ce49040b6566f94ce0e2c528566d89a605b2149c293161d59ae28a9660977303245dc50ada15a05e24bcc0b912f159a679386f11e3d599e531829313f559963dc8366acc70a2c1b355458d5e5512b30c0b302d9597e81d83f0acbb184c38e565b86862852b2cc05f019d595ea1680bc8e371004afd871a8f131e240bb5655abfa192422f84e909d6109c25b874caca7184428b80b508a205b4aafc77b0efe1f3c420955eaca308e419a535f88664d7ab27c3e7261e100ab26c4c92c91592e14b80c9285d59262848536ac8f1ebc3c95645883612f2886c48f221a469ab21c5130e4213742005641a3fa05b2b04c3892c11) (ReplayFast.packedGroup 6 0xffc77158798e56567c31858779e360eec7895875b0ea36b411e8da8b0eb092411f8ebab0e761b4c38cdbd1df608fc775586f8ac218c2c36c23b018161ae11d9867018259b2c34c20b02a5619ec33824d048e3b7ac33cee7047e3bd2b36cdaf1b7609046d6533f8192055c059828b01e61d943b3933f0eee59b2c32d0b50925618e1a39704b0c302cca40853888231e2c42787870fb2032431b8410b0bf116c9f09374b0bb1b7c9d653ab8afa0e349d581b6b0b7017c069535fa6be2e02c2cc33d2809615e0d281a302564b8ac2ad2b70979614e37382e6b0a302dc30b8404b09f0f9cabc584d8eda03cac25c019003e034a3c4c1570f120d9c25387b10f6646043bb921b0e8111fe085847eb093147490586bf272a1cc402293a4b08f0d1c8de535f8fbe1f4c9af58458db64c0ac21d2630e416106b3584e1276160fe0b08500b07b1444b5c52ab8fc61384955583b89be47d2c1cc0b52f121d9491f5837806a0224c1ac013017905a6288810b02d160ce0cc8544b063489c0b3582f833245b2c16c43f259d60ae28a80b52c2960a636d9308b04f1474280553982ae54e2c12d1fd105d44b628b834702ae210c8aa981f01ba0b148968178b047146c29f86bf272a482c08a929b0dfd6086855939eb03f055c1a3816d0eea42ac8c0939f094e4acab62c4392d8960760a9936107b21bf23f0c6ff0df216c43f05641ac8244c2c0dc07f029d6066195833102c65172a49d4930a71605e1a08366a71b055c05a843927196056bc487748c07180c1f858138b061bdac08c54f0b3a5ef2c07c1290299603620f8654b017163cae656878db65a1c84a5809836606bc16f580782c21c4c1ae8330af2716642fa9792b00b1e543ce90af0a9608b2c01c1cb295616f2c00c34702465842af7c1d7192657babffc6252f555ff61ae927eaff715fc31457f9810a05423f0d361268a041c03487e0afef027405e57f5836606c419a43bf880219741df57f38436054abf8c12f05ce05440a694dd80b25372bf7c12b03150a1e1438b4305120a3c5915735814e034ab5fd6bf15ee1ad457456bf8d621acc57556759b5e036c6a255178a5a545a8aec12d22b92cfe35a8b3eacbf597c2805373a6e63af2799c2471e6555662a79674a6e73b7c1218daea487556461686b51839016e1e7805b0761489635886b317852d2e09496be968f180420b83f0968b2d2c5a289772e6a281c0cd8b472e6a066c0cb8a07151a489406a924301824daa912c45f24494dae05a8d92968b2d2c5a2830116852d1ea9e80c1016a0cfc7004b45827a5cd41b18199023e2a3450391410a32048c5a28b472e6a281c0cc8a8d02ae048c3b8c4cf00e21dc25a3c109140d2d165a291e708b62d349c58b46a44b281c5a68b43054e0a5c9125193a50204bc0a680370dbe14a484a935d24d2139c8c94f578bce1b7c25e4f379e6e4dcc9b58f809e6f3d0c7ab82411e6d5fb682f8bcaafd73d6c0f18f72afd31a0c8a257e7a0121bc480157e586d20db478657e3842e470abf0c34d20695f7e1a885b8810301ec040958d804a439cac6417d874210fc064817ca45f144491757dd888a4ceabedc6db025614bc0cb909509ce13ac27684bd26a2435c0c557d9832e1512897c50b225d5f5e3409144afab061c06a56cf805215c41dd847b071a5b3c2e050f78056073487b9032afa70994a3b54138af6093c01752f38332504a8f0c51b25e51f4628b80b51c6220fc3be87d123c15f4631b84450e064ab440f97cf8fa6460494884a30e7d5f3636f82e296eb185c3088b74af9704bc17156d78a2e5b5abe4d14325025f1e01b811caf8b1b7c1a697c3825e0b8cbe0d1cf2492160496157bf8a9e168cbdec6cd0df5373e0cf83748323373c0c857bb823a053abdcc33d2afd44e60849138a6fb4df41b357b78d5620babdacf1d0c594bce979953caf6701940ec52f38e0e1b6cae9918f0e6145168a2870f26a114863d885210f02460424c92f2af631cd437f86f90b3e493abd7c12d00f60542bd6d0051eb609147cb57ab8e1a0cec39b5251868e5c1492857a9a35e5a72bd3c519235e56e2bd2c2990f521d64a5c50e3a1c608b2bd1c6db0ea5575e2d190d89657395c1628f0a936726cc0378b2a9367575c4d954c58be65312bd0c3d307295e7e11d862caf3b04bc93c579b812e539a2f5c3d70bd55e66009800b01155e5e009800b010d5e563cd87a32f27072c002822eaf23517c7a683dcaf1f049c0bd53bf8c9247ac9df45eb8b0617aabc6c3570b71582e064933b2c155e2e0cd9094af131f4c85581572d89593e28a91032a66041c1c4964f02cd4de60a6937902a5551e21b95469d2b0b0415a8e94af0f07940fb8f6eaf0b398c15d8f06af074cdc23657819eb63a8415d8fdaaeff35c41dd8ffaaefb160437a86c6aef70fac2175779802a006c069577782e216a406a94530caa194c88e855123595dd6332866b20595dce31b975aaee306b40d7821caedf1ddc3fc853898d331a4add576d866e0deabb5c44f016e5d46ba39493a92603caba7d74f2ea15da61ae81612606419425d92db03255d9e11490c10391373e0a8814d00aa00dc6e7576580725d8e2c281c2aec311dc238811caacf3f3c3788fd8a8db0454ab351ff8a3a51b48ff8730aebf110cb91556da432043c3f4877f02cd513602a80891b8b002c069492b9256))) (q (ReplayFast.packedGroup 6 0x62c636f852f026e555a994c15726524e7ac57c4e509ce48b2a4dd0d905cd313657a80c9189913fe27684fea6271c34a4d4c5182da03c40aa931295f32be46a58c50b15b084c0a858ab84ca522ac54c51d23410f0e09183c2b14f0ce419b862eaafb188cabe58a58f5e1e8a8d1d0d123454dc6299810926e1628e2c7971cb1430dcc1bd989f830e5762c4ec5f32911626e1a89534b133037468e589794320e2c50e4dc5823a00246e247c380aa5e64069440f87420e2c1f396830f86103a254c3a109525a0ac4ad19f2e45624eb248499256562462ef8690b11f10c4bec46a78d4e0acac46c1f51edd4c0610e9301044d622e0ee90a2b11318dcbe7587d8b2e5d9ac3dc0b51e4161de1538deead4f1c1cb53586b818e4152c33c38b1f8160e632a8fd6b02b1b7c9ae57d18dc60abc17153c7a78e5d1a83bc0b52e8e41dc0b35479af920ab4be64411888a1042a24d1810fa64e4631b8445289142ce19f90b2a663031c90252fb887260e277fd4791dfd10461a38410882b10dc30887031c6218dcbe78834882318dc20880c908291f4630884510fa144d699888348e8744d43a152eba5f60f9c31b93912fa2212c06e92eab007046c731580188be15123b8c6370c2240b23adc1090ee1136626c875b09b64a32ba6c157302a480a9ebd1e708c217748c285190dfe12dc9eb570d8dae049c3ad51c7899e471ab67c3a130015b2672890bf02a5360e05a8d82acdb515496343c3899e01c41e155dd8a622d12acac1af035a087a9ebc3db07c216349eb54ad896e1b6497750dda1ba5d32a55d141220654cc022929aa8d3055c4bd912b02ed4f1e83b9246a767055c9d0d3a1260f3b443c151d387b211b2196c32d0669451617290ef8426535a857c6a120693b5e27586089d733b5c0fe8eb89e2704bcaee4f03819251a4b8696c89df31b742e386fc9dd31b7436c8ee29dcb12ec8258085210a053a771c69927661a5a3dfc51d08e24e5435f920b0dfe1be41c18583008a5adc25986dd0db25c4c2b5924f0f7d3b8601b93069dbf026c8184edb86723b661a6837482770064011813b2aad3b5636d97a3278e1d3a769c6db228a1bf2768c777248d3aee1c587c49ca301141cb4e4f8a2e0242710c45d26e936e60ab92589b5b4d5ca4587329b5706648ba417d82ae05f26a5c5152719350e0ce91729a8311848a04813abfa192427593508f7f4344398479f8bf219fc3164763aeae03520e6c583264100a60e68ecf0052012c78a402d8b2e16fca5590ae80530734767802d0052091c11d8763018236e23b1c029048e182c11d85c32fc659b22e1c23b1e2515de3f8863e84631e7c118402d839a00b476740fba6c21bf2016c02d07763c3401482470c1608ecc3597d301823472016cf0d0052091c12081cd005a03ec75e90db1b5d03ee0168f0d00521efc123823b30da06f4be981bf001234742a781d91b5607cc07d402d8052091c12081cd047600b42cb85771d7a36bc769803f04164b1c77c82c505724eec7298eed0aa6040481a82d902a2045a2bbc02d0b2e00a412381cd0476350c3df82091b5600fc9638edb058a0ae49dd8e4f1daa154c08090352502045a016c1df0af200a41238241039a08ec01685771d7a36bc409803f0b864b1c77c86f12d9e17043b18e528aef00b46a08029048e08ec3df82091b5615dc71047bf839a3b3a016c1df005a00a412381cd047642bc3df8d4b041203046d44d4b818236aa6a1c20f042a3ae2016c579005935060ef80fb0052091c12081cd0476170c40982151b52387c061c0350185204e11d8ebd1b5e389401c80c28b8708ec6a08d1d1a5e15de01f80c281f7165c1dd8579103600b630a94ac8053073475d860b047600a407d8ee9037a010c2e140299dc2077c2bb8ee30af200a41d981cd1d76182c11d87bf01f65f8cbe982091dd23b946a18ed10de2165cc3e85c12d9e36b44078e51007e00b23dfc60b30d515de0e68ebb009708ec94b4029839a3aec0258029039a3aec2bb82171dca082476885971a9615bc0ef860b1a860eec11d80fb1dd2170c3788043016e17046d68763901e00b63de802c8aef073475d823b216a3b8c2bb8ed88b870b147284577807e06f2014c1cd1d76182c11d98672cda00fc0de823b039a3aec30598672cda00fc76f92c71dd215dc6a58d4303be00a439d85850b223b9477183bb0cd600b43df88130de2170a016c02d07760e3423c811d0036446a014c1cd1d76352c6a18e510052012e85d8ee2805300a40ef823b039a3aec30598672cda00fc78187c10ec604fc02583bb1dca3c4e2c293ba9e0700a411d81cd1d76182cc33966d007e4b1c774857721de0eec77285850389352e305986b039a3aec11d80392a2608542c88ee31a963b661ff8dac9c47004c05d4d4baf3202ea3b0c597009e600a3abc21123a501de3868730809701dc02580c31c4507361228eea81f708eca4592c90b1e4b1c9dd81df004e011c01c988930ce352cbf1820930f63b9c72e8f1330ee3c6caca8ed90356025c1bf8597009a01dc3b087950eae073407d82c9218a3c0ac44c1df04763654b368dbb1b6a3474bf182090af236e46d583bb0b2e013409f80770ec61fcc30a85beb10f11ec78a58858b2e600ac3dc24730f5352e6a582471a85544e01c9512b10700ec9d258819dc2090c760587f8ac21b32c3ecee730f7) (q (ReplayFast.packedGroup 6 0x4ee3868387077e14a4239851b0a02239ca9e916d0db661149a9952b027662cc19383150d021a14a02814726ba587a1bec37d11c6105447384a50e8a065cc5f83830022007c431885310ca2184c6380bd0f5a217a431d8b12d0662c40088023317e04641c1801f05ea2e4447b98c7021602f46d088f48e8b239c2528197317e62c420a837d11ba158c2ae865b3052193c3a286370022065c01181191d6a216417a887b021623da3a2c92705ea21aa252c415094a239a31cc0bd0c524582252d8b11dee004400f80bd23b65a0c429441591ce105425287451dee217431c8011004621fcc5f890b0232042c72f47458022008c00f819710ba62fc08c887f1216042c05e80b51b4d18e61c18011003e0064c6380bd094a242443f80b50c72065c42e98bf011201c4a828d268c7302d41c191732a0a36d2252c01f0032034cc6f441586fa24341a78415066e55fc1be888b11ce454449488dd0ac61574492864f0c6e18e405a84a48c73004400f80bc894b0df446e8925088a11a4707441586fa222c473915112520d3c8cb88dd0022158c00f855d119202ec059984b25c61054492864f22fd105625d837d11ce23748c28917087e218a206c51308290efe471837d91ce23741be83bf0c7263943a2863511ba110c20686db26060d04a3588af28124d0cbaf440d8c6a237422184a5115e22c4381840c8e8b158c2b3855d0aaa23a43a288ed10a31b6cba04745b1ca110c38188992e464b2c3fb87d3272e23541e288da8c7702dc6c7440d8a0e0f9c2064639877e006400f80d10a6223741c183850c7211942ee83df00d2639438c84430c76228c28384bf10de14d405a88030eda03c231dc7190c764bec443463ba5f6110c9e687f710064cec3b68635247e03d405b828531b221ca31cc3830886260c31c80c91c7a0e0c9ca88e10716236a31cc7190706004400f88a3113e0e2c05e8e0710dd0efe46e84430a620e0c1c284690c761d1438c86390192229c44d88a32a560a5c1df93cd1162227c3fe863707b6208c9e446398a6211a400c801f01a218e446e47458a6211a400c801f01a2237422185630aaa18a43a286db0e2663947208851114e141c99c48518886214497f84a50682584a428c611115d1d162aa85630c5214c42348019003e034446e8443125a49dc72280c9114d18ee29884690032007c06888dd0886454431c80c9114e39bc4584639888639121bec8e70ace008c00f8019118e05841be834f22b21c3419c832f316e0aca1bec8d911ce60a446e85310022158c00f855d017a0df4234864f088621dc05a8d591c1d0df6473982911da239c29898e70a0e237422185390fee46041be88d50dae0d143a2437d91ce63bc28388dd088614e43fc87cd0fee460432d853131ce18ec31c88bb11aa45f417984dd0e0a0df442892cc9177239c008801f017a237422185310046006445d9549016a3844a588e1491770bcc4738011003e02f41c1939511ba110c29898f30bba177c23288bb2aea22f2c79ce15016a21dac77c8e7118e4562966d2cd0ae615bc200492d926239bc49654538bc6021a463c7190aaa158c46386290a6211a446e84430706004400f900d203e02f4943c3ff1c213bde095801f0032514a463c8c711b21c6446e8509088660a429c87f731ba46049438ef731de0bd448358ef8886142429c87f723024c7c46a5287b0520584297812b2aae1b44095801f0032034c0c98341256623b2463d19711ba21641a7850908864a1c3fc87770f9a231c470984f31dd63c60598da6b1df63a4c76c87331d70cdcabf58e9816a042c0b348c78a12110c94387f90f9a0d3c8cb98b1309e0e0c00885670046045c159848f23ee0cdc17788c6b1cf14bc8ba9511034963960648898a8a7034c958525f8bbe497a72fc8dd3052514c6ac8e5eb1c718dc4724d3780e2042c69b58e186824e7a77bc8691dee216c43587f723024c7a947d28f0ff1637e0b092f2b1bb007c00c98b6b1b7041c83b55e387060e141ed83dd010a578a8acc5630ace15742aa88e89a534564390486390c6004400c808908ca245c0388d28ac3f004400f8555017e0704996961eb1b3189434858d3820e634a99ec0bd23b51d0624c8740877f11049e687fb0f8e1fe43e68505098e0e841f3838b077e4cf2c6bcf671c32090c7d158d59f2e3ef41209004b1a7147424758d1a7864b24a99482b8e3e45a441558c981a6064aa40c0b3290139be46e85630aba196c31b864f08d2408247dd8b111f539a673782b91cd154aea299352915702142f1952a91470e0c0088023003e0064451939511552476c64888b0a2e144448e58c98a126322c67c20103de3dba6c1c0c91b051dc6448888f11ba158c2ae85550c9e18a43b8888c893b048c24e58cd8d6a45bac65c6ab0df13bde77b853910be10c4220898310c963262858505110d233609588ccb1831b6cc6098b2ad070044011801f00320bd4aa445ef8bde5a0ac63c4611305150e28d8542923b0e0c48e49279252241c09b98bc923b249c9ca891c910f0e0c0088023003e00644439395111d6316038840eb1871aac91858c1a4fe06148b658bf870600440118117278562f636f98b2b1771c34c5a5165898a4592c5cc6df2aad04ee8f99309027505761a2815cb16f034c90258b58a5e05849ea4e6f9cd20adc73758b38a52555abb2c2192ec9) (ReplayFast.packedGroup 6 0x10c4471975d0ff2171428e921911c138f647188e5089a141c43b97df11b214e43fb90ab0e1a62d444c905123e62352715c8e502760e141c384270aaa51bc43b8011003e02f422880b51c1919c609d863511c611642848e2b0ffa208c38c86490e2619d43388e07052a16c445a915111ce5b8c46d901922a214b471e884f0a3d38f6008838708e61404c5a88772fee067c8ec4e2b8a72238a703c8d9052e23926dac09b083e616a6d0c149306a4b826cec685281d14861a385209b0714440484d5b835e5dda439c51310e5356628b8e309a7b0294c4f4853899e214a693c43f1e0500ce01993aa970f04bcc29447f898a11fa5afc2492ea524c612094c4925f1b6c37b492d898a60f2485c69d2ef9241e1c3890a8e2b1c544834929aa5a04ea493c275293124960559616924743642ac90fa923746dcad549198276483a48bd8092195244600495c2921f10dc95c490d88a23f4a485d6f70275242626396a0920f1b8cb4748f786065ab247ac51b2809237628c96069197010c08b48c98dba168c37e48c78dba173c37e48c5889e5d4245fc515117e137c26e9679248d22fe28a80b5080e4c443e784e1107a1c8245ec1572cc122ee38a934e9163522cc3248af800a000ca769032914f0c6c30048a385de2e4244fc24b049a36a232bc89f0cae080c1008d5a913f07a40f881ef1ac5226e44d81e303d207c47a2489b913607d40fe8f6c91373ca41018f2c911f17fc889488d8aa261fa445cd3d056e35a2444cf1707fe3c42443cda50572367243dc57b294521ce21c984e90d722fc43586610cca3c6a435cef50cba3bca434ce11203e093c7b04865859e0a6486681c890c70964964486195962b0c3578ac88d8b0ffc7fd413b91ba04ec43b81730d892176381967a90b7142c9b84853887e4af23d6c51b2ffd1d16233953c8d8b004400f8019017a0344064936a886b02cc079417d91aa2d6c476413b82fa226400f8019316e04ea1dfc0b500e234b209dc89902c2007c00c87450d8a04ec1df84348e8b034c97946c5827622641df874502c2217c37683830022159c01185551e2a45cc08c86c51cc63c9c23d830d10c11d163a2830d05ee216a3a2c199086b217417e88f0877f2264297813b0dda04ac1df817d24ae57820bec17d11c50efe1df889882fb22640be91970276007c00c8161069e218c069920510a6218c09d84350e8a1eb2431c77102761bb442748538ace008c15989230e1a0ce4197484f8706004401181172bce124a3a2c13b09921d14c6e82fd10f51eb617e88f6886b04ec26488dd086a1fe44298b5f10c11d1608592be82fb226446c817d11da1d143b8817d027614bc376801f00321eb442787f72c9a20b4447484fa30214c40d29175109e0c24434484fa63e0c3442d47ad825662dcaf047718a3a62ea3a2c13b11ba0c0c264887f12162e1c21a418fb0ae063a327c7f70a690efe1ae8161003e006409598c886fb1abc38e417d86ba058498484bb3096064a09dc37d1132239c1df88dd0276193c3b889150db66114ba0874531660d0431a98c7024221fc0be89088ee3193c1df88e711ba454444881570f5a1dc4c63843912360e84ab047718c9e239c8a883bf0ee21eb60908127317a241a3b8c8e722a2193c44888dd271624ba327c3bf11ce23742b1855d0e7a1dc428d87ad0872218c29e8865109e193c43585550ac618a419b88cb203d21aec718ffe90cb146428d85670aaa1b348e7484f8ee21eb4431884f002200641df819b0112146429e801f017a0df406888dd0872146c27684eb10d621941b68d7901923632435c011004604642b38555066e071436682b31cd121962b1801f06e65b4419848638022007c05e801906fa034446e8d8310ed213e1df87710ac6239cc63873d0aba193c3d6837d11ba004400f801901a202f442788630c6e360c4464863819238aa427c38300220e1400c819b0a7a0f6ca2983dc8f5b0efc3b88519109d1dc63b883bf0a7e10c43d6884f91ba04ec064801906fa007c06883bf11ce0e0c42798c71212541471f47ad8276239c1df88dd0f5a21fa427c73d11ba158c2ae890f0c9e18dc72547ad87064f0c0839395122214a40ab8517317e05aca8887752d8223c23b8c3bf06fa237400f80192f160344c5f877101922224008801f0f591dc647383bf0a7e10c4bc5873d11ba213c42984c501921dc431b888d318e631444147718a1a23741f380c902460efcb3f933b281205543e587dd10be1e2c3b8888f02f655e41a098ec909f004400c837d003e034446e80c90f5b02f49b544a3898a14443c185c531865ae209dc4a311ce0efc294813b2a220d8c1be88dd0ac6007c2aa80190f5a196c3a280d10a86032449886290c2239223d6c5292a2247cc435892f302a0c2c46244a391ce0efc294813b2a220df446e83470f5a128c4278865111a1454048484f8a525444c6383630a8621a4b67891889470d1c1df88e7027662f409088dd019205ec3c5884f2566128cb0847ad91ba0d1c1df88e7027662f409087ad068e4e7c43b485f8a520e1c239851b2a291eb63c3878b0fb2213c9c8413b827623523a2c8e70ac6157436d86532e8110560ab81788277239c2ae801903ba04ec476841510ed129628798cc882b0e0c2b185670aba1554828878b109e4c7c47493952a12238209dc8dd027623ac43b85172719))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24346868311c606740d1914130be14fc27484272eae2364ab288b5023a2392473cf591cd60b0c74f48e5af324d32471d53d034522d62ef85cb0bae1b2448388e3019e5d5c00b83eb1169238e00e80a5014e422430488b5a77e15ac45d836087db061c46c956506da0aa410d8217116a0c4418b8315033a068c1f6853d0a3204749a6925b2a9a39b42288b9105d6112c60548d9802a006c06743ed86da061c0d1819d2aca5f5429583ed06c2496cbb088d90a010fb61b6818703465f5429588e10a02238c1f680ce91c7017403087db8fb6236620c853e916b0db4154821704360a9cbea8187033a068c471814f095e01740bf80cf0136029405382810afe22d446c48e386da061c0d182a9042e086c15395652faa238c04d80a50146029c140857f116a5d8446c48e386da061c0ce814303465f540678061002a0a9cab2852b023a5d8484d8519245a21dc29f852b0832116c19480bd212d238627b84ad09ce0db40c381a30e9a47c429f48d98346067429588d90a7a14642139757269a236e005947491b3140438690d291ab166487b48b58afe47c444c853e9157071c86088149133146ca3748598bea216243bc6df0db60d8242cd4cb218208ba194c3292a3d19c637190f08233040408c4563b0ea4dca2aacec306ca3af2246c161275d05f61ca9383302505de9d49352802319c4471801111ce05f447584c9091a10c428485350ff245a471f838502760e1c0bb8649085e031c246845d11b605f4475801111ce19c447184c90862142429a88030eda1554a1988768aab05dc09d848d08ba236c00888e700e22164a8c82f111a905f609d8177091a117446d867111c60044473817d0ee24204470417d8022239c33888e3027605dc246850708ba236c1c385630ace0e1400f855d0aaa006444c80cf085e20c431a86490d0a1fdc476817d2302618c97388d916aa23a2008c67111c604ec0bb848d08ba236c218838300224e54470838b2576043c43b401182ee04ec00888ed10931924428401191d619c4471813b02ee123422e88db098e10c41c38385003e006429d87f7109223640088899019e4bc421788d50d024922008c1770276123422e88db0022007c00c919710b2022403888aa909319c447181770276123422e88db098e10c429d87f7230214ac98f88d51092226409b98b8909304ec1c38385003e00640b99863019e4a52246c8770ce2238c008801f017a1232338c1770ce204ec22f853f0a3223844c188488ce304ec0bb86712c42238422f924d1093236c1c583830e0f112c8064671827605dcb2a88ed11ce1b4c1c2838708be109c31a855511d64b9c42388490b8a201433888e10d5e130c37985b10c72225c46d4671827658840bb46398d5e58da0bbc177121223940bb88eb0c2215542b18629116a19c431c83830022006436d98b3123a236c38388e12786050c42c808900e235f248ec13b07060e1c00f90672c1e060caec470791ca05dc47586110aaa158c3148383273505de3388639027614ac1c1851b0e0e4f540aa891d0db654f4c60939524fe62cc22d889911c20d0409088db0a1a13040bb838b0f061714c61847c923b18e4a9e88e71a6e238431c88e5027615742aa845b11b617942d9838b123934de31c86710706004401193c3022e5f7ca8c8e5f11b124761c1900e916b19c431c91371169242647388e511d618442aa85630c5218e409d8011003e157443b8e2b08b602f446d85e5016a16cc70948b591ca23ac30885550ac618a431c813b0706004400f91730a8a238422d8877017a236c05a838b1c1119c609d8639070a0e1c2b1855d0ca2109c22d88db003200443388859011201c4008801f115721dc05e924a8ce318e400c801f1252033c0088197267a21da31cc8e502760e1c2b183850aba155431c8671115611b421389090ca110d61478434915719c423689068ce318e42aa88e502760e1c1c2801f003222ac067842f12525f7c33848ab91ca18e447184590aaa04ec1c38385116a22ac063842f12522426bc6867191d651bc3088670916b14e42858876915723944848295116a247447388ab3162216417788d4923b238c401876d11ca18e422c8877016a03c4034974906122162484c8e311ca116469b88e71212031c43b891d016a524a484c8e30c72239449497470ffa208cbef890911d534de31c88e311ca1164bae88030ffa1db441188771c0e5f7c4758d371211381e4948d37818e414a484c13b070e0e142178635255918e646c863911ce34dc46d8909061a216269bc8e511c6116431c88e72eba1ff44118e0702760e1c1c285b30cee18d471e8426921318e471e95e28c7334dc4708877121218e269bc4791cde236c0088023003221dc4848859011204640d28d36921315742b188e511c6236473788db12121fdc855813b0a560e1c1c2951111aa414444c88cd0ca211b42134e6f91b204ec2958e6f11b2381c4718eb511c2411c43b87f90b8a0044011885902320694085892d1ca60bd435582a92202235275ac8d91d6a18e61c1939511d623940088563003e155443b81a50c713ad609d852b1cdf544445588d505e622d2720d81724fd38f621888d911ce38f44758e4123e6397e17b88d49c83238c284975d0ff245a471fc8ed0e0647ea71ec8e50862238c46c975d10061db443b8e3d30d624a271ece3d10ee) (ReplayFast.packedGroup 6 0xadc7858ec13016395a982cb2b2b164c12988c32b27fe0cc2457c8af30f94c1676082c11cad4bfe41f877d02cd3c062c083de9d8f3b1c15a8f009e8b154c0e14e3f866e0dd2684ce3f16011fb609696da893f07ec1008f4487ef0d1c959849f0e06149428b81571a12607c3c191690fda0fdc6ac4d0982ae34220c8c1950256064494252f38e2654d26e2d7791b894a1e228861122fd463e8c79286a5bf113c9e6810f0ff21ddc90a52dd829e054c969c12b03454b363fc9746a57f055c9234f838e260cd27a3c74b1e8e3e0c1218dea8f6f0d9c3d887b7257b46048cf9892a57737dc7a982431f1d4ae615a82b91ed54abe11c92ada77a05942805295895a4b4a7d8d2951f620ad47a4529585860ae47a052878db649ba93bc4ad0c0246ca930d35905423ba437e51fb8a2e4aba83dd5332466440a778c10f245e38a683d8b80891b0d742464e2580aa107c6a2c0a501a534be6978d791c5203847784d2f9a8a03940768d2e9a8b35140718e24a11b2ec41a38aa09f3715d40ff9032998b153c6624cb3812e079412188588d531adc354418982f21a0c7cd841f301a423406a852d031232cc1e684669f373e6ca2f91faa4b32e7c91fcaa5177a2e3ca848a1ea41f00a46dd8ee704863b2a8fdd7e50d0605e4154821b1e3235340748dbca1c312f402e90e08bcf161410b85e69f373e6c0bc844f1e313e6ebf28f9aa3df17e4bfd4f9b8d0647bc205859d02f23e6c47185f90ca215148fd96349f371a0c7cd82a6a3f7114478c51ef8d0647bc153834f01a947be2ce8a4911c63e6e0bc826b1e1922264448db69ebf3e6c70682431ebd47b622c8b0aa3b7162c139873aa3b3142cbb78166a2ff137c2709843080d45867a68d70a2b3429478c513b82123ada889c309179143de3ba849b304143c6004930491f35c5447c50cd856e3d4a75ad80b1d69432e3be9246a18312fc92c50ad83a20b9a84bc11b1d41420608781091355414e00592dea03355c4ade4fff8a2e491c30880b52abd3f4e7b686c10ded3ee618289fe9f03043451d4f119e22473a7b6c5830b0246827acd71512053cee006808a9e5b434c2c582789e375fac57e4f178db648c4788c5810df93c0e7ed82b71d413bde36490089de70d041714ec380be50d275ac7990b1e5d5274fc0432ec539be6a58bf29cdb1ecc1b34e6ba1ba0b9a684c3472a4a4aca18bc11b27310b5616a83171a11397e0c381a29c7f2c441a48a7c9c7b160cbd04e2b87aa42fa709c471268d381e0f694b29bb70b34580447388ea11cc9e04dc9843e226c57e42d587f60b52618cc310f1936fe33e946e9b33082ca6c4d378b32072231ec5f5297e19942ca87a30f5e18f2682c78d0f3a08a2618c79d29cd2eb601d94fe95d315d40f385970b7d2b9e1d9808e949319fc4c1c5f90ca5247634686fc9213083ca6b4907807a5d8216ec72b05b923b623884772f8d238602781c690c300d42398477013659ca3edc59929725a7c31f47c98476090439d8d988f0f3ee46f182471f011d2e3a58249049a08fc79d474b8e92372411e8dda8e9309041258dbe8e4742ecc0591a087db0a74adf822286fb05ec930882e862f0ffc68142dd8b0e4bd216ac3fd1a09006600c801f019d05e6bea817908320fb40c388d92aca14ac1b6819d0346117c29e845b054e0aa447282d5095a0ca41be83610dc60b74391870d062e1d2411195db02920a04bd382d711d51d2610a90bb2ae2496ca99811c8e470b540c3836d02f20fb40ce97d50346117c15488e506fa0d8416e86e3095a0a9c22d853d08322364ab2852b0a0205fc18a80792dbe088c85d826903760474a9987370d8d0df60c3836d2faa14ac20e81a30a7a12b40ce841909760ca422f82a9054e47c41f687db0e9205fc00b801900be01e41118269037618248f542d5830e05e48f8836d05aa5d041b042d5830e0db41f6819d2faa05e40d1845f05522394153853d083a47c446c95650a5604bc98b95512aae12f484d8475023a496c10a88eb0d92413cbd5417b898247b20bcc36d030e067416a83ed030e0db4bea82850682031c1be8361249204bc5d181a32a7a450429f85030e4605ec6108c31148a02d426186af02ae48e40bc81070f0e053c3b4932682f72e9495a8847109a171489d817902f6055c24d8a3b0c721abc51b847d074a4b72391cacd159621848f7437d85aa0fb40c395652faa14ac1b681a32a7a2384b2a9141055214fc4728723072e13a4275837d0e9a109425e814724861b245cc87c917451c8e042916a86fb12dc3a5842685ab0b541f681872aca0db4bea82850682031c0ce81a32a7a59548a082a90e460e5c1be88e590ee1bf21bec8e506fa23b422b900d203616cc1c58ae891db23b422b900d203616cc1c58a6486fb241c4f18ad715a22b6482a861126ee0df2483cbaf11da29242288611203e0b5c52786af204523964728bac91db055ca1748e591ca2b9c225957491cb288422580b502ae42b216ac18706da06740c3836d06c20fb4bea852b249204bc0d1953d228214fc27388e5029e23b41d2889705aa0f6c2c685911cd123b602a95650116085436488eb91ce0c4473448e988a219da471c8e31c1640341fe901091cb0db40c381a322822364ab2811c884314ac25584210a01238e471901f07f63862471c3f9250d22d605280ce87db0db4bea818707da)) (q (ReplayFast.packedGroup 6 0x4e2e6f78d9301ca38422eac6230baa1a62467c0b51366233a5a4c0c113662d22036c11b016a03040364c4982ae217248fc00930691d6e5768d4b18910dde5df80b50eb6001c0cc834f305e247c19b909506ee50dc12a8dbc923f02d448f475b931a2efc551800729a2146c0ab812327162eccb0d875b1751540e22d8544a9a32f0c0ad8bbea72308d4a6852f7866e3c325bac35106f12d260478d1c924302d40388dbd306e353248fc62f01825874aee48bf8db63c74a81415981823802078c62f01822dd470c4007800e2872035c0b51189001e4c68159117e0d3c00380b5023601ac036c1091b4d01aebdc80c0800f056445f8bbd2b9a14cc401876d0ff21f342658339069e1c340b08331065e53f428a9205055a0abc06380a5016a113c46280f100d201b4037807100d62d2448f8921000d2d261428435169200445838ba9046a4edc11381b90376245a4dfd56f08d122fe0cf811b27ed1f0605c91d882b7184422888be82b3263462c89be800f04244bf92f709be05640ad8407000e15e43e0838c98b3042483b49bf823602d428a8c570212059c3bf8841137e3164381830922621c8462a86ab0c224e4462956e3a2d21ddcc2056df89d213ec39a56db8dfe1b643664be9987a30ec9328be8ada349944e2513b82ae2f1482f8b8c94c32fdc9328c58937f454462a97df137e298408d86c92c4644eab60d56526155ae60b3922701ed5ab637d814f21de0b9a29cc0eb0a7159fe172967f002a0762b51c50b130159c6059828b2ce15a8604292dcab7f56fc4c05225a44a2f02a3cc12f28f15a7e2988173246e25eab47c35530895a0e14794929203041c6e291fb27521aac480549ba6ba48141ac949aacff3be49ae966cacf70bac55a56798086496ab39c2eb172159b60ec94d900125eeab32c1a31e1958de74d8b61297158d6217813aac3f1164c305617a32e2a8ab09cee90dfd581ec4a883eabf31104bad55eb8ff25cbaaf3c54f25861bfaaf1d66109c25b5a9c8cea1066e1bfc9c893aaabc312bc97155cd85de2e32ae1c0b302cd4a563899294923b063425d891d06f149862ef9260a52b0584297835d26124a5483255bf852e5992497c6ab0b6224ba9d8c87324c64ec2adec28304f25a04ad255ab924a0ca28bbc51927123db483d4d298e0634a48bb471b8c6e1c0c289861107ce5f3c3e588350e3555e61909575863e558649285008e475154391958b234d555e2ab95eb20f55546acd968120f5052e0cb812b0295108603084ab0a021084b9a5549a65a09e457e553583b20b9a840c03f2ec53e068408f81127954be6b88f5b03fe400aa96d13d0e6554ae0f38f72aa4b549418082eb12d1549658982ef12d551ce1888e94a75f545444d497191ee0c0417f8970a57350145bc46eb8d3a1baa7a9d2b91ea63fce1618ff29e9f365c9d78e669e83370c7a0824d1e9d51c63a58dc8a4df51cca384fb1aa4a3ec2310c621272a46cc022926f2749549615a82b919b5547eac792c70e65388e0048e22a9db53b47b18d57040a3d2aa8cc70d0665375e7de8dd71f2d5456a8a94ed03b6078cc4655159e9608040f48d5703b63cc2a82d4ed1e9608046ab54ed83f607d46b354b99f2e57e47de54b3870a0e1c213813aa963109c96d93bd085152665b881c0a8eb0ce4a8d546f86721cca9cdc123125a1f7c1b990ab31c14536286817a9f771a542ce86989f2b147438486bb0e693e4e496914d24a537f67dd8dff047e3e526ebc23f1c011e1e3c38dd71f2608fc6fe4f939f26375e12682411bad3b361628ecc9ecb4e6c7b2546b88e2609a83ec00f00420472799cef9227a5bd437c4ef5aec254ba773c01500120472765cdaf013e227a75ec10f0a2241f490c4dbba3661be2202c449071610126d7c0291b7636bc77a4dbb80523b9a6d7c23d1d95227e6d7889f1d9609246dd4daf9d7a5a8c6d7474b8e963ccaa29c11b27e53e3601c94eb258e1bfa745c51d252e59b4c5444958a3a125273fc23f1cfe0ae47454f7f821e04244e24e75849a3dfa6d1cda31cf60adc7c64da3858a0ae473a4d9b9b3608fc1238e869b37366c1208da2a7ff59b48d05105847a09047b350cd847a09246ef4f47a7fe3d2a79ec5f90cf64412799cf471ba7374c1278f329ba737041228dd299b7372c11f8f3c9863025c61894129937335464d4c77a8a6336c63b4e959d2a43347384cdb99b6092c15a8cee99b70ad466d5453a8a6331c1268cbaa8a70ad41278ceea85f02142f18226a8531aac8e74e8f9d1e0b0415a8e7e9d1f3a3c73354058036003405d53ff9f0e090c6f753e39faa4f561278deea79f37347a5823f1e7d4f260a493c1806e045a9dfd7130a014ebe11f8e64a7575d0c9cdc2c3058a39c29ccc5850e754e469ac91c2a71b163c9dd5373841a470a9b5d4291af13556059956c9a5734ac125824d1a3d34ae6aa82491a554d3e14280ed01c236329a1c28528fe092c1248e18a67b450428c84710a5246bc044961b07aa4f0c99dd0532e264f8a99ccf2306de3f52764c5a31e252e1e1aa8b869d733b2475c532985f22e4a764c1f103c63b22982c071150540fe22c93cf207d3b0689194d8965738fc1a6836905363b04994930516560034a2e44ff8e1a09bc12a873309fe0ccca2e878580361e12994cec12fc242bc2a995cd23754c9e093810f26513b0677e82b50572) (q (ReplayFast.packedGroup 6 0x413614e91b4a09301546a24f09a0b60aca1afc6e706be543272bce571e1211ec7854f83a526187c8f544a386ba4192209d30906ba12ec97143f186ba058419a435b86b6128c20983f09a0700d4bcc80bc8827104cc2283412e6247cc91886ab125e25a617f88a585d629fa450c0e31c710fc61ad83f10945227613d908104fd0fc6c2283410db611e437c86ab125e1c4c9a886db0dfa1a048c286490c8a1904c2297310a5a4c241f881b3035a229483e889d2d8622821f8c6fd0ba6461409d83631e66068c78683150a3e47541f8800b11b64de24acc01502524e72409c27b2bd209fa251c35b12d2128cc22834124621aac49744a389461c4c9a8863510264f5cc1489571a062562251d8450682128c36d935d05ea1b6c98491f3136b0c2c53f44a38946494a4b4c35b1f0647cc23c811b06c605cc0d093f32a120bfc4b486db230a26d40ab93590d5641fa7c1d1f330523b2618082eb12a523a683a96488ce712fc262895c86b719cc1ad88e91f062e448e786ab1d9261141a0892e9f075424764c413154d340e087935e98830f3486e492f82ae24ba480cf1d120123a614b984506821b6c389874d06ce1ed441186350db61bf42d888e8925f48bc87b907e9203146c35e873091cb156c49748cdb15a3b22209c6db0a5a04acbed97d9243a139c25e83cd25f10d6e339841306c660a40d1847906b643045c84861a35a4d42209c413097e19cc1b185110a6e1ff4411982903460a5c22c886124fe4d4c31a86770b622392430c51108f241248a197c9020244cc1a095be88272f1c339836308f2104c0d1886106b75f248a1810106b644ca430d09d08273e0c1af927f06c61c4c20986db02560b9c8fe91332e2a2334b188479031e42cc15682af10c25c44a6486fb25ba43ac6e2841f084a45aca8b89011882115c1c58d029203031c36d847912021d9c82a486186be44cc15782ad209a1b6c09582e723fa432493f9715119a46a418c90592d5a496cb1292c33146435c2c3827d10c2545a82cc8db0292047482c81b9236d46a6c038cdd25061094a8b4f8382560d8c38986db02c20d74bfe91a9031e2feca0a848d1f060cfc129825905d62ff48b384c117d60bfc58c85e3043d505629696fb097a1094bbc86a6a3fb0d7c09585a9295207640c9806509f2545a860d509154d412625f85110a6e1fdc85591fd02ae41248608b94a3fb3904555509d86c611e492c471da3fa1c72720c10f282919ce720955b1322556c1b19829033a44dcb439095068213ac9a88635213a26543398366aab70d8c23c810b30520674c014e41a89a4274288898f097e14dc40187b91c8212fc8b38994a9a30a5cb9c544d82160d8c0d2847930054e2eb938bfc925f1584329434382ae267c1a1892ea5d71ad45e5524185d62612497c9852316263a339c6110f661ed48b488230c1e24bc3395225868261128dac6230bae1a6289dc7ad2bb934760d2917495cb093475948c5977e2f0457288c51a39421e0cb904c918b2dd44628ae51ffe495c5514fffa3e60a5c5e28ed1868e055c1b38ed10f65231657288c51a3b0bdc5c6497fa0aa0d04063818e918b2b944bf8297177a02d446280c7240a2a8a4bfcae516ea001c0b9815703460a5c5de844d099220b44bf8803020e1db4b138b6698af0d740c7491b84f208d448d4c558212059a629d2412cd52436486955b2bfd2dd65e0898d061a2b925a4c42109792b960038b9c94c30fac30440f183360dd2003ca1d000e03c4b0b45d5978a4ecc5c640f181e204d60ab93c681e303c40038bbd0336151422f8007232e0dda078c007026a2f0c00385d522a22b945308bbf0c2202d4078833706f63c8c1378dbc94c3465c5304ae58baa001c8cb834d28f2066c6298ae518ae11440ab8ffe8bab2dd45a48007232e17525fbd45b04f52ece0968150975318545a84a6183362b945308c569693001c5ba8b490e260d445d490952af613b419b874f2b061b849b088db206a42c47c14ba998aa0bc45fb4b7596ea0d341ba98a70d922efc5e1922523692dd60038b4983362ef2583c84d1243467cba348cf832a45d20c8d51103210dde5518d4b17650636aaf816e826b52345de406d8da6114430887030a264baa003ca1d131a001c1bb806d02c20d3c0cc98df031a49a409a854508be02d41bc942b289a0a844d98d1c80db001c1bb806d249a233ca68875b88be54f2036c377000e01b493480b50eb60a8414f8b488eb70ddc003806d24d22dd41bc834d12421d6a2eacbc322762a8a036c00706ee01b41a6836d0baa117c58391e730be0e9427484292aca05c4aa695990bc2472c9a3821e960f001c1bb85d508be01b41b6834d06a22c1c05a8ba9306e5b049c54be9923e4c025d4cd7908961d6a583c0710eb72fa456845d580da0dac1b6834d06a2001c1bb85d523361d6c2308b07284617845d48699175a18747ddc3db074e19625d4c5e12702421c112475b80da0d443ad8ba900e253425d4c515186630ec568870302ae1272467c0711751175603794d080db01b419b800706ee175422f88cf23ce0e942749437085208ccab295d92a99233e1bb800727a626cc047845f1af2112c5d445d5866e5a2414f813b119e55bc8f3846109d650dc2ea8b61046a626c34a8fbb0cb155be19b93d31366534655192fb1765233e06a833727a60a7c05a88cf08c2) (ReplayFast.packedGroup 6 0x19ca4dcc345068e2ada3e1caef18be5c9c4e6417b86b603d40bd89b90f8538a605a8c4c97d7177c77249b986c626e47148beb20ea411c40187b920fe598c91191a90d5645e283fc34505fe2c0283ad21f20d70bac17f8b1897d74d64355917926ba4d642ef89b9243e0bac0878ee5016a31345f549b99df204ac4dc4e29a43e5a1a550c2451c3126e636f949a92330cec15147c382f603d423c89190256065c90e84ed03165f6422f92691b8a052c9b187c293370a4417449758522489c174491982f625d448c497f80fe518a4bac47906b241d248cc9191c82556a48cc2eb171d1376008802482f703d426e817b12fe54f4218924d0f5a577405b8919240a031c14580f30ece1ddc08791b49233577405b8d5905d6266a00bc13b24221bdc2e986870e6213dc927801712310ba6225924482f703d426e852f06b611e44bf817b0dbe04dc1ac9205302a031c4ba89b908c2479c2ee84e70dee49e493690d905d24b0c2a885870cb21a3a4dcd06b016a043c35a8e2892eb14444eb810f12ea02d40b386b505221de43bd87e30ed22e04241921713720e244de85dd239505ee4bf80f509ba2a8458a93d702f641ae4db8973016a112c1488073021e5ae20bdc6b502f52c569eb8b14a0ab1ad405a8e29b04a059a58acb15136e02d46acc10f189b38a40b34b15a4be05ee288916f105e266c41f87e702f52a864bf835b132d25fe4bf91cf0d561fa649687e90efe63a24bfc10b12fe1aac49687e90efe48524bfc4dd01ea4f5c9ac810b05ea02d40b387790fc62e041858b1492f347f460244dd81ea13741ad8363189a51344c78d1d0fff043c82387f90eee1fdc8c0915f0d5646a490d816722fa25e23a0c74113ad13761ad82eb09ba0d8c68e8b9489bb1374720898e89bb1ffc288810b098a337c26e92ea8fff2f6495587419c82273226ed6490ff21ddc2e2916902ce11fc1ff8d5889030bd4179897481eb0d6c07a897f2a7a120426e87ff0e822a9a26ec48101ea25fc90f810f08f2046c28d85290e1a13745c882f5132113760b086df026e48142108ca50979120607a897f06b62a8483590550a2211e41b1810f052e13748e786ab0902492409786df05c60b9c15688c92e2259b4746821320fd41ae835953ca0ff0b8c17382ad2e222de408e95652c6541ae2888aad02ae54240878b9702d6473c3ba86ab215641fc24d84c1251a2ec422d8bbaa0ab45b41b1819c954303d44bf82eb243e11e408d810f194a146c294870d02c22a8436f813716932d249024aa188f2046c1b18985052e042c74691331d4125fe4bf92df178d25fe4bf835b20aa41ac92c810f05fe21149628a7d0d5644049ad8aa0a4b30bac9628a9ca0d711e41b18aa524b2055c1a3956f125e57cc35591011de22eaa82acbcd258a2ab24bfc97f021e0bac1b1906b031e031c82a5687a5be2f32b38c363068a538454e497fa08e200c3b685112b7e0d8c4bf566b8dbe5f2ab13c6df025e5ab2b0ec45116cd4cfea9f82e4a2970d8c68e8b8e989b265c1b182f51a3a2e5a559d77b08cd1ffe57a81572a1248bc5c88775239e42ac355907f093613040ba8c4708b631323a0c3472a124e74497473f8bc63b949d644ff88622af40ab933f17ea116cb0b448186820d9c3d887b323021ddc2e2921b0e82120226ed53d243e0a5c26e833b1f7a13fc8cc44dd88620a5c28895dd0ffe459c08791b50eea1dec8c087690f9e10d417f80c714fe57fc26f84dd07ca452c25b86d10e7e18d431b842f1565452e37c93ad0d56452c558516782ae0d1c8b356179de22fbaae6c445086a18dcbad8764ab3303046d3557b9de226e2aafc2f512c94bfe1c58ffa909b2bbca848bfe8f130d1c3c440f581ea2f4407a92ff109a0d6c14b8bd92abe2aacab7c347021e1e22aafd2572ab70bac5ca5167ace2577207ad2ff109a0d6c07a8bd322ce44b45535167a4aa0d0497140f58fa24bfc426835b01ea0a5c8b382ff1621459e92b86df119a459c3d984c106ce4eb4846553f897a448cbd940f586b6213497f829701ea543655687b5ae722e5a07ac29724aa479409581970682031c0a8836700d21ed43b4988f01e94bfe1ad92ff282b0c044ca52ffa5fe1f444c893ef8e06459297fc997255713148b34cdf8a22337a3ffc3452bba0d9cb3887b109c21ffa8dad5c32bb943de05992ff2dad337e66f92ab1259233608790f6909b11e41b193ef109a1b7c92491cf0b0204bc961926b05ca068c466484d86b621348da8bd0a80f0bac5fe51b5a36a0d6c4268bcb280e1444adf5407868a2e528dac35b109a0d6c5ec484da36a501c5c8931f2e7621348cf90472c61501e14b973b1c822e3a8dace4123152dce5b984bca3170bac5ff49cb834a3c32339c345236a055c17a918b1395057617a92650ce605729f7c363034a11e408d940695132a241798abaa73b50a45c850ed8df243b437e52e38a221ad4a9f93e8a5532dfc240525383a2087a8fec2f513ad46d617a8962a183258c859c30b151141d636f97c282bb25744b2896302ba254a1adc35b23e641d4a848b92a0eb0d6c83a90c1216546a619d93eea2d70e8421987d3255142ce08790772165415605a983120a944ce19d82a6a1ef1ad48fd50c9a68e3fea860d08715512f3e14b8bcea1670d6c5e450818a9e175cab4507d86ca3fd283ad1f306b61dba82cc3ff02cd)))) (q (q (ReplayFast.packedGroup 6 0x25b23e8c7d1136d26ceb9d89848fa30bd43e88b9092db23ecbe6943b0d82422489182e685e70bcc92b8b1485e726dc4e08bc3016a2adc179899d302a4f5c4b6808f13660a446968d711ace09ac06042f38a2a0d1417984ff12d92ade55b981502364f5c04789b3021234fa55bc2f5171927064db8ab70fa20c044e04ab78602270a4dbd829136e2f14545c19722e526dec14897f8602265a401c77722d244fc923476b8a2e45ba26fc01709be1c343b5812b05d6200c238851d272a0e2447d892f171d23ee0b0852f156d200e175876b177a5d1c401876d0ff21ddc22780b50a1604ac4db476b95162c7226fc16109be14bc00b8363169211c43b588fb02560bac5838f59172a1b7c1ac920531720b8c25e806112fd2c1eba3892f20ee1fe41c4810722d25edc24948fb91f60d8c0d291750602261247dc8fb05ea265247dc4df002e1dac47ccb07263d1dae5a48baf05d623ec5e582eb11f204ac23881610a5e2e3c36f8359240a12f417380c7224643648e786ab0d8220bc844883f08421dac244934d2c4a01a4a198baa975f452c17a898e96932c740958bbd0a1602d422797470ff2200c3bb876d169226de83b8107136e2e325a4d7470fee460498f8bc2963b0d8c0d29175162b0bac5c64aefae8e41dc9e3892f0ff2041c270838922d259dc38f492f816a478cba344df802e24bc26f8aef241614bc238870d02c2147428083e5272a0e2408380b520824c3c0b34aefaffa2f3255bc6df16912a2e905877113735adc31049b786b226da4bfc2e7055a448ca9f91cf0d82422421084892d42053c4bf90dc92e714545c889a717f9137e00b892f12e6113c05a851530525d1c83b87f9020e1ddc3e69169248e137c27084030712124c355871f17b126deb698c50934f02d494396529313131c5d7497989da0554915497588e25a04869492fb0522f12310d20b0d7e1474238852f02c21c3449787350e620cec8688621071d25cec148bcc92bb10a409d4953a52e4352497c70d309123ce35f9230909b131c4c4440f897a019410e415da1a218aa07ac4c10866103a00bc0f511e60d1c0ae80170a224b8cab7884d22cd23ce00b88f305d62aa40ae801724ae2e4a479c017114b0c044c9484d979e1eb45ea415da5be0572250c0b316a1120627691b886b708d4119856b004a1ba4a66417b868e2aa20aec017179103d600b835b17ad005e07a817b02ba12042508529109a055c1a3810f2a1224bc91792e30d561dd48e7921121564e7c20a8121018e2294a9e851b08be04ec00b86d90a36493438687ad0e6257743dd80b3189a23ca452c157245e1dd43e990ab2a125b147788bf320da2fb2426c479109a2294339d53d24921a1c28d971508be04ec799870b0e6e1a34c0a87ad0ce60c64aee80c12aa61d2a452d24d021e0bac05a8c4d1561213623c85d3109a043c25280b5189a4f5c56c484d821e415455d45d3b02a5f0433944a181ea05ec0ae85d3109a12041a390470fee128482387f90eee055c25f851126fa03740b6484d88f20d8c84e86df26ba1f0a3ffc1a326c51f0e33982ad03465f22339cef9025e1b7cb3f45d385fe174c36f91cf26ba1aac8bc8a868ba722941b1935d26b21aac0d19361020e457c1758ab689ff4d749ac86d10d56456a240c15d02f603d41ad84810e1a14442e9924d2a7a146c3d680c12bba02cc339815702da1dd4855905109fe1b7c0979249302a1a1c34691c30e6e1d2c3a0c31306320b8a339cd5915b5174e1b185d30dbe473c8c286ab0ce6055c3a084bf239e1aac91b92388e8354746214673a5be2bba2e9d2df1099120623c84810dbe04bc3398529302a49248e797c10ba60b9497a953e8ce72ab433992c518bd19ce5568e410d6a57c44974481955a055c24093d705d6585a240c4811c822132240d50918090df60ab8b1d17de25d492343438dba1b64abe415d81ea05ec1ad847906c605741be85430342046c1a186df230a120433986ab26b246a437f91c30ba60e541618ec48ce70d1c497448186c6150c0d083430dbe461423c811b09021aac9ac91a90dfe488c8e185d3072a3b1418081b512991206180917912b90d0e23c811b06c6068476493f30ffe0d0a1bec37d0dbe46142408157060255ea240c9790bbe49241bec7c3060254244d3415d81ea05ec1ad815d09020df433989512182144482387f90b8a11fc08591690eee4164718437d86b603d40bd815d09021d0436f895327ae1be4355837d02ae0d1c8aa8f931de226da1bec51112e6258c1be895692e724b43f1883b105e42ca4a9c953068e263cb93830b1671254e4ae830b150d1d061ad80f502f605742408741068e254c4da82ff12e526d6932898492a75c9c17a830b16351d063a082f505e625323a0c9b512a51206240874113724f944cb49b99c822bea240c4810dbe4f5c37c86ab12f2055c5b7957a92f325941858a8a8e832cec18589cc890312043a047c3aabe2af23a0c9a706162c720aec0f5302a0572339d539308e26520aec35b01ea05ec3a086730a6205744dc8a9c8ce70d6c07a817b0ce61d063e1853106021d023e1d81506c6067423c93590d562c543e193d7270625e423c8f1519be565a58ac3652a1926e6a9c9847134919ce07a817b0a2219cc9ac935d0d561b44b38915b162a2dbc17a8aba8ce726e40ae8ab72716267a0aec35b02ba) (q (ReplayFast.packedGroup 6 0xa443b58a88852314545588abb14fe01cc898829126ee2d9a1bbc9b30d7e0c2c28a967109fe2aaa185c49906ee450428c91e706160bac1be449986ee450422f973105d6352c5fa4377a2822ab4185c71326a21a049aa42e98db61c4c8c64293852660548e793d70d560c2c174915502ae491c6a5877b0ed20ddca9e845f165a266c61943779666266c61d42e98616024414991cf0d564f5cc0a8a8515a20a44174876722d220bc3398aea86170a4c9eb98150616055c923877b0ed21264b2a837689332cd44cd8c3c861747cc576429385261cf42ea8aa285272a8c1758d4b17f259545f8409186c6350c2a1809105261b7cc0a86f90d560c2c551429381220d8c6a1854312b60a4c355915517850a4e39e829281230d8c6a18bc509320d8c6a18515244a02444c6449986c6350c551430ba2aa270c1858b32852712644ce935906162c5a090c13505e6137c09087b50a6e1f0435586bf09a645545e886ab22aa1afc36f812f21361ffc149878924a2041c64a83ad0f851ffe35591550a3258043c481072786496cb1291af0d9d134e2698bd30d7e134c0ad8bd88f8714649e1814f235e0f2c04547c182421b7c26f81350a6e04bc84d8519220654cc37d81151eda0f241cc43f7a3020fda33bd1032a66011433b47b5954e056c3da91ce89a714a4a88971509a51ed635f8aaa8f033f4c83d4677a2824a6c37b441ba1120cb42b54121826a137c17985370cee59cca68812108360a5c76898231809106e4798b9482435344090829710861ed2090c1570db66114389874d22820d0414b964b2e6e048484d841b171519de553815b30462aaa2e6d3ad08cd14de26f813505e60d8c6a144df85e6005c26f8bbf1ffe2a8a26fc2f3002e2a8cb3982972e722e3224cc2f52da2270a09ac2f3093204d426f86bf239e482c08385370b9a23cc3e0912f120a14e22e6c6bf26b225a229cd3950706471229bc6bf26b241aa26fc499026a005c17984df0a6e1b7c9ae83630f8514de29b84df06c6068408d91f312da0d1c7868f0f1cc60c4415b8f068a6f137c36f935d05fe2a1226fc363247e137cb3d85372e160bac4e2810705fe1ffc58b45378db649fc9a997592e621904322813b11be44f48c3918f0dee0c448748732826b126417980170cee04d4905810711e614e429b85cd2d5227122e6c50b2416041c4bd87770ff2260229bcaa72416041c29b83630b9a20c43c0922290631afc36f86fb24164e54022930c8a6f20c490596b7272a0e0c022905302721afc28e943b0a1623cc08386df12fa25ec3bb87f90a6e126cb0c946892fb3bcc8de48318602254229cc13511e6482c0838aa5106214e462e87890b9a57d229cc13510622a94479920b020e173429c85cd02ae2decaf88c532d49173628e86bf0dbe1bec7b69715272a0e0c90587150676418c91985cd209d20c64188301138d20c690596b7272a0e0c022905302725c4c35f851d28760d8c0d08aa511e625f49059395008a1afc28e84710e2a20c24bed20b020e25fc3c4830112f925fe18089cc90630e0c19d90632a324e948278257220249e4af98caa826b2ef409a8aa28f830d1c4e2478392f61ddc3fc96a28f0311343e04755a09e46ccb8f4539abea1e2224cc2f3002e0d8c0d185390eaa1e048f984990f0650548a181070a160d8cb4f87770ff214dc24d9469068e2f623c1d1f30a161b7c1b181a32a721e0c09791432d3e041c3bb87f92c925d7c418849b28d20d044bf97f12b0a0bfc597497f91a22ec23c1d53912fd12661798aab05e614e43aa91f306c6068c24c82ff14f912663c19143020e142c8e788d10d5647ec3fc88472c9220c424c8adb211a4aca3c1d1cf0d562eac5d747818eaa0d8c0d19077020e450c4db4755954a47cc5e58b1d239d14e617980170cee1e0c3aa836303461e0429c955b2a722e5a3c0c50b02ae5cc4428984519260d047868edd0f020c441b38f0703d2376a3c1c755280e1e0c896918a8f075cc48354755954a59ec3aa82eb15762c1c55e4755ae6225a233bc2f30f060d8c0d18ab517e619dc285853917225a5cadf46778e261b6c2858539172256fc14b898108b20d043fc87fd0eaa1ddc411863512f619dc08385b1029a054c37d812928ba0b0415b8ebf1dfa5f4c7764bf385e62ad45c796312e712ad61758a9c8f070c0492045398a16055c82887830eee05b485587f70a725ce24adc95b05ea2ad25f7c13b0a5662e25f6c6c12e1d2eaeb6e883f233e2eaa5d7c50b12ca4dc457d4bab8a6625421a2ca9d068a2ab25a4c32b28020cc258ec6ab22aa2f3258ac341012127164bd94690eee126caf549b786c6068426f91f3136e25b4a9c9847138526de08d93f712b5137e18082eb13390bce00b84df05e626dc4dcd20b243e62fc4dc49b7a43e0c044c6496d86022712179c01705e6137a3e8c6ab2c9d1d0e31a874285e70bcc28c921d05e61f44c5f851908e214bc4b6899505ea2e523e8c2f30a3211c44db852f0fa214fc8f3845f162a1b7c09b83591cd52c5628c91e7162a2c74355876b13092c7628c8b1c962b146458a882f0d562c7683d8f6d0dfd2c5641f877d016a315255bd77920b5270628c853f08be479c37a85c70762426a4d9d4ab0dfd1f464db82f3317e1464238852f0fa225b4b39829713651f4617998bf0a3211c429787d112db1b7c09b83592d22) (ReplayFast.packedGroup 6 0x4f41a54a83abba0cf409e810907ee0c24c178aa8917b03c445e80868cef1b7c35f8676938304f42a1497380e201bc58f48bd802e2d0c19d813d02120fdc5e148ad974218dc5cd48a98d7e046a3e8c13d061241121fbc7bf212d0e8e84489c0810f03c43e8808717960e8c07887d1010e2a945a28bcd0e0645940038471021204f419b834f31d622a409b86df316245d49028bcf05ce0b8c1568bb7117a56141fb865508d222b245ec52f2a7e017c25e968902c2437486b846d019600940dc88ad279200f445e85fb050522b674c8e9d1d02199c5e348a9869e63ac17789728c1b0c141778b18874703c43e8808722250d2e5998006810f2bc45f88087115222b457d810915222bcc54180b508a2059c3ba877b0f9e0d2c571845b074a41b4bc88e1086971f4c22880b50a2a005c31b83e728925f3c94884070e0a0e8c30682ef06952a0e0848a82952304249eb8a83816a04f456c8e2900e2001c4db899d1a59021e5f8808715b50efe19b93f8810f145c1df8087134e2a52043c70322ca001c28c8109027a2a0cb0d83371d42414c878965701a2380471c80db01ba35c47de80370536021a541c109027a0cdc5f6807100de2a0c14d837305de0d3454e43bf8e0645940038519027a479c4db899d17f20efc5484bf9827a1c0c8b280070a32479c4ce89b72282117c084829f17f2414c87880d1066e38e4607cbed180f036c7004bf99d1a34fc0738da695b704f454d8adb15eb0cdc18b4adb8a2e2b6c4d38af495b7146409e91e717f22b6a578cbf1155604245f8813d15e2046c36496bf1d6d2bc628b8bf10a320c2460391e715e1301e09e8ad717f301c45fc4af1934e2bc25fcc9b7133a492a5f8c199027a2fc4a29800697e306648b947d181e22fc45c587d1002e2fe460f810905de2f9405a8e2902ce303c3bc877b0fc61da449686ab22024f5c5938c2b052a01bcb0e4bf9971a1c0c8b28bf5802e2e723e8c7d117e7005c5d2471b886e1c6a3e8cb8d0a2e1f444d38bbc8fa31c0c28b8519021204f400b853f23ce10c422f89b7133a02d40b38d2d0efe01c44208c070fa21c7a5f8cbc301e12fb67508ee11ae12f3e37182af24d52f1600b8309185d2f0e00b830917452ebe19e8b67ae7a0c5a078c0f116ce2f0c5d780f116ce2e2a5e1c0f116ce263a5dfc70d06765eac39a8cfd1d42189c30f8143236648d489e4b67abba2efc5b3429188e214a41d985b30522400a5e0c5d51bf52efea468017243e2a7a5dec01717412d9e4a88b47067a2d9a078c0f11689233e097910d234e1b8c35082e2831b1144943818c919b1ad43598c6481e32334078898f1716233c552419186a660242978190976f0a6c680953e9757005c5d140f197562edc1a6833701e12ede92b8b4a97572d1c6d58950919b2eac466898f175f465c5524bab919a2e2e00b8b9e862f0c5c00348cd9716005c54f88cd168d2e3600b8ba6919b49541a08197002e2e245d28ba72696211c466917317392e2e19b8b6712a22dee0cd8f0c96cf06647864b5f9322056c4ca4b4b802e2a7a401c5150d621c0c96a8803108d2d1e00b8986966b1ba48564b338236042c7504b2f83764202596c1bb05052c76a238e94962f13849e34af9816a4dba576c0c301364fec10e4ad1a74a0a0a55ac6372bf12ac6178898495470304549c0b31c012a2680693651c212a1685f8e51029529fe3dd87309477130c35792a8939b589486e471d8c261c743da49c7816a55b24e2d3252785270e3868e011b9a1cac70c82452aea377a4e0cb57066126de77097a6933b1464a1680bd20a623724cdc4392e99263601a8da092ff2f3c5d145998b3218fa3e1c4f50f8510b6a59842c92e30d8c4b8497d848a30c24b6cdd30e9309343a449698dbe3c42458d69b1161223e21c978887e31c4c1f8402b80563e6a354c6d90d511446130888e88ff144423f495b8aea2d7a00bc303002d24be0038a3a920b010494d48f3a6a619043229759027644f2040d6890101237e2ad97be917b5dc48db4843814a6282418c6dd29591ffe25a8b4a8f8713a45a347c18b0e61e21e1c43f07851ed628b88bc8f132a4cb3a80e1313113fe37484fe8ed71a8488645d5a076595a27fc4b70dc64bba1fbd053156e4d2406942e981ba34d2148cf6d2bbd05ee3359002826b4a5cc68401785d6005c148405b8226555200bc05b002e2f0402d84ff02f604d402d82e917aa2aa428b815722aa1aac881810702d60fdc3ba42e980b62294545813482f7016c00b8bc102f6016c452417b80b613fc02d8135243e0ba45e7805b02f60d9c3d98777257e2aa2174c135243e1cf4b10805b15f205ec1748157176e4c1c20a44df8c8608d4530437d8a561ba4b5e413586fa04d402d892f20ee137c1c498d28a6f50b4a2a827c89ff47cc5eb44df8a162bbc5ea44d382c21c4c1ae97f50ee25ad224cc3e730590df602d801717810dde1c283872c690c2e389911c85e73d2c15a8fb285d3016c55442938d86418a148c05b172504d602d8bc882431b6c5f686b905d10246afd860e80b7005c17981350a520484048829308e214648a091e708be26cc14886df302a04bc9248c4105ca1c8c84d8ef90d1a2704173805b0012004c05e832306225414aa4429193661afc355914108be0c2c148915502ae4e847374291861626cc35f86ab228210c428c91e706ee))) (q (ReplayFast.packedGroup 6 0xaac0ab877302d61f9c28a85d3016605b43ba92f10ce654f41fa80b3047603043a343f5802e0fd46a596028ce754f422f867315051f9ec1185d287eb055c00b8c0b18360fd49ce951c82d71dcc0b5823b016603045de8747851e61da0b5c16b0eb61c840ab8017223e2b6a390c0171a9630420b5c23b026a0304059816a87eb055c97883f50eea1354b30471f82022de2202d8250f690aae09980870476005c38f8b470e421dcc8b68197158602cc08781670ef61f3c41187e7158e0a3c0608def0c2a1014aa082ab157e1d1c56047e7802e49347148abe8ee708ec19f876b84762a8a390c01715162a7a38fc08702662d1c390871f22da005c0cb8ac91aaa2b0a390c71f0476005c19f92430d923c2c00b819715922b2ca9d8ac28e3f45cc11d819701661c7c0ac801704763a2c059851908e214a438680d7018205ac56386151c321cac3168f530636434238fc0171592146419f8acb0a2e1c0c40186b10e3e0d0441f877d02ce05b408381550ed64434881869f065d05ae38680d708e2146c294924d2c42270c83d4133810e04cc5e68b8d02d61c760cd83f68cef185c70c43f784760a46059946082d72e34148816b13ae05be19c8b6682d72e3405c81570a2e05ac0038f7f0d6a05bc3bf88412ad505ae11d851902d61aaca99943b252e3d4a148cb8d05220d2e11d833915450a464ea89d70d6205ac3648f7f02363ada0b5c16b0e3a2742099cb8d132e465c5564087810e2d12078c8412f6d021e1fb808701e204cc148834b027a19dc5d78bca8cef021c078813305220d2c88943f7810e03c409982910696055c28b87031c9e20e43bf88410e420cdc1a0957f0c222f1a1a5c3f70cee0cdc1a54677821204f433b8baf066e04f475090f120a614640b980cf1c722ee4b0d9657181d19de19b85190a52042409e81730ee619da3c0ce010e2a35c233bc30917a90fde09e8157255620e4003877f0a32210441786ab28760cdc15c8fda8523021c0788133179a0fdc1488677239e1aac5b780072e362f6233bc677000e2dbc466833d069519de28c8529021204f40b983370cee1dcea3a870d1d42187c271905321e24cf47008d71019e1c5606d8e388cef0c2463243f7821204f414882ef0a86301419e83f68a870c241778c02852304240ab92ab1072001c3ba87790a3242ac3b98123238e4a345d8961b177504ce04380f1171a0a445c581330cee04f40b9854317e519de00b92ab173904ce5e180170cee2e9409e8bc30a32055c727883906821dfc420882f0d5650e4a1d81332f990a4604380f1002e2e341488be102120c5a148c13d052204240b98017062e150c5f24291a9c2393a078cb450e2a0a4407880870fce1e041a688ef066e55fc0ab8bc72ca62f2a477c34d0dbe04bc173833719fa2edc5aa47e785221c540788087179a23bcb9e87e691df055cbf68b8e8fcf001c0878317171d1c565a280f117920a4404387152c72001a38ac291010e03c43c08bc90fce0d3447787150e1a147419b9689025e23c414d8b350022413c83186c3074615ac279823509c609fa478c307161123be5e68bc902ae2f2c358882f219620fa45ec0a728d51f9e5e482f1171d1dae3b591a68f0303c44c7431782ae0fd4978877524350a465c580f1810e03c4aee8291067a523418b833d0e1a146c29484e323310fd61a496f88523577428d8529002e0fd416482910dbe174c0979725239e544435b833b2f5633f491a904e852357741fa8b472bba1eb40ab80170522231488f8ba285230a44aee44e388e21752148c33b0f5a04bc28d80170f02138c1488ba289c7146c6a587e72c36138a3f3c01717351e063d68bbc87eb2e341fa85d322da146c29480170e1a0cec39a86bf257e1dd497888ef11e22f7c0878bbe8ba745b40b9819c87eb45b41fa8b8d0ba61e043d688c48f03055c00b911f245e1e045f145d388e2146c29480170f5a1c3419d85d3117a1f9c9d98bdb150602d4228845b178122f60ab801727422f8a3f3c51b052204a40a1849128ba3c0a2e9c15727422e42271c01717310fd600b96ef135d03c604380f109c60fd42e94781a5e21dd22e9c0f12bba2bd44ca83370ba60d34abf8b5e8ba749940ab85d32ca62e422e9c519053e479c7de89b7133a35c4293c0e71c01138e04380f107ea265a241c12f0dbe4a04be0914524910fd6aee819b25ed05ae8a0845f1a9626f2078c0f1171a0fd45a38bf3025e1b7c0ab8517090646148e786ab105e20fc3be816b020e053cbd385d28907120c0ab8017117a2e72241c6df025e426c28c84710a2e5c54294951102ae352c24195852aba0eb427186ab0d821ae441790890ad620fc1f5877d0a0205ac87381072c59138e28c87808907145c00b89a718290fd60788b8d168e2fcc381851702ae149c00b8a91152a490c36488c5105e34540878835107e138c3be87e702de0fd42414a9582ae005c54a965318512a4600b8a91248620bc41f877d257d2a460ab80170a32450422f8a9115b7352c60b4a958a322a42171c31506360b8a548c51710061ac41a0882f119e20fc08391889507005c6a58bdc81e32e3400b80f1174922f635a9825245d03c60ab801720be2e22043c0f1010e22f45418aa501e2021c45e8a83168a04f419e831715225c6c1a9833d06e60c14184829b166d2a4619e813d16ce215e18488568697) (q (ReplayFast.packedGroup 6 0x40141938afb16be14645b38267268e2cca5b3cb1f1ae23e5c80281df04763d6c140887b0f1a1e74a738093013202f471c80090082583ca154b5fac36274c94a8a6f94de288257dc327200a077c12882551eb63804a0987930fe60ffc7fd8afb1ae2036c71c8b672c3614fc6a283d300be088a57dc3b30436083c1ea90031ee640043348ae8864f40143b98b5f064e146457d82810f7e4d9452692ff14c52bee28c82551c022bec6b88b6781d2400429e8f0c864f40145af8773064e1efc5104b5f84ce42ec599c6c51c011efe58f8d711f2e401414d81df04763d6c140887b0f7e1e34803879d29ce024c04c80bd1c72010420f854a963f40147cb85f303be08ec10d8215041e400c1408f731e9a165c8718e38864f0a6c0ef8251046609547ad8e0128261e343ca8327243a425429f8b1f1ae2036c71c91f12cb2401ca658f72963f0524bd48afba17e1b12193c1df28261e4c3f9878d0f2a15ec3b983271ae20ffc7fd80db1c722bec58dca4d00e2251257dc0e920022bec20f90030cba401a57dd29b008a2bde1608ea0864f077c10d820f20063dcc2cb8afb0cd2197457b9001200e0c9c7128ff51c72238616788e095f728fc4a2830d0b792bde67e8d010cd2197480090071c4a1f0c71c8329009e3fd4167928a8a974004114c3f91ff500163ca879d16d208a41158e39000a152c2fa81cb200e52a47b94af5813638e23edcf730be21f6a578c3b308c9166e8588e2080a7166c02981ca95d7381c7b94769a00238041fe83fb0ed12b96a508e3895b3107c8474abb897212dca9f8f72954703940708aa2955b57cc611829516412a8e8008d71010a11b254cca1b0866286254ac4611523150c8004a8b853a03022ddcce10b752a0eb5d8a4494ff0a5c50b4a6f8caa401c506ccd1144d1efe11d82a904ce09bc0ef8f5b200a21ec32e878d20061e543ce97110f7d112621b8449186926a62349001135210e462549a988d211448004957935201cc4b5494d941a255c039894c941b01bc982454381d60394076854293a7277406a8e39139f032450d49c393c60e2c4f349c182363e0475049bd836e3d6a4d3c38b14a524b61218e0091f7032451c48ef941a030442bc0b71c0120e6a468a1e8fa31ad480447bfaf263dca3bdc46d20011de656c838b15d51dce852846720011dae5218a3f125e28dc308838b0ed34014b148ffa8e8f144c71845439c72458470044a18942283c30b8a7289431854aee4317862e2ea462d447fac7629ba18bc6170c222dda0c6c5170c2202d40c6415d8a2e5902099c1172e2656a2043c0ef0ed6021a078c035265503be0778339010e03c407781330942057400392ab179505762388087026603bc07884a104760d34084813d060a150c36f86f90dfa25a435587690ee6605418b836f042e08447318cb505be46ac244831b063205749074317847611fc8d583170c5e1d1a3b9cb39150e2cec0ab916288ff1b7c37c823b1d1a11fc458938d302a369c3178ae488ff3a5423f8e708ed31b7c37c86b912d21bf4238834d301208ec2979175026e62c40b0836f05ce48d49b9856b018202cc6d387470c1b12248684543810e04cc07780f10942444c09944a18476042409e8543000e046c30686c91d6e1ad4250460d869a1b7c8e786fd12d24b0c74a937305bd128611d84a12b31150e11d8529021204f42388519026a45cc8a0836f0a86414c88d860d0dbe1bf44b487470d0e18ac8d185ff06364aec15a93ce8e8f08ec3a593430e3b0c64a41460d8476414c88d87468a8739c474a8e8d08ff08f418c8e7c886b5a040ae40f181de0ce40784317a7324b2437f40f1886a021c09980ef062e0424177860d17fe2ff438190f701662e440b393590efe03c222bc1eb1e6110d6099808701de215c18bc13d062e1c7421a80070236115c9fb810906de4aac746830505de2aec58d8b6f051e1aac9ac8b9088af06649fb4435862e1c7411d80c101661dca18bcbf1086a001c19c84c502120c242a193e915ee0c5c6004435867208ec09a8bf1027a50f418482ef0a86300455c84050d563d4a077c133010e1f445c5823b067e1c34084813d0a3603bc8b687bf023632940ce813711f503be5e280ef0476270419f40ef84760cfc28d870d021204f400b98b5240a0d640b08137018e5fd41828309179e2c9459a80b302ce1de43bd87e30ed220e45ba847f125a0e2435580ef14fe30a2077c0b3002e0a3c21a95cd01de115c60b80692c1e303241cc1610e1a0d64bfa851b316a14a411d8471026a0304a3588390d8615ac1f589c2919b1df4ae1483982c20d64a1d93bd06691f460438133171608ec19f8109027a1f448b6819d1372046c06098f0905f254c0de4673a15e3a822e9d4db2a7d0fde2a9986e826704cc339808702d602cc043416b8476174a099c08707ee05ac339882f107205ac099808718922f2a41cc195154920be0b5898e8ce72e2c0b5c08702d60aae33982aa8e3b52340b742ab8e3a0aaa401c6151c311f9e30b9728855708ec06080b71c020aac3b9cc8d0a5208ec28c813522e637341b782b51bde37dc9a1831b2d0240da3a3c0b7047604d48b98e011b9a0dbc6f782c326861f0470e4673847602dc2e9c0c106723802155c00702360aaa1fac6150c2e273a155c23b018202dc0878da682db043c75b86b51532274a0b5c133010e) (ReplayFast.packedGroup 6 0xfc04d80bf04b63e5c2f98b671ee636d48038691297a1654234880d081615da5b3c5970b7e1fccbca4b5fa8b211b2572cf5b03f635c255dc65d29752a5632d868d0d0a400c80383bb297529be7ad8d7104863e5ca508714939735c44e589d381ce3ef24e5cf5b049e35c41d980830a62272c80083d3200654bc06d8e391b3a401c32e9426939703a46b849a99f2e025c06e8e390fd6401ca5f87a11022080ca5e495b9f7a3804075900091df162c134951291bb256c0fc87930fe60374404d4bd1c72401c3f5c67d281d1efe0fe85f5294e06da3b9cd9d299238e47b981e7300a1e340db4111812a020c2988111200600ac3c6879d01b638e46ce94a1200e52fc7cb41118d16020c298857f2a163e5c06d84691c72107c8848bb081f306a41bf84c7076a0e2c3f5805101f204423b5cf5b03ea06da382ce011f7a020c29880eb0ef518f606e8e388b3700e402a94570432022a2a5c59d04324972193c65b1ae2020c29880e920021a343429007064e150e2058464864f17c480185951ae20ffc7fd90bb1eb654bc127887b0aee1e3204ac097012a2b947cb42d78a6211b43df41cd8b124c820d5c62d0bfe52e20bfd1f31429020e50f82d7039a020c7de8543200205fc230845f035638047a68035306e38e405e91e504663c34b06898d1ff623744e180c914aa0e2c52341ab81063ef42a1900102fe117c230823b039a02bc06e8f0d1c7214f402a8d451f2e09fc13c81ab012e1a1c33e80392922400c803930b01163fec2b985f5297e165431e921d0292077c105837f0f422024bd38f730eb21c144e192cb1a6d05fe0418fbd0a8640042cd80831f7a150c80081cd19fa34040bf8e01006a60dc05e82331e1a583429e898d03363fec81d88dd0e1a1dac14b8a4d0716298a0bfc0831f7a150c800877301ba38e420c81cd00aa3c3429e80af19fa34040bf85010e1a0c9c0cb95d904663cb413f432781ba38e402a854320023c3429e8089262a46bc19341cd9ae2020c7de81cd1c02152c54a8d71039a38042a580831f7a150c800859b9e1a14f45af454b81063ef454880e11e1a38e429e809b28be595c193d8971ff507360418fbd0233039c6b8408381060734477854b02320c9c8f384ed09d613a493482a3033606641b6979713a6166c1984327a3ce1464926821527ae3d6c1618ef68233152c04181cd0182380447783270d1640144d48119054526a610a8f5b049e2d12193c0c1064d152e6b881cd01823804041854b200a1a2c3dfc0e92001152e6b881cd01823804477808301d2400422f89d302c2152c7cb82471689152e9de8cfd1a02036c7868e390a7a43ec38b8500839b287c041829d0476196c67e8d01039a152c1d991e708c214643df867f0d1209bc1348bad200e400c1ed8e011eb6509c0f38aba8f7f020c2a584612002073414e900516d209541fe8e008a970734041829d1a0638043df8a6f0d16152a3dfc1cd01060a74047854b08be274c82491e48a97340c19341cd810635c40e691e724d21184800854b0ed303a4700454b9ae20954a1b81791141073604181cd0d1609bc193d1410ed107360419005064e3804133847f2a5e1a340e6854a88ff0a744f943279ae2020c14e8a6f01d20944800868d2a5e27ca041c08314d623bc228900108da0c9c4fe87bf07aa0f647fd900308fe09a40fe8f5a88ff29ac4fe900508fe0ffc32e87331c02401caf494c92a563d6a3dfc9fd14d611448008d710f7e09bc1348e011eb654bc06d81e51c7244247b947bf9ae227f4802847f2f5614743df89a91c02099c0fd8f5a9353401405783ff21920a023dfc25104aa54bc70083fb87a61b12193c08314d61144800846d11de0a6c193808513950c9e04188ef0536077c11d89a919fa34046b8832704ae09bc1348f971c023d6c06d83fb1e1a38e47fd81a31cbe0334a1b8b66864f020c477829b14d626a4802847f0e660c9c700825504ce1efa193c3ff1e1a3fec0d181a5210a04ac0a7408381060b5e0608e01016e5772041c32705ae095c0418b7b16be0c9e16b826901062e2c5bb8d71175e0c9c5d44bb1a00e32cc7b94baf9ae23d6ca9781e50afe1d5c7b94ba9926a01c44fc4b8b84ae50dc595cb2b05512dde0478327af160aa216bc083064e0b5c5bb8b7ba86e0aa41b6834f2a06274a5bbcb5f05ad2da65b48f4d006a41b405e979723ca274a5b4d0051c020a041ff8ffb268e52448a042d7864e020c5378e011a0635c480282a905ae50dc595c36d165529be80280af050242ec3624327a00a020c12a82a91c020c9c57d8d7101d2400422d89d3263a29ba57dc3ff1ff60f542e0c3fd20010c9e12a8e0101060aa480281191ae203a480082d70a7a2caa16bd78b28ea2c6c3088a0300e6294208ccb7b011d020e11d81df064e095c13782691f2e38047ad809715f62d7c27584ed0a361464a1b83332b42020c6b8811929fe16240048899200e617c65989d31ee60d640ee41199ff6583c0db8a490f1a539480340838766077c042821b041e020c5d6811920063dcc7fd8ea10aea165c0db803308f61e4c80487f305ae1bb42e04afb9f2e077c67e8d010ee62bec6b883fb1ff64e94b14800922e6036c28c8e3916cf05e40bf83310e1a569a1fdc097036e1e343ce822f01b617d471c83fb200e107c8004afb9f2e025c0ef821b200615d4682802e864f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e69280eb1af1150e2a18d2501ba34ca2a1c0e101ce362a29dc08b22ba023a23fc79d2f250fa6867968c87330ecc1cc43cf81da038471b43c18be6091c871438d8d0a47c456c980d0b4a4c221c0d4a30f1a1e540268f0d02f23fd416781c685a318140e5423184621e5c0f794ca839709549ef41aba21238e488587a10f2207ec43d4111818638e207cc25b224902c602a808a81330f642a540938b5218140ee91f30ca1020e04c8ff480a701641098b7680a316a4302841f02e247cc32c40318396044401888ef00a24004227808280a300c40e58f5b064e380405b80510222020c298803103961a2c23683d51ff60f3c3ed900308d210c41938e01012a0a143058a0f00a618d433a8921104d014e317900700a610bcbbd84e909f603143164053a9421efc7cb40518222020c298803103961a2c23683d51ff61f6c80183271c02025411d82571f2e1dcc3df900680633ef454881ab2006044404980390396162c7de808319f633fc21894911ff615cc5c18e01006202c41d980f90fd6070480381df041619942ca85bf1ee6203440787950f7a52d469b8053071a014416884bf2d664f3207cc0b10766044404994911ff6072c5c18e010356400c2b98fbd010614c411d825d135102c6041853108ca044404980390396162c1c081c104163dcc5c18e0129223fec0d590031f7a33f467d8cff1a0203747868e39083a4c2c09e8149028e3a8425e86d1016e00c45048d53016203e43fb4381810614c423681cb01262e0c700825d1f2e025c11d81ab2006020c298865b0cfa401ca5f87a30f5e150c82e41ab812604440e594eb04ea256c0e58111010614c45bd40939f7a2a447ad8fbd0222072c0418531012638040d583b307b2400c2ba88dc83573d6c04181110396024c7008e9b1f7a14c4c418ffb0ed61c143c7865b0d0e19f43d39003200e03740fc8e3917163e5c7868d3d20fa0a62088c111039606ac1938856822306ac08881cb04d2281a088cd71022240043b481ab064e072a088cd711eb606ac0e583271c0229bc088432784de03020d5cd711f7a149c0d58b83039506ae6b88fbd0a4e3ef46b881cb0106030411d832707662a447ad8fbd0a6206ac801857d00550c9e7de81cb01062a446b8853103560fa480141cb8396401470085c103963804802832707023d6ca4886c48703020c4e98327039638048028afb0a621f6c801843108da196c342900703fa16542f8824f034e15bc0349413284e0ffc3c68793098e3fec3ae87f30a7600ec36786190b7a1fec80487c70d5a0f041c0854c87f70f4c85d4327839638046b887151ae20fec8018207200a272c0e58e0107fe3fec2c88047064e102e11d81c4864f0c9c1d9900507f6400c2b789d3010614c46ce9007157620343f885950cba17c423f8469081618fa23fca0708fe274a193c9d30396380480280830a620c9c23643fb9ae2274c0e58e01200a020c34683fb05ad272e0e58e011ae2274c802808313960c9c16b49cb8396380480289cb0d89152e340854a93a73ef454889d31ae2072c70090051f7a020c29880dd07fe2bec71c8ffb08da119447e945693a7072c4e98e008397072c80280830a6203041338f5b0af215dc2fbcaf515d515e606082671eb609547cb823b0a6235c4227900115ca21ec3c6879d0af2531471c4579818208ec1338f5b10f61e4c3f9878d0f3a1e542bd82551f2e517c6ce8ffb200e2a54bc9846d1ee60ecc8848abb2005072e0e580351f7a40140418531018202f404f827b0af2166454841cb9f7a35c40e5803f017f02f404d80be83973d6c060827b013e02f401e8af6817f038471c409986463f6a000c5750b2e2ba4406880f0f2a1e3c0e580012065000ea5f80032065024e7ad8fbd006a182c057853108622dec80181f90132446405f8f972972024c5c590070cfa4cbc236862f22ae0ecc2fb40998a622dec80181f90862182c057823b04c63e5c5c590070cfa503c2368e3907660f5404c85f79ff641bc019878d0a0a4f343ce87f9045e1f342fb840697172dec801857503f22e2c1d983d5297a3fec407878f20dd2e2e5bd90030cca07e4232988308163fec82e964720dd2dee34391d2901303846b847eb8cfa4cba2bec57503ee1e4c3f980e110110fa67ad85751ae23ef40fb846d0cfa401c0e68ffb2efe52f4407878f036e038411d94b926fe38e20d5cf5b1f7a15fc34383e9047606aa1f4c9051ff615f4298868708da0ecc21881f70c1602bca5180330f1a14149e6879d0ff203843e68e39080e1fac1f49007297e2d847cb4af58fb607f48014aeb806a424c7cb82450af617cc3ed900315d60ecc1ea8ffb0ee606dc80387930fe62aea575c7db200600d48498f9708da1a14803859515d6552c0458e3900b2438c7b94aeb806a424c7cb820f053a3dcc05f90e315e91f6e34691d28b33077c01a962f1f2e16642cdc203200516662f983d916ee11b4232954b00b2196c340840b1c723dcc8038931314a16622bcc531005a15de2279000805b3ef401a900529223fec2bc962f1f2e63542cd83b307b215dc8018e390cd624c401687a11ee620442df85931b31166e01a962f1f2e3ef4802846d08ca102c2cd8e390fb624c480186910f42191c3ac8d9915d51f6e32d821916ee1a0402c87db200d2dde01a8ccc96d3153c0ec4577a00a400c2b78fbd0cd6) (ReplayFast.packedGroup 6 0x1974334900720020e3471c804f1eb6085406d8d70809f013c2cb81df2836504a0e3c29b018238041508857169906a67b9859705360a840ef81a90cba19a480390010182380412383c11c7260348f8835f06ae3fd41678b4083530a6c1508b4d048e0562041c02d00020a6c7b9900503be085c10d8f5b1ae215ec0d48f9701823804127941301b61e3471c879525b6401c46a90fd059a020a0d4c57b048a06a41c08e38805b3dcc802800103be071c801859711823ef4335802d1c02093406e8e390062005c7868e5f10ca3fd2016c1c7200640144608fbd0cd63dcc00081df139629ac0168699200208b445c90051f7a19ac2b78f9731aa17cc2238b6694d7071c460821f0001272e0e388c1044a000229dd0051f7a19ac018801731aa14ea460ca6b038e00c400b90050002230410a803521263d6c7cb8245163e2d0a460c9cb1ae2400c7b981df1eb6230432e8669200e40041688d9d1f2e06a471c48c1951602620e3d00511823ef4574866d200219848038001038e178c2ef8aa3043235c457593eb1c712bae0708fbc95d300040e385df0131071e0188017200a00044608fbd038e38041268b43050618f610c8118838f23047de90050002071c32d86610cda401c8008aa3043218f46b84aa38b3a3ef40188017200a00047ad824b168609ec56c8e391e1a2a8c0d241c78062005c7b98aeb043235c40268ae9185222e47de8031002e077cc6a82990f521d6417881c695d308646b881df11723ef40188017200a63542f58ae895d740147b98fbd13fe38e4018801703be3d6c1258b4304f64584548c24b0062005c2f5900701da40040f2c68103c927fe0ef89ff1eb6086440449ff8062005c125857b05321ea43c894a3036e35c447e8ffa91833dcc0188017200a00040ef821704363d6c6b888c11c02093ca098b430f1a0a74140879501b638e4074900103ca401c87e8ff51cbe3c32460c8c10cb627fc7cb8255054d27fe0008f7313fe401410b8f5b0af6086c6b881df048a0e024ffc2171eb6086c6b8900503be38e40d489d31f2d06a612281a89183000410d9005151615e411647bd8f7a3eda42bc0b31441206e13393fa84530ecc23641e58b3a2b620d4d8050f1a21ea058cdb101b6389a04ccbbd144100060f290051ee63ef40588099200606a400080390452206c70080dd13fd206e7de900303da2bf405890050cd606a4000856f005a096c8008f9710ae17cc1d98b66845307947b980b10132400c0d48fbd200a000401c823b31aa09340e08b5d1c0100067de81ed200a19ac01880171eb6092c57e828300020a641d987a92a961d647038e3883533ef40f685971ae208a440d852703da2bf402690050cd623042b78597035200fc12d958b1f2e1ccc80485f32f2a2cf4b65988490373ef4802823b31aa09343b0ce0116ba321a114d0051f7a19ac548409983ca3dcc0588fbd200a07a43b08d7104522c2c33686612002026480342298ec235c48028fbd152a07a457e8283045240041ec8d028453215c1eb82288ec302c40188fbd200a03b48008017152a07a42f590070c7b0384a078e388bd719841f440b19f7a401432d85eb0dda02c480186990d22165c2b781ed0ec216f471c880d0f2a1e7431e8afb1c4a00b47cb989d1c0118f640d8d7081633ef48028031002e177454a81e915fa18f46b88af50d0240045758283007203940588e3895d740047de8857aa96039471c463d83d22baa2f5c65b1f7a40142f590030d321a440f6885715f600b4700824d15fa09fc712863c95f73ef40f690050062005c7ad824b15fa09ec7128e3915ef433c70348578cb617ac80185971f7a07b45488d710a4e3ef480181ed200a15bc2cb86990cb62bdc1d985bf11721fcc7cb98d510ad2bde7de80e116be38e2548cd71200a15bc7de8f5b049600ac57e8793050603843f98e390b7e517cbbf45eb9f7a4014018801715222bac6b88af50d024004802859d0bd608a257ad0051f7a2a5457e865b0062005c34a900707b25e9471c80b12a9600e41414aeb952a196c1f48ae9a00e1a04572c0ed20012a5611d824d0496380466b8f5a952307a47de4a7f8072562a29dd0cf10350f4637a83d10a7529be11d80ba83cb0794535ce01016a00c24ffce3900aa2bec04541bf837e06f42a88b708aef119434741e58aee079412a82a491c32c8c00b89fe845b308c00b8a6a83cb15dc0578285006240147b98f970be60a941338f5b165608b406381e51612142c8f6949283cb07948b0422d9ee63fd4133823b1c7208b43d087592fd623822bbc57713a7095406045778aee272e13380c08aef15dc14f90051f2e3d6c1228f1a8aef00c47b98f5b002e2c0c5cf81e720061a342bb49a9973e256e00b8a1e9243018c7ab48dd8e9a441a42bc5f32f29070e2c8804703860a740e247db8fb6215c0f18f54877b23747fc83bd1ad523761db83b91add215e0f887da904f23dc4b88305135d203e2cb85750b7a509401747db9ee207f479547c78c0a4c8a3dfc5970b791ef60718e2e8f5f051c25e47a394fe28823b9c6b90df11ab6b1e8a168a971ab42a5476b8ab660423aed6d505122c0a3a6c52f30a91c1695b81928d8b47cc41246ad81da039c6fd43cf879e35b40728d328c33087c2d4956881e303c411345c1807231aa2bec9cf13b915ce25684f70e9915369a383d32281)) (q (ReplayFast.packedGroup 6 0x3ef401880170d22575c54a8e391686096c06e8e00800b000c0008005009e014c08c85a900a255dc890405180a20a0c16793d28233014c02781df1eb640140028fbd000600c400090070232400c34881a916b202bc2ca85f10cc2092c2bd80170532205c5e387a90f4a145c3c888110fe221ec0db8abb0c7e131c3e241a9800a00040018f5b200a3ef4125804f00a6401c33081190d222d3208ccfbd04260dec1b98d710127038411c8e3880a7013c7ad9005000a3ef412580030062005c0008b430506014c2d480512242024c0d48059005901467de81f70d32014471c940d1011014e0028031002e40147de90070cc22e8480280051f7a401c330804f03be3d6c1258031002e000434882131ae2206443d404f9eb640140028fbd0496000408c8afd0506013c7de8053200e1984585404f9f7a014c02741199eb607d47de40bf87b2023a029c5a9295238e4a6c8808809f1a4434a95d700a600b64048e38800b3d6c0018001000a013c2d4802d05360a843629120805b4014001804f05a2380400085a9041e35c4016912103521c52027c04f000208448019005200e19741078d7103be000c0188017005a308c4e98e01049e509c1d982d6805b00c400b829d0182020c5a140058002000c00294c929520b443c040059eb640148038005017e00b4801865d16160a7c57e80c1010500b60008003200a340467e9109121253cc71c8d71005a04642a881cb180d00b614f802d15fa020e1278e00800b00c400b80bf1605000e8028d0119fa0004001865b000a020c7de866b200608342cc4083800a000c32d8f97200a340467e8001041206ac80385a9299252a46b8859903b238e48018083040e2bf41338c068357082432d8d0119fa19742cc9002800b000c32d8f970062005c80280011eb609140028fbd04f619b433586611686400480190070356084c1b98d7115d638e48728355301906ae0fa8afc800b000c32d900500020014108820f200635c432e8669200e40040d5829b0182380406d8e39083e356a0d5cf5b000200141078f97200a0914018801716860a042bc8b9e800b3e5c8028f5b048a000405f8afd050200141c69006800b000c7cb9005000a000205fcf5b07020002002c2450cba197c801900100a606ac6b84003800202fc00280030412082c100cfbd1ae20dec1b98aeb1c720d5c2934003800a077c05f90051f2e00c400b80011eb609142bd804f1f7a000c8038201044e01641b9834d25410806018821306f60dcc6b88aeb1c7202d41ab8e0080070a643d487a50f221e7400141f784261a045728d70809f00c414d919a800b013c7cb8fbd31aa00c400b81f72006080414c80050f4908061018fbc83ef00040fb82011a0233f42cc4201809e63547de81f71f2e00c400b90050002170413f820104fe1a4434a85a300a635c486c8aeb1c71170680290b51ff60ffc0ac40838476091c7118e00809f000480280bf03ee013c5858d0119fa166480182071ae233dc04194d88b3316141e7c11929e5013e14f90b5009e2cca0fbd0051f2e00047ad8245079e3ef413d8afd03ee07e46b890ef20050f3e05f8f971eb640141228001079e0e0458543cf853e2bf41c0c1fb03fa170205fc031002e000405f8381041208341058fbd31aa35c45a18aeb04fe38e41e78db515c90f3e3488098870302fc8028f970062005c0008f5b048a2d0c140827b041e0a742bc8c22817f3e5c0188017200a00041c083cf1f7a63545a1827f017e0806a548e3912621e743d2829901c203946b88599200102fe1c083cf0062005cc6a8b4304fe00c400b8fbd000202fc59182030402170680194d71ae102fe01f8fbd00021a4434a8053017e35c229dc0e320010f3e1c080312332099c1514381a00a3e5c018801700023d6c1228b4305020e041c6c5a9123e07621c0c031002e3e5c8028f5b048a2d0c13d8281055200c400b90050002247ca6a90030d1e07f42fb857916410d7e34e957086af017c0c395c8859f0d344124239830e5c5a116c3cf0f7a357a0e3c20d07b200e4ab941a9a3e605c2058c0b11a8d05ee77393668233168ca6a80651241030e2a7855129de0762041c03900b21704bce808a809f206c643801316d100b61088e2329a9000600081df006240147b98017005a013c7de808301863804126817b200619ac57b8e39108604620bdcfbd1c02077c06e8e390c7a40147de8e01049a00c400b8f5b0506504c96d878f200e1e9c330829881873dcc06188b9043d030e04f8fbd200a030c32d86610cda401c800859d15b238e47de80e1281635c2088c23b0471030e7de81df13fe38e445c8f5b1522210c6b84083809e3ef40188017200a00040ef8f9731aa17cc0418e01291225f43ce8f5b01ce1e946b88299043205ea041c04f31aa3ef401880171ee6401400081df0106400c335853b15ee35c47a68e388107013c041827b1ee63ef4c6a802d0062005c802800103be08646b8837315d617ac1a78e39200e47c45724083809e63547de8031002e3dcc802800103be020c801866b0a762bdc0888d708107013cc6a8fbd1ee6401400080830cda40044828ffb01862bb471c40c3b1aa3e5c0ef8aeb300a35c43c682191379020e018801703be0a644ff87a91c721e44061809b1ae221ec9fd8f5a809f00b47b9900500020a6c041900303523e5c0608e01038e) (q (ReplayFast.packedGroup 6 0x490c0438a43125e14345bf81f2864f0c0c40b853101de290c19383070e8d215ec2687dc9087005c2e089ea8823005c20884d88f031e044f5482181925c6240cc4a11031206e1c58071168602dc40d92d726ca35da40dc071071634b485f8e0a8f3f28fc3cf8a38902f205c40d853101de290240dc8170612261a40cc62f2c09205e18188a490130c244a447f1802e1f161818a228f7b1b7c3dcc12f05c9104652e84110a451ea600b96f08ddf29dc00b8c2c8a4730ac00b8a7289b32b2c00b89ee878746541e144d18a6203ba21fc3a1087e148c268812301920f0c84186ef09b11e9e5418a3e8f3f0f9c31b890c8f3714a423881350ada1d2a3cbc33b2bb91e3e15395b28b83005c09e8a270f02170404888468f03005c20689e4812311440484579852e15e41b34769852e005c52f845101220d1c73647618d6a44c23a3c08513ed1c56561801713cd1bde55f801713c51b1618486c48be3284406085f12b611b1617889a48d1f5bc482246538612252a31ec8ad174d18b607380ed1c0517de7778db301ce352221ac471086917c61478a108bd7005c1758a308b370bd450a4091a2d202442cd454b802e20d442091810f724c7c2a589de8b83005c98f8a1524ae24e22cdc0170a86183c35a8a688af3005cb4a40918c2245a4048857888030f9c2004599871215e2200d263080115e63e691692c8515b619095608a970d1c1b345438c221d1a29dc8210cf1149e00b8a208a1f065c9a043e985620cd2193c087125e0c9c1788107029e04bc51443cf9a5635921c2c50d1d750e0e7df8de501d235821aac01713b90c9e26186af0a1e4aa2118c017144d081607280eb1a3508060748d8883e718e451b41eb802e288a0c4c017144905c61a389dc82b3005c50a4095802e27ca028c017143100c60188d9101d2390a018c0e301b6383a000c051000200c4193919880a301447de804f1ae200c400b809520060814581409580a200042bf809519fa34041e740959ae23ef47b981eb009e00c400b8b0300a33ef46b880310002077c2a580e701da3804800809b28be11b406080bd1ff60ecc11d8275007a3d6c750810f0065013e6b88001009e014404a868b05420a7c800817115fa2284a5085431f2e3d6c121815882e3014400080950d12400c1038d70812b01440278d71000205c40f98f97031252a48848543200e400c7ad85f5054a08ec137802b1c021e3404a889483e7095c061950a82e301440278d710062000414d82110412400c7ad818929423e5c0b89007018217d470080950166529c0154171800205c429383552e5506262cd80518402013e6b880011ee6013c028867f0d161a2480390012006038c0f94051809e196c7b98d710062005c7de81eb00a2401c1f4823b01ce0562028cd71009e3ef4000867d15c9013e7b98d710002013c0288189200608c4803853b03e738e4a508f9703e60c9c70041f383e600c42cc8000846335c42cd8d9d200207cc585845916110626028804f1ae23dcc000857929423e5c0c490070bea0e0c700809504610e0e1938000831300042bf8d71222a15b479e81ef083e0e141c1818911663b522cdcd710a7638e22bcce3900a214ec6b8456d8b3a292229dc001064e301a028c04f1ee635c4018801700023ef40f5853b200e5a3407687970f3640043c787f30af2400c33283e900a215b42c4977f297915e67de81eb0af1014611d80c100a2000229dc54b1ae23ef4a078ae4838f08ec66240519bae071c74d404f9ee635c4018800103be013c29d94a105363e5c0289007018238042ccc09501662162028c04f0a76000414d8051301a47c420f978d2ab2292229dcd711f7a14ec572457b84764cba29dc04f1ee635c41128fbd03be000429d90072d1a1e5c3c78579800211b41e98ffb01ce38045b080c11f2e09d48378f5a8a7717e420f9322809f35c471c804f0a7501468008d7101821da2027c54b0536000402780510c5d013e2a5829b009e000414d879f0b16088a027c0010afe013c2bf879e8a9738e45758d708a8708241dec26926ad0d562fc85a90ca20d540b842cf877a0b3a293c5f9222111262a785590c610eeeb578b9e871b30a400b8a70870f30dc61f843318950e162fc859d21d2194c21283dc8703043c0868938865314b41944357a27a36ea167cffd1ada0eec7fb4239889a112208cc23902320b3a16bc6b90ded0b461c2838712b908e611c8d8a859f38bc06f8fb6818b17fc06242399bc603946fd41f7802646420e3c25d035717fca4c41a98bbe21c208cc0eb01ba38da07cccbd19ba092463e40c58e1a4aba049cd9f1bf211ec6ff40538a96357c6f180e91f6d01464df804f09d213ec062404f8c5a17f44df402d8b0e4fd2002d8811b61000e3138f8280030004001800521723ef4016820b1ae2013c07c8526809f0014000802d000642e47de820b1ae2013c1bd809306e5013e0028001005a08348019005000642e43488fbd0cd62ef4018402d8002000c00290b9009e00b49fc8c92805b0004002800321723ef480290070cc200b458580010006001485c8fbd00a238e4aeb859a80a30014001800100a2096c70090b901ba3ef2028d0b91f7a248c71c80dd0ec100b685c8fbd0d221a54aeb81c70059013e85c8fbd009e16a4a548d9901f2150a027d0b91f7a00c400b9005200e19845d090052172) (ReplayFast.packedGroup 6 0x24419c813d087e0d8c19b80c10c5e19dc08f457981220ce40f982ef060a28ccc2e8a02898b0cdc5a844a9816e38221f9c4d101220cdc2bc83f3012207cc0cc9173000e60bc060862f094217048df838b02fa4042092c52508de2524b378a5114662974262812500e21b5c254462188fa2ea4039893e87e718841f9476191462512310c091069e066471f43f387e602422e0ca510cee28222bcc1f30122066484a84ed30660d3c48e456da706482437f43f3b05e066493483f28a974814784409189a20242208d2092c521a621f9c62f073f1284791428f851e196c05b95b318f64344bda413f89820e12048c39f148a02441758a3481230e7c04881f307e6608c534813f14ea54f492491cf0dbe04bc355872b067610c429480c12bba02dc30a8c851e420f3452943f3873e2914180894a876b041c905968a873f0ed409f81f3012254f41f99823067624bc2868a3f0182577405b86150f3e386422d9629073e28da1f9c13f076a07cc048916d127a067443e887f2a7a0cec20886212bba116c497850d0f3d0ed6048813f06760304aee80b703ff0a2cc3b413f83e60244a9e845f076a291452f813f1296487c0ff89f0876b04fc0f980912a7a117c926916d076a24f44008a3714720fcc9cb892f0faa17148a682c51701129606492a70eca12921dac1f3012204fc2b683b50a950fce35f89b2876b487ca9e845f249a10c428d870d06760304aee80b7051637bc345868d0e6238649248e150d7e4e0cb388e0b06ce270c1c583f3076a1ec452a87d32b3915b68b6819d0a9654f422f851b0a520cec4dc8161018257744a180b707163234705856d268e205a2a5d24d1431129605b96ea827f07cc048916d027a0674926813f082328dc09e833b1372206c497413f83e602448b6813d027e0672206c0b71a5904fe09e953d08be146c294833b1372058408d80c12bba02dc1458c8d1bde369c2b6881728ee04fc69641ff887203249eb876c812307fc3ec840d0822291453d894b14ea0a5c25289f101221ecc2bc44a594f629d430897d9243a116c28c8a5314d22a141c590111f8209b43174411881a07fc3ec81f3144a104450b8a2108a20a5c2a18611107a152c41193352491104628981f30a521044bec925523ca04ac90e8341083a139c28c84bd0da24acc42391690a8644c435a8a62882324f44a28451052e150c3088835107a4604411931f0cf2499c49d440d944e07fc3ec81f3082212942068a3f0f4e28e44f085432fba20d2206c4a503e61f640ff84110e06144c2e084310f020d1c3b0840d01924a9c9658835273a44c22e0c7d903fe07cc208878b094a450442185c10ec31da452c45c1868e144c21c840d254e298c41a8760894b07cc3ec81ff082205cc252893d147e28e4400812b08a244d42a144a582e607cc3ec81ff08221e2c90e85190b82495c53184a517211e2e4a0840d128910465218a731292297420882970c6e49548f28341018e551c48786d70b62492451941ff942e07cc3c5845f22821f7453493d714a6269c225900d27064d1c90490bf26b23d8480d8d7903fe28123eec1f30f16117c29f84e72282600451287d90fba06749eb8853068e2864225900b06220d8429486df025e605499f47dd88be20aa3c5ca250a261f640f9884b1296297c21c83e710ae27c4064882108c21db652993970fba1e2c3b6969327a228d4c0a8a049043297c41089f090af5f648f2921d08c2031c28c8a53259e29a43ea89a709821ad4972484b944a144c0f9884b27ae2a644ee834710ae26cc3559131106a4a9c50d4857868e28641938a550703144c1c0485393c61c544e1844b0d6a40349c1902290971f6449c91e5025648740cb85191b8a0532415d7d912710ba61748d2c902f02dc1458f471b9a377c3458aa08cef02dc33b47d98602285a3bcd173027a49a4c0a808f0ef201bc6a6477994064fbc4fd475fb05a1d7c898447d827a01bc5d4443fa7ae07ca1c0c38b09821ad45bf847c83e713440f9838122e60ce40cc9537087e29dc4f68337128e45040608a11026a02dc3bc846108be293c4db8a5b00e2214c1608d1e887f07cc19b843e80db279403689f0887f07cc1c0917301821f6419c81990a324504a9b881708c2117c21f8617016e3864b4087c120f510fe49b89db141610fc50448178182129c05b8809861224da3ecc3392a6e20221c0c4d107011de638c84a68d5f398cc438f2687030e0451144cdad7e1de49c98ae2870307cc1c0819b000e5234a0c438183e60ce426881f3000e0e043648a7b0d5e046c4a5968b1d6d0e060f980070a1a20241c08a3a894f18bc2508e1883e707cc5d181f303d50c9e1d093972c221f64253884b256507ce18181f30a62021c52241f38606205c0f983270999059e05a87750f96059cb04982a864f14c4043953d0a3614a4386833b1ea2035c5a180b7105628fc30a8e190e564cbc9d383271c3520ae19d8b43016e3a2c294851b0e1a3d448b688012a7a10c49269621146e4e9c51c88fb0e564e5c9a18856899b07cc18184cc8e8f55b438a44cd8a62021c49786b3067624bc5a180c1016e38743958e190c2a28fc9269385146d07ce181881703e645048b986d30a62021c52188010e06144c3589131106a1f4c8c092e7064e28dc2669397105628e42d9845f147d0c9e230845b0f4d07ce18183270a62)))) (q (q (ReplayFast.packedGroup 6 0x421c04841ff823e005c04885150702350c0ff8b7513561c5458a984483ff047c1c08d4303fe024400b839f23e648c43558987002e2dbc1778aae873f005c56489af1b062dbc1a0924323f241121c0c11f002e0244389911d0d1e60a404841ff81221bb41c081ff16e90e0608f96390122047c00b86ed0702255435987e887031c4c00b911d0d1d04d6048838122a20e0411d80912caa047c1d09583026a0f3c1e1819b0a8a0e7c33e87e687871c4c94e83c3000e264c200cb6f05de4ff21e7c3cf07e754dc4e38006879f055c05c83c31d7a001a1e1d5830c82453c2568713047614a41e141358702024408f83a12b0618d498e9655026a2b841e795370336001c934810f26be2b5a1e7c09107024c741d081350e264a7455c82ef12c10e8619c8380826b047c05c809107024c7411d9655229e0d44ac184ad079e04d4a9b819b000e1b24b5f92690a8a030426184310cfa133430b8e16826b190405c8713263a08ecb2a813b0a522154979956d000e450428c81351a822674b40868507410f3e3208713047614a409e83cf027a02e498e823b08f2042c36496bf023603046d243cf800e0f0e8a08519026a35044ce86850cfa0e86957874a8703047c04887130476595409d833f01720e0436d98452a7a4d4c8f0935d2ba60c4c0608685035a1d744b68dea8703047c00b8ba3023e024411d833f0a364a5405c83a102ae49343899655002e14a41e18ebd0702030439094e301aa11c49d38e8b0e5636146c782452af2361a1e1d1f3027a1ea21d0c51b252a4934b2a801715822b2455f94e309321d1c3e98166873f352c627438d802e2b6a1c2c7210e290e064d581ff8a324a546a1417f8a261002092c2ef1265047e0488125023e07fc0bf428f86d6151434086fc83ff0cdc8a88a1082ff05fc1758a1682ff05fc0484155867a577208fc11f024a0cdcaee4125812207fc0aa812504765f7cc539151094229c42f8836f1e4507fe11d833f0122146ca9e8155024a03043898529016e07fc3d182a7070228fc52086db308a0c541474381816e31ec048823b086247cc19f851b0e2614a4b2d83811bca0c54188885f0a0237841c295b30e5633149f395c521a237b42b5858b057a37021c2c38d14b2105c9a841ff8a364a5411d80c113c227b44f5828b0db64d4430a8901054e4cbc6f5415582aa049411d80c1012208ecbef881882ab02448f9815503e70bc45144155816e08ec09280c103fd0496092809102aa45445114155812247cc0929655027608ec19f851b252a54f4218815503e60e04520887d23c10e06b2d84a483e7595409d8a5b110a47820aad655027621b48f089ec824b024408f958306a247cc09285450d0a0de2092c19b1d25047e1818a16812313440488a26819345ac3e5409189a2047c1f981f301220e148b9909522da001c28180c9024a05541c089e3127e293424186111a5228aa0aac125019202441c2917322da047c4a4966f2d920cdc060862f2bba12842544125819202440f9838522e6001c2a28431023e0fccc00812513ba05541c5839f0fc21aac8a687df0fca1f4c3e7939730a211f21cfc3cf1281055608f8a18824b6004237916d0a4a29444a489ef14ba13048c983a1272e28ccb8687d681930324048838502a9032604881f3070a45cc003811f30020e7c0918125019210fc523412583e6024408f838522e6001cc00813d22da1de4092439f81220fcc08f838522e6001cc0089e313ca01c42be80f4870b047c048819b06720dbc1cf8385127e0f0c4a286110702103400343c381220e140cd839f023e24fc1f98933079e2504b1083c2879f4e5c3ea87cd10e60cdc49b43c38122066c1c2811f127e0e7c1c08006870b0e7c048836f0672066c08f8385078618441e7840d936e267419b862f094e3f540738d7c879f4fbc00343c3870a0e7c048836f0672066c08f83f313d62c6c09191c9000e26dc4ce83370c5e12845078135079d0e161cf80910336047c0f98385024603241e19141136e267422f8a4700e2103423ec33714150f0e00383c3087f01c48e443c391062204523845f2392498423e40c98246144c38185250872032424e843f09b6131426783c307421b4496c44c5866e282221fc0b70c2e144c381843922fe12721c2c09106de066c08f83f303e621bc43689e300e2112c1c289e508be450420892611386023c6ba438583e602441f9811f13c601c41b7819b070a26dc4ce8337081a276a1c2c9e3099e01c400389c30ada046c08680f5070a0374741439f81220ce4512411f89a2047c1f981f3073e1c6438184c50a8a45cca818431087e150c41a9181311225044f291cd090628b221fc1f322e6540c2a2843f07e625144f58a592f5e607406488db01a210fc0488337314e0304250863b2bb913161cf8703023e10fc048819b128a11442a18611106a62244a0845b314e407a1cfc11f087e0fcc048839f0a8a42548b695030862140c4f78a7314ba0f9c064863728121f543e695ff09890e7e048819b0672252208fc4d1012210fc08f8155a2da0cdcc53839e823f07cc21f811f2c36617c2e0845b0af2055422892748b8300b444c415583e604f421f876130ba3ee208fc5790e06144c048836f087e047c0aa871b066e629c06095b31415055628c843f01220fcc4f58a59093a0cdcc53815501821e6c507411f8af2) (q (ReplayFast.packedGroup 6 0x1c4c0b0801707860e34285815b0a3a0a4c5a180b30a6a30a41788b910842545a29ac4592d050a4e38981610a5e51ac28e847106761084c0384bd0c0e1b94370829287cb0e343ae8017118a0f9491e8c2887cb005c3ae8459071a231425f850b0a6a1fe42e287c2871b0e343ae801707ca60a448a89130f62471496f8c2087cb1e7c23881610a5e056c28e870d07ca14023cfc7a70eba5ff43cf47a7871a1e9a201cbeb27590e363e481610a5e0e34386946b07cb0f9428e850b2e8e113c05a87f90f9a100c1c498db091d1f263ae801725be2e723e1d21917451ece9d68beb26b11ec63ae8017071a2e9a3d4c50b15dd0e363ae8017071a1ea45838ba48f531d745fa438d8eba11e43cf40cb825614bc90286df06b2016c06680cb05ce00941c6811530351e9e3ae8b8c82b71d7404c875d002e056c5d2479f802e2e747208ba48f3723cc918479797ee0a0a3c7d47d1e0d1e2e78382cd1db91e061e88eb88ef319747e3475da32e01ae00b806b0ef21d74298806b1a391de65a3806b98b201aa3b8c6e122191dbe00883a285271dc428e904f052615aa353c05f21b25354af3464fa6b2177c15095690b1e07147c6800903ba548a262c1bb0ad5108e0378295207d10661199310880f0cdc1b9416f8dbe632c898406b80d605ba1c8cab70d4d01ae8f9806b02df05bc558899280d7265c1a781610ede0ce4386833102de14bc4c9882d0ff2171490c80070a3a51ac9de9859132211643b7852f02c20d3c0b79205018e264c41687f90b8a4864003851d0e1a0ce4198946b277a61641f284210ee21f34052832f055a04dcb44850b0c9e033420c8423004a02d40358407050a1314305866b166a0e4439c9057202d1dbe0b7876f13ae275458b91468edf26540b79207132505be0b7899502b626443b78773869e63aa3b7c1ff12ed150eb0385428edb04dc1a9852f0dbe60543b4c38d05cd1d8632386432a591d761778b888c9f262c4c98441156a132432744d5ab76075c23884d48ea342ec56847499c2a1bc470e463d8cb618f23a3c1e7101d1c8e0ef88268e43024480144db849a136a347d5b51c550b461689430870f1dbc347423984720e1a38ac23b0eb915362a690ba89bf1c5c26f46f789de1f0a362c0070e290b5e36c82d68d531b643b94681812223d231dc0912e9517c6ad6891a86b706c41ad45c1aec24cea1f6c3ed044915e60f388ae8adb1bd4774447788ee2562292c0371de90cb638b832c8a4312cc93b44db8f921d2226bc6dd2469135636e88de884312c421044d19bba336a267c0911f7913364639386898b0a544b34367868e0d9a254c9f1002e2b320c6c18d0a65129e0f18d56894b51fc9a193d5267112869a193e328fd1276150837888fb11f471844839e8e43349e7447d906a4af441f446f9bbe093c79f443f958a005c4f44415812226a21b3c3670f621484855918109ae1354a9343cf9c620f3c41f440d834a3bea200c1a11e1d0fce53c811f17090f3e8cf8980878706cc0d883f0874356ec7b7439f8a1223a21c6c4712a7d02e630980b9089a59f21c2c01120f10e0600891ac851f02444ad41ffadc64b320c6d6e30ff1047e28b811e82db145ca40964c82cf0dbc793415580523c8a09dcfd5220a3e8a09ac23f1f45047eb5187f90eee45a4af14091827602448a8813b0672047c19b813a823f047c048813b229e1b84ac1835103365cb4bc584ed09d654dc9b088db206a5c1a08fc091027604d4294811f08e245048b9851906de0dac389929d09c61d3c3a884b70dc24434878815508b6107c20b95e52aa245dc80c8501066e0c7ca384155a0a611c423386030a0203fca1c93c921d63c04363411f812204ec98e8135023e001c38986c902364a740aa816d061210020aac15512c6257c087818c82ab0c241778ab88277024409a813b02aa1c4c36d89012a7a4d44c22851b0f2e0cec18a83130622030415387eb10be1aa43a581ad2aa605dc2e641558276055408f80910e2604d41c0851b02ce07fc9d3872b0a52138c3cb80990166200a0ffc13b0a36586c08f83a102aa047c294813b0a3602443898135070254f40b384e3002e2b2456380b503fe2b0422d96a70dee16cc70a41ff823e05541c08135027654f40b380b50862593c39581550702047c00b813b0a3604d4563852901221c4c0b384e30f2e0cec3c74167918a059c0ab911f1755059e00b8ac9016a1d1a0aac11f002e02448f9868e827704d408f8bf302b6026209ac11f012259540b3931d051e04d4a9b819b000e49a409d8aa902ae02d46a593a3187104ee0b3811f07e604d614780910e26059c94e813502aa595409d81ff023e059c0038385051e0244389929d026a055498e9655155210046a589ba851f059c04886db308a0a3c42843858122047c3898167253a04d40aa965502761bb40ff8713253a4c7400384c3070a36e43624385861225420ffd1730a3235044db955706de0dac979854f0aa63db480c822703ae0cdc6e44167823e024438981352caa005c2948b4303fe0e041cf83c3070a11c48a085191a82138c0b3838d0db6611442897312ba61a1439195ab04f90f0eb2a801716960e34c22834129c6055c917912b08290e7e0ff83810122047cb2a839f070a059cb2a83a1802e352c5cd41679a82595400b8ac10dee059c3e994e309310e7e4e3811e8703) (ReplayFast.packedGroup 6 0x231c14d85df2b2a4d6419b98eb077e54841a09569033e4d7420186d10db2287c1d09183098e28621d0c89113e2294c1498d2714bd0d4e17d80f6861f07a409ec13d05f7020414d83be85f3411c3fc85c5263224e209ec13d01020a6c170c33715fd057e17084b9075a057a170d071085e13f4382413d93ba04f443e8a26852b5c0450a413da2a203de51182f11429020607b8b0f027a020414f83be810304f40408531052a5cb40434081810203dc17c4081852a04f407b834d1612020453e413d81ee2c3c07b8b01027a4bdc07b829505c2066453e926516210b8617080f722a22c0417e8b0c827b03dc170813d25ee067c17cc2950eba2c22170c0f725ee0b840cd896685c303dc97b829505f203dc1708a7c85f306543ae896e85c3145c07b817302ae0b843f38d09299e2c42170c0f722a22c041788b0c852b03dc4f942518dfe195c53f889a83d30cdcb6640f7866e03da0b4c6df31960e7a07bc25101ee0f9429882e1010d03de97b82510332066c1f282fb22a207a4142829f061e01bc17c8b91172a2a7428b8157016a114430880f70ece1ddc90181690936001a0f4c30f052a4f5c77c808f03ae01bc1a981e91ab90a561a982950eae2a9c5e9926517a10d4e2948ce72b760e849d798cf03e2359c7e7808f2f2e576401c83d91c6602f47e480df1bdd0bee97b82510336166417d8984861f2654441898484a3094418784070a5e0d4c09b87690dbe0b9cbe686a72409101e1f2830f25ee1d7441582f9171d0c3e12883e5061e101cb478086880f0c3c12883e517964544440430f84a24bdc0cf83e50f860c3c097834d101e2fbc40d430fa5ee0f94128819f0f860c3c14f836d080e5fac67b8000861f31bc26a886484a30f94128830f0eba2f22187c3e504a24bdc187882b8eba1dee0ca898e84a30944415808707c9094612892f70ef60a7c0cf8b872d8e5324000482b84a20f943bd829f060e2aa41a6808117a91dee9fc825184a20f94183877a874333a41d04757852a2e42128c3510e2657bc3ab914f0dc22d2412897ea8eaf4bdc0cf83e50eae14d41838bc88eaf5b341a88867080e0e4a1f2d2f707ca066c182893888475c8cb248459099625121f2d2f707ca1d5c0cf83532afe287c0cf83530a5e04dc44286df05ce24e45108423018e064c27c953e8eaf0f943ab834d2afd1d5e97b887107ca0654097881727f20db441586df2492473c4b482e70eae535400480150fda206c08e482b860e288a1f2c3e525ee066c41543e590564bdc0ca887110de226414f88592afe0d044ee8a15143e289c00892f12e421fdc50d83e51aa6286244cca2713ba21f4512486f944621bc4ee4871ae5a21c244acf6303f635ea442ca23061e24e2438d15110e2288a17dc2fb1325220e4cb926512a122065c78aa502ae417c5e6487f87861bfc37c9765268921f650f8a1526d22882439c09106f521c617d8a1490df287c50a886d96b6289a433c33706a21c4c00f406d93d601b44f747558c3e1d52432cfbd009e3dcc0f081ed1eb65d94801485f80d6021a42cc01d001e02f4ad64857ac462f22425c939021a3a823a8c0450ea1210e3e18bc888af212c421978708ad215619b91b110ce1cca429c00702364e3a425c8431aae07846ae48439ace5e1c7a54835a3d64c0a20cc165003610620eac1d703aa156c00a82b29057285417c8938904f021c53647e796762a1c58c89fd24ca2ce23bdcaa90fce2f52373ccf718d1150e59b806b1401007e00f86e6880f150c20346e78026002c00d87dc87271dec373839290430bc449d477bacae56f2373d1f7286e5174119800d017a1e5c2c381408a871e64c05958b091e0034a2e91f6872747dc1c98493022a40d4ac887968727150c1c980410281150e05e87970b120502203c7992342124c8fb81151e8a40d2040c3370f86150c238806b0a6204bc02d86e7102e101c1ba881b104214c42758489029e0204227877a90432064467481b900604bcb4487690dbe1b0427982e711920e8a40bc0191251101e3e183370a86101c40b833706ea14c447388198292013a40bc79904a250dc8d046e7825e14b4373953f170d203e40187690dbe139427884f30df60b9c1988f6d2721200e15795b690030cdc1a894968ee35a2437286e10ee2213c27683a28a87150c19b83510a6201ac6e747ebad1209fc1418233046a06e42b581391669150e0ab85430a6201ac0cf83371db1150e3ea85428ed31b7c3b447e982ae1f544cb47e7972649945eb43f387e631823f0d289172d1f76b44958c8fb316743a94599861e4ca20a0c279050608d431441238996048c0a0903c8a8726d44cb449ba2d21f349b791c1020e16642494175889a150a0aec1570a161c0cb6e815d073e20d441f849b2156467cb8181748faf132c1cf47d5a51e14ca3e4c0151e751f0e96f80068f630d345aa86df025e492417384d316d514d6003810f0f62142c72088450d661aac5ea8007097e45448e785348f63001c720838c8f3f01ac2858aab0a6b2e549ee8bd887cb11741f244d3869a1b7c5aa812f249225a4bdc829b05ce168ca6a85e91dce1fb2262c34d06f10f968c285dd2c250f0ec058a7f02a50e360358aaa82b70b0c726406b80d61d7400b87c90f4e134c0ad8ba4852755f426f84c482b71ea43e4406b80d60f94238875d0f4e14c462b80c70256))) (q (ReplayFast.packedGroup 6 0x2d5414d8993060a2c32192c06503d2058ca468b5505360c24183896682c7058c1928352866f493ca2043258612058c192877b25ed0c960b192f7032a0c2419242e98f325154ac591a082c707a497b819f00ca49f41a697b9102e058c5118843069a019419e96890e1a04bc19b416380ca07a497b819f069a49f4bdc881705d20dec0b1829b11e1058e97b81e9033e019493e834d2f72205c174837b025e5f4419e968911e22cd48278163015e0e440038aa502ae3af21c8c12f2fa25a2459a904f02c61c3400f851d2cad0dee1a68065067a5a24386812f0f860cde238851d077e0a6c39b95c704ae0b9c19884f32a7d0ba650f81e900ca0d34bdc8a2100ca07a41a682e909921b4cb7387fb100a0cdc14d885513e61aac2da86f2866f01945aa81e885d3019493e8a2683d30ba419b81e925ee066454e41e9866e07a45c7875d14290b8649d806b133d07a60f482e086a327241a88960866f0ba40f492f7066e066455482fd25ee06644a8433783d24bdc0cf833706a72f243ae8a22866f0bf419b43518eba251a19bd2f703d2067c4c783258eba24e2174c2e903d23a4c5c942e985d207a403297df0e1a0c9428d86812f56182c17789d513460cba174c1e905d21b54032870d064a146c34097ab0c160bf4197c1271272055c4cb834925e241843e58991016a11449b7432582e60b860cf92f683d30b8417481e9010d0b860f4883900c907a697b819503d22aa41788a9c83d3019417482e10f861474bff833d0f863e5428e850b02ae1c34bd5860b05f60d04ba387f70ff242ac3e6928903d22e448a9845915f10bee1b9825716910b8617082e9afbe0192170ca1510da288a12dc7c313b906ee2278451089630fa044d63305d203840738d92810335740fd8f3080cb0224040829b10e6066c03283bf132a0bbc5ca408981020a6c1df8081053602240a0c33705c2067c1bd4089828201940dd8bcb0112020403287c304b626243cf425b8bc64eb4042904b0dfe12ec245814e837701945e58065232e0504638879f09922f520a0c801010102260328a2480db156c2e786dd2f79019617d806500da020414d88730336231c04481410bbe2cbca4a80fd278626dc87881dd07d90506044806500da0204463829b10e606640cd80912aee14a440b814108e214648a086a9136e267493984672ee217c436090890ad606e41f593bf2d390506040829b00ca024403688c710e6066c04495770332205c0dd81410236001c35a900931463c0a0a0d5690bb205020ddc8c7306e0cbc48f9771037606e412d90e7211202f4199801b31460c3e159813d8db21be207ed6db0df90226032806d0102231c14d809106e621cc0cc819b2aee14a49eb85e3275a205caca95690dfe1b640dd81b90d9a15ac8448519046a138c13f8975064a5c4c781406d827a01940488081053655dc294806d10b22cbc1c88393011206e4187851901fa213c8a093872b3e4dec22f85c12d390c3e032809106a50226040829b00ca0244abb806d165e0e441c9957f061e04f4294821f2ad218641138911011216ac2d684cd0d2e4b8498a83510a7a117c00395ab1a2e341c23d8ca48727479c230851928461a6444b86190bf24d1c7dd439180ca0244036957f027a020414d85290bc20d4c23885192282117c343899d2b5609fa1a9c6c90fa2001a197d83717d10226078827880db01b4032813d0122020414d8353072206e419780fd270e022487895b887230e8c1a9806d027a020414d9569044e244426692e111d50d4e0368065027a0244040938906a606ec2f2859f0b420d44197435380da019409e809101020a6cad1835316b20024c1b930080db01941878199027a0244040829b2aee14c41c883930a320e8cb0d97d5010e1954511806d139e392c7238e330cca26821c8c0650122020414d9577061e066440b813d0a5217442ed839308e21464a28908907420e8cb0d854d2b56138c1c89532874702040328091292d0e8628c80810bb6024414d852909c605021c9c13d00ca0244197c853065d0ac620c908921ce0ac4012432f94460c2441042b1865e0ac41d140898112622a07ec4710a52510c881801501fa3b84a1a82248723566c13f4353ab461e5a1a8d443220603f484d430f8102019404895d4827b019404880810536066c1bd413380f22eca082c1130209019617d808105360b84099806522a2220409e42d185de2af20f4c1570fc1019617d806482c72cb43f5406580ca04f40438133827a1ea43e1406583d204f4389808105360cdcbb6835110ce5a24032819f287e5084c0396fb072208d45fd885302c606ec0dc81330ee21d4c326830f214611b498582d0861f0e94427874c82c7087c10e97fb28160a0a032c08105360cdc1a8976d10ce04f40b18065000e54ec5e4416381020a6c3e1806b066e5db40f4835110ce067c032d68908e21c4c2968393037606e418783a106a613b40b195310fba01e4096822500ca0f6425e430f88e20f9418785d106a50f96b44852d09da058ca9887dd07520f6637091eb046a2d221a9c32f06a60cc411a96890a5a47ac3a983d90b52169c3d7822487b30cc419796890746423c15887dd025a57021d0c52d2bbe179425d87d8861f0cbc18783538046159c159430f866208d419796890a5a15ac8f582b107521f7209ec13d0ee60c3c09e808106a6) (q (ReplayFast.packedGroup 6 0x5b7453c8307140908d603a87192f89047e2988dce80eb01d400c87a9140d01d608f9197046a00641a680750e32082211ac11f240a031c11a82852ed508d61a6807505f5047e298811f033e0cba08fc11f052a0a841a680750e32006409797d1065e08d494b9571092603040a495cb0e76175c34c869123e2022211ac32f069a0a5408f82a100ea006414f812f2fa21c64a2280c1090617fc318937f0b1208d4044432f869a0a5424e811e8563091c7c34295869a01d423880190a620ac414a812f11620a6c17d836f13e6013c6808ec12fd50bee00c80c106e6063424187c105a30c647a94295910a0a52158c01901820a6c158836f15250ac600c88b1069a030438c8373031a120c18c85ff05be030c318429b8032030405b8dbc823f047c3ae8019140e00641684295926a0c245004209a52e05d427584ed0412124c82988cb20720404b284209ab3e564c9638b71066907a632a860882eb4a5c9ff416d80320a9208fd72d02da01d400c811f02ea2024508417580320a5454b92071535047e03a816d0a12047c21187f922d2288c51096fd0ca5047e03a853102da067c00c834d1e1a047c0f4837902ea3b3c94b82092fa65f8ca0f829a83d314c40cf801911623b3c0bac2c305820ac208fc531033e006408f82c3058a0ae47678e631e0e0404465416dae5a05b40f482fb025e01d438c80190a620d34be88175252e55c44a981c50b0a22c4042933682eb0bec298832f010a23440ba836f000105d617d832f010a04bc38c834d2fa200640b68075044e176c36383570d6205d2197c01902da01d457e8019060e05d65c2817516f90bee03a8719025e006417d834d2fa214c494b957112a6563c19e42fb82da14c403a82fb065e0d4c1b78001029214c4227837588da50421a9c16d00ea1c6429882fb00320cbc097834d166a016cbe8835327564f2411390a92bee0cf21abcf6b058247ec3fc882d169d0d4e29894450d8e163419ec0c108da238a197c34d05924a0426283751d9e086c1078f1f05be3b742ba83190af23baa192cf6b20563df47d385750af10bee0978471003217b44588afd0b6e3d8c686889503c63b047bc42d18e3218bc0608676846b0524249416d846a05b4b12808511a21c6400c853100020dbc31780c1094a4a5c39d8585266d0ac68fd87f9105a0fccb6e88cd107d05b629880190182113c23680b71c21047e08f84e10e0605b41f9423580ea1c641a6812f2fa2006411a9571288a0a9414fc0c103190a6e8ee82e6846b1c6400c882f0c5e03040b4818d06de020e80280831eb50636252837282d33b3c791824f1b79048e3a080c10905047e1cf811f188902e6ac994450e9501d605c876d01725cb4c0a83c5003205a411a89db1426282457e8703031a24dc03a8122831b04bc00c80b9046a1b7c37c981529163be41a6818c846b05a436f80b90df21aacc0a972d078a057411a839f0e06252c1828a04846b132c263893e8323537417241698dbe02e437c86ab003205a40c8829510b6253a0c8c34d0dbe1be400c981529163be4097818d8dbe0b9c57e876921b2335463341698dbe02e437c86ab2e5a05740b487e910b625920b4c3c50e065b7441f919f0a6621341cf415d869a1b7c37c8019302a522c77c812f2cd60b9c3b481d91a02332c711831929ed02e6b4780b90eba06440ae894514ea132c381816882bb02e43ae8019140e02e40c8875d239e1aacb2e883f233e108a05cd68f003208d40ae829f052a02e40c6429582ae1f544bb40b9ad1e08d405c829e82bb5a3c11a8019053e05745a6834d0dbe0a543559627020e0a6c4bd42958dbe101414a87f90eee1ed20aec34d02ba1aacb1381070f05057608f801902ba2d4a14fd68f046a2a9c00c811f15190a6e28487770efe1fe442082950c2e38c214ac12f2e5e5c8c2638c472b0a5c2212dc1152c5906360c681572d1e21744e840b982ae02e211aca2103d2184c5138509079d07a600c8a0682c71c0c3eb41238996142409182c5073d05063598b3e821705941199518817f4ebc67b950480cb1b9c44d40238a3a57b200fc4f709e248b4927401982c6019400c8b55069a215435e833d0e1a007c14d829f0dbe4544b9e92f709a6046c011851b0a7e0664a3a86fd017e205c30f825704d209bc158402382c6019400c8b55069a1b7c0f48137240a0b9c88486fc80330194386816322a25cf497b833d000e0064294948d0a3606643d6811b28ea46c440b860b0d561adc17d836d0046050411a89510216329478181b328f6135c8274235a736261436b832e8283001c4cb8b6f05a1008e50a82ef127100660b180652e7a001c8a8833d00460a7c3b9957f10b20d040a08a1f003218d45528157046a5c143ba922e8033189434a86910bba119426f8f3300320dda11ad32717fd050600387c3208e1fdc4ee91812156289c8f48a1480470194386816325ee0cf412d943f033e0504a7e834f2842007c42a98192df61af411a802284b7058c032973d22a24bdc0ca8817064a0d0414a825b15490a560038295143e4c9c5c742958f86113c2838295144d0c96386833d06e65a2442a98190d7a08d412b91b306ae51d498986fd315e04a4a2e42b19c7a0cac0248408804714bca2e8015001a008c55b905b056246cc1d588dc83d3058c032973d25ee134c0cf4163864a01940f48163291a) (ReplayFast.packedGroup 6 0xa5600c8dd702450a060088733005a146cbd841698032048c140836f02d10a0600c84a5024509fe1b7920e84bf443c37e41d38f0e09fc091419185024ed40914167af0a3b3a091cb45140e01ac5468a07002e2d0c0028b41140e055c00b8b4302461f0cb9e8b5122a2417c5a94123940e048c50395dd002e32c45a1412380d62d12082c28502ce063206cc3cb097901a60f887be80b706c45ab402580d20414012805b1d160a8c0e880850ba2088a02dc123004a0414238812f24f213c402d806901b213cc1d386e90aba156c2a7833b052a0b4ca6994c10b5e174415440d98dd215740978b3505ce074c151833b0fb901a6238812f020a49e427984f10a5214bc1d3802506fa1ba42ac854f02460064a838005069a0ce459a833105ce072c06c85a3054a2db463f868b07c201a45848c670afa2ed497d8aa4820b0a9c14f81050322147412f82e9004a1ba42af855d024604bc238870d00b60be419182a90c4a534c14084bd2076431a17cc70d0dd215743ee83af097a534c15442a7804a064412f82a2853f064412f8919004904160c8825f004a1ba42ae855b0a9e048c097847105ca448c27982a3020a0a5619d835b2a31064612f80250dd2156c091812f053e0db414a928103224de214fc005291a147412f82e908e204bc374812305ce448c2d1957329be2c2214ac36d2fc24de212fc0250dd2156c09781d1166a0b9412f836d2fc2450a12fc12f052a074412f81a3039a3c3214ac12f06b22cd212fc02504be0a74097847106fa1d1212fc25f0dd204bc0e882e506222cd212fc1230a3a5a7401282a703a23a2c2e5822302923c3212dca81002e2762107c25f27bd0096012812f0a3a11c410791230b5207442d182e9294a096c1314291812a2c0a131cd190586332a12dc72b0d2256ba107c025025e0736374815d85ce0c4417240258dd2048c0978471004a3a2c0ae82e705ca083c93c922d097a37241d783230abe157428e8471265a3cdc0e691a1091e1c9408991d0841f1ba4097847102ba0b94173837d0a5232dc1078afd1b92172c2e88b63042711ac685420f864632fa0aecd01224500960ae851d004a13c439b4025824611c409786e9097a0ebc0ae855f0aba083c141827b013e016c012420f8a3a0ba4107870d09c5083e097847122461ba41728b3502ba0c8c13f41f983f23f0c7e5865f1f9907e60fc86690cc63f420fcc7791f89063680b86670cda40920b3c6650cde40720aec471025e0df42c981230a3a18940ae82e9118609d40e8816724f248b4b4e96e908ce45620b3c1df04760b246478cd919a6025cbb3415d824604bc28e847102ba098c0c691a102ce58320c6c15d0c4a048c097851d08e21c940c6903b24f240c4b4e418d84c608ec2c98ccb19d23364a608d130bea06342d18cd303c2438ca7a418d9a2612c498b8d0d03f22c120aec27902ba04bc28e8471092246843a88167a4f213c439a415d824614743928d0108e204bc1be89250dd2157c2ae9279097a1404b4e83af01524802091c51d025e096a08fcc7929f1035e17f8303140101d66658d0f191d0016b96834d00ea0ce406b93d3000a27cc19c80191b5a560450340d78246035c03a815d023e1c3419c834d003214bc0b09205179e0cc487d94a1277a1544399946b0d95047e19c834d023d057606b807506720014b9e80070236212a06bc0750672006406b812328ee59e4a8f40d7a32e057403a8339000a205c0b38a2301ae001c359936d1089035e1a6812f2fa22cd419c96890e1a147412d80d728ea15ac30585fb089e439cbae8079039e1ff4510882327e1059eb9e87b082bb0064152812396aa01d600280751449001603a80190a6201ac091819f000a3b6c5a8400580d614c4091819f02ce1f0c238834d0032057419c870d0a3a1cdc0608cb527a64d5c062800482bb048c0b3807502ba0a8458783051329057603585310425048e0b387c308e201ac1a68075003204bcc0497d102462d4419c870d0a3a1cdc5aa868b0cfe52cc3dd86e906fa0b9c06a8c9b2245048e1a5834d02ce048c9e9812300ea0d3409787c302ce11c400c88b11db205740c688cf029e139406080b31d8237346e881e3161d0636298881882470d3409797d10f86059c00c8123041e0a840c692972ae2254c24980b32b1e041c9cc93db23b106361508123069a0632107c7c302460d3400c88b1041e0dbc0c6c019018202cc241818d1b9a0c643e082b51fe5083e00c829082cf0d340b3806b0a62083c6e74167803201d419c8b5100d614c4107819f0f86059c14a420985863c9a0b3c339069a00640b397e3249208220b3ccb506720064767944b056a0b0c8298f0702ce446c18d8489086a05a214ac06b0a62083c109c19f0989083e3e182130a3a0ce4097820f052a5ccc298814900010a5600c8339069a0a941b9420f8f86084c28e80190e1a0ce41a6980900b604bc238806b06e24a04a3682950266083c40b90e705ce009419884b325590a561a6816d06e1084e00c807516a20e345e881570a16587a091c34d025e1b7c173801904260dbc92493730245084e097847122864a0408a9249239e32d410983d0846b02cc6d4407580ea001c38c853505f208d4b968075000e1c6429a86b5108a041cb1290470ff21714b6c91692dba269a11ad72d00ea001c38c8535208e1fe48b482350d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2268c0111da913360088ee28997004476944c980225fa2263c0110ffd131600891e089630044beb44a7802247fa252c01123a9127600895c68273004409c449b8022439a247c011276d121600893a888df00449274435802244f2217c0112141108e00891ea88330044844440f8022422a204c011209d101e008856a880b635cb70824508dd078e68f81e31a41100e44a81fd24510efe00c8e9b02450e3681a93aa85af239c821810105ae045a176d52505da0bfc182899885af239c0a191ba84c75ac46048c13087a308a016c13105ae00b4014833f04e62c72098c01105ae161c1318029067e09cc136800f0d7204c42fc856b0b3a16a444d8325843e0a42098c02d00520cfc13994732f460244014826305ae1ae42c3802d067e09ccad083252eaa1394098838d0346512a1c6c09104e60fd4238885f0256053c1c696250ed10e36048827307ea3a54136945d001a0e341df96ed13e50fd623681bb28210e365bd83d12822178c0dd41319d2a02441c681a5026245d4a2e4391a0b64814a2e438d8342512a192c029012200b419f82731d2a0c6c16b826308e212141c695a682b7056c1608ecc85af00b4014833f04e64eaa0adc15b1cc1098e0168029067e09cc9d58e950283161cb8e402d85ae0e44014833f04e609841368263028200b407e4141867e08ec3648f53079e0404352811d206a00dc16482db044e541419292430282005cb3343eda06a3d4a1ecc84513f9098e014833f04e60e4416b826302361bf43648f5306360c741f6855b206a04bc0e6912309ce13d41ec43ed80520cfc13982d707221bf43648f5306225644139826d0dfa1b247a98101023a00dc113811b1dce40d4097953484c712cc37e86c904c501960ef806485af00441fa839100520cfc139800f01221bfc16b802d0dfa12cc36f91b3206a0fb40b083a887eb0e44014833f04e609b4ac8959b1ea640d47a982ad079e041c20183f5044e4f24b34897e880707d41018f6287eb02444708297155a41dc4fb43f391ee25c45924391a3de0e421e2c3c513ee0bb451443c585fe0bac4fa43a983461e3a1c8d59107210e4e04889d913ee2814501917113f90e460088393206a15fc014833f04e60984136800f2b4242241e2833509da13cc0b08f53288a5bfc37a8391022a0fcc87383a90bd10e46014809103420e421f9c01109e613e408a90e7025a457420743c5872640d4014833f04e60c541e243ed85ba1834b7f43c59ea65bfc244897519960ad46794393802200a41c980910afe0cfc139800f2b4218a484485fd078a147cb7f8f5306360f6613185011a2e0b0c66443c580520244b15833f04e609b423883c5079e0f640d143e59ec20b0c81143d990be1e8a1e7cf4b05863f621e2c0110afe18a42fe800f2b424224048833d078a14bcc1f43c5812200a40d1439380520cfc139820907265bfa104c2091d9d0e4e048833d072300a419f8273196a3b3c4ba82b506363c1a166cda3058a0e4a13dc09110ad04d613d82cd058a0b0c81a8391026a399a1dfc1df03ae226a1d3c7c301dd0e8e7b582431c390e861b780190276048a1cfce151ec6090c7cf43939cfe221a1c8d035056639ec00682c32b1e3992098c13106224a8a040c08103de129a1c6c52b08d20a9c685435780223be4abe41698e961cac13d82c3058a3d3a09ac23f1b2d03064968f5a805305a409a80c10032048c1bc8313005105a609a81690032048c1b4838d21720c6416f835705de05a41c688b906720064bf197d3026a030494b809102460fd4a9480b7037611b46db438d81820064091802902690df61be838d056e136c739438d9cea37521becd9b0482091c15b8de086f70dec15b837686e30dc416282b71fd90dee7d68df3047e3e2a09ac0c1314e3c8a060c169314e024400c80c1267204d475992c90e764e648178553204e1bfc15c86f11fde40d48f982cb800a209a09ac01902460b1415b902f1fde4e3418c81351c31030619c801901220c5c1b7836b024600141ab837b01820b2a1bdc0190246091c126871d1f0d0b2e6f78e0504820b2c6ef83191bed0dde6cd8e7886e33ac415c8e9084933d047d682491be50d6e00c80c086af18545c843539a120014584433d8912147a0b4c0190182629c0b4427f8032048c13f874a865f32e4663824119750bee6608cc30a010be67a082b71ce10b367d8926e854f114421c844f18950a96048919c84f713449e58f48846b1894091413b9dd63b3c1218dbc81773b3c78382bd1e4d003e007801710e9003e00788d6804314bc280401d84f63cdc091400f854a0ce411a813b00420064007801d017606b40d7821f0032048c2b485650362155c0d9874b24de18ac15a82cd0572177c3638f2e846b04ec17688b2827704ec01081ad035e08d49d788b6846b0d34469413b91a60d340d68021035e087c00c81230aca155c11a85df0c5604ea11ec5df043d08d648185690aae1b1c47f81b1035a1ac47ec8fa7047a3daa09dc1b1035a240c5c886130275008600882a50032048c2b48565035a0084007801d0aae06cc1b48917054e240c11a862b1722184c7f782b51ecd08d6008856500420da4007801d0aae15a448b836f0032048c0d682a1116e06d405d823510f10a9e152836f035e06cc3c542a5835a06cc7ad82b51fb50a7e2a7944e837b4d5c0de803f03a5) (q (ReplayFast.packedGroup 6 0x4d7403181d8857b09cc07585b104da087c091865e837f06dc0178de6824707f4075c44104e609b40df862701d6077c21e8123093e07d46b14123846a003ca6c855b02464e1a075c62701d61d5415e902a8eab189c7f4443d856a0b0c7f340eb8c4e0804220826104ee09b484282b51be23f747c480eb012e06dc33e878d29ca3f92075cfdf1be203ac7d54343846a003c1a1843c80c7003c0318059044e448ca9f869d09a9189e139826d05e611043438277064b0c9415a8fe0837f09dc0df81e1064b0ad40758df683c309cc13682f2837f0c94220826d0d0e3f247bb84410cf61a1c100826104e607849dc90211f3a42140df900d0f1a41ba192c44104da182c1928fa11f850c967bc827304da00640f08324840309cc74a40e581ca037c69140e381c6189a076cd8d01da080239dc0910346059a1a2c0912dca05641a2843e88af115c148447d82b22772229c9d902b227da220c33b005910f634e9444887714acb224367834635340738dbc809304540244347889e11445e3434588b2115456a42ff81222a1c0ac8b2084c711642228c12831b098c00b818c851f02441318159051e2f1c56a843b15bd0a3e04882ff051e10f456942ff88a61104567428f81222b740ac8c12851b05641a240d7802e035a0acc28f02b247cc1a38017144a1fc40ac8095002e0cecc0a8127051a0d9c513409585fe02521a3c159002e1d543ab91f3024e0c0c53c834708fa1c0c39d87b68eaf1d743ab4767825e1b7c17391d70ed2589c3b0cee729a91d760ac942922e11d5e3ab81588eab056400b87550fe247cc2ef91d70d5645c45134757802e47cc513475586c61c640ac8173002e0c0c17f8a0123e61b7cc65839282b30bac0ac447d8a120d1c23e475382f607723a8c11309b91d3600b8a4e8e8b189437f473ba34a1984c31465f80320a42313d34f1b1a036c6f446178c2e601a204c32d0cbd0fde00086271f7907e6a8c833106b251720c6c18d14ae10f4525418d88a61104523410583f20414335818c87d313dc84c434b84321a6215fca3305ea2522155c25907d108ee6fb8da7057e38720ffce8d1f660afc7ec416b8db21b7423784090e71049e510809905561e9c09387c3003202cc3d4816b15e5049e04c82ab0f8600145c8812703fe1ea463141ff82ae142c11d8018824f026415580051722055c093850b003207fc11dd2f10eea59820ffc09905561f0c905800517220bc46304127824e02641a58018824f026415581070f4e006409381ff15e5049e04c82ab000a2e440938018838b08ec0e241bd847606f209ac23b02690d5e11d83f682470d5c091410b8216048a011c0230245016e02d812282eb08ec0ba471d965e048a149c29302451c163cb812280330064091444984761122327c23b0c9d1bce11d9220818708ec06140c58476031218bc23b062d1ba611d969a8dcf08ec39d44df89be048a370c76f024514de29b812286870d0c09140038006048a36bc23b21791b5644e81228da7204c09146d1a09a048a366c23b2a3d1ad611d92b88d6708ec71146a7847652c234ac23b29091a0611d98d08cef08ec9cc467184764e3232fc23b255d195e11d8f8c8ca708ec745463184765012143c23b050d135626a81228c5f08ec8e1462b847643d2314c23b0f81189e11d95128c4b08ecbf146238476522a30fc23b27751876bd581228c2f08ecbb4461584764ef2309c23b258d183634081228c1308ecac745fb8476572a24ec49d024517c611d94ea8bdb08ec96d45e9847642c22f2c23b2905176e11d93568baf08ec96445c18476446a2dbc23b104916d611d88068b5b08ec86244098812048a2d5c61f0245169e11d903884e709cc091427584ea048a134c269024506e60dc812284db09b4091426584ca048a13bc277024509c6138812286770cec091426784ce048a135c26b024509be137812284c30984091425d84ba048a12cc2590245095e12b812284ab0954091425384a6048a151c23b0545168630e8122853b0a74091459f847618ba2ccc23b0c610a0e141812284fb09f409145798c4e048a2b3c623024509e613c8122867f08ec19f42338466048a1c7c5190122482c35f93951f2a15ac1528733008a1c2c9d28567071d15b609b9278866f0cdc091456b8122455c36195328693298c00b8c1a855728845e380190556048a093c12728d20d240ff8c62838b0714159803924b515a627b86fa88f70064c3981228357006419c81ab0b1e321c70081c1803202dc091404f803206ac2c781c10016013c28d90bd28e9013e19c80190356163ca74804e835706ac00c90b528de162c0e08043092a002c49383390246001c85e847a8357006485a946f0b160704021849506721c3400381ab1cae0db4a4f41ab803251bc2c581aa88f737f4aa78093047e39dc23d8f9088ff0274bf741bf8f2a11fa0dec1bf0379007e30284068023004400f40238022008a19bc011066d016e008805a8acf00443aa415f8022057a149c0110525032e00880ca8abf0044a32455d802220d22acc0110ec1154e00888dc8a6b0044a33452180221d3228bc0110e09141e008886089ff004427f441b8022106a090c01102410d0e00883428007004400144f980223cca27bc01123651396008852089c3004497944db802219c226bc0110ad905de008817689ab0044abe44d38022) (ReplayFast.packedGroup 6 0x1b451f8091147a24f413681e10d56004c0078f1f1e4645ec334865d125e3c6479286b90d7e1b048f880d9090a23ec71640f190b60424299968509b10366048893d147a29140b18a428143024400b8159087e24cc254816313dd01b6c0a80a10372163c138801900da0784009800f01b2048408d81171f0203c208bc01702b204944ef40f19cba36541ff839d1cb1036605081e100da09c400c8361012236f4200828d016a285a053c41900b60cd2050c06d053a09b40f08227014e4f040b3945d06761b7c05040a7853a09b400986910d32087c00d800d014e4d5422e80bd295e09f2050c019053a089c10f81df00264f040b3945d06320c4418e82d904fa576c01a80f1017a0284968820101b20b0464f40d9847a0ecc04880d92076045c23c851e847b0b0464e42019c3e1554a71411780660b0472c40a7853a09b4036800d265501b60f080a702520534080806d0f1d034665482b5195901b605381e10252053408980ff02020544bfc801b2e6204cc14e826d002609c42c7820b022e0344100929900da1a7423b8c75195603746484201801e1cb49ae84e50d21045e009800f022e13e43218690822f006494c869f0d3a0aac3dc8360814f078413680a7022e0804099829d0026003c1474117853a003c295813300260244138823d044e3d3403f940b2fee09dc05095e509be450cbe49253067a1b0425240a7ae62078414e826d002602441578271047a50bc113846500fe502c34997f704ee02840f080190b52024423280a70cb2450c38b833d022e32ba157c1e102660a741368013001e0804147c22704fa01fc11984dc840307840dc80a70dbe04bc940820b02b9029ea2e81e10266003c26e801901fa09dc119849b2e620a7413680130e3a0d8410083350136029c20c827d0dba035499983ab0c8e10c42d7986909e20d840838525051e285c14685f6851f03bc05a91d884ef003c29c88db26c5080614e871d0266003c97a849b04660cd427884fb015a09c411e8167044e0514a1a40fd84da0784009801904ee09942c781b9040204cc07d80fd10d6214409340fd801e0cec24d86fd01fa122427242018d560244147820124160abc0db8a170212261a157ce5b1cba394c3358bc71322148c42d8301147d08061008f811cb63974729866b13220d2451f8b6f158d0a3e007811b2e2612249aa8127118e21ac65a842e84ef07843c742738026003c08d905321e20c6408084890a6e1372136c5df0bc607840488019068a11b478c42618a5a18049a8421384023e0473142018122005c0ac89e9126645ec36241e1812200640d141db83b6199c336902c83b7407c3309020837f02440d0812f097a14ac1478212828305040df8fad056e3a1a0dfc1bf056e3a2432e8e84837f3ebc32e8faa82830504330866b1d560adc7f2414182820adc75486651d5d05067f186651fd500be0bd802e82070134455408d801e14e477c8752805f01b40ee4013812200640a081a3005e06fc046945d0206003c2208235288e1bb435084d505ba004c32d827304ee36f478f8ecf196a1d1c8918edc80cb0194148408d8282003c220808d005e06fc35084d506860b74009827304da024400c9253039a0a440d0974e8283110411a802f037e1a84007808d288e13540a0834305ba004c139826d001e1a842a581db28ba006c006852107565de20edc52f24a604dc3b441cd825e0b9c59a85d3052106fe0078441011a06fc009802f04e609b40e693ab03b60abc09781e083b740d42ad9568839b006404881cd034209cc10441cd811a11042b3800f039a138442f41cd837e0234009802f0882159c11a827304da182c007801909c207340ed82af026e078659a84d483b7024429796fb03b6087c0958ec3031d076e0ed82bf0a120754b7987f922d238c451341db81220bac51741d581220bac17041bf811a11042b3800f003213840df81d510be0f120eac0190882003c2b3808d09c206fc0e6852f22ea02440d2876701ad073642f8a16837f003c2208567011a1384009802f046a09cc13680190522226c0ea82db036e2e9c04889a9174a481c37d8ba2836f005c23e41178122113c4d4408d862200ba009c273088200bc007808d09aa006413682770d0e1a849d5810107ca0f3c007809106220c6c15795150522178408b81db03ba43941b380090026145a08bc091043a0eec01b93c9002e056408b912913b90236220802f0ace08d4139826d0032156c2d185cb0b8e172436393ab206a073404684568247370c15c8dca805f0784017820104e609dc048801902463b3c0d3c1490349048e6e680e71aad03ae211974080c714bc2b6402f84e63d4c15e81230882080484280eb0aea069c11a826104ee09b401781bf0f1a1e4c3f98063288a1a6c0db8f871f823f5c2fa837f27d906de22082350aea09b413b9085037e1e4c3f980630d9211e433e81b700663f020dbcfc1076e3f22031c5b10882168432d826d0dda16f42c9859500c610f4672852b0cb1018e220834305ba09cc136852d00c500be22081b70246080484280eb0aea098413b802f064a404a017cf991c16025c01790f9297d06de091844101d615d40d3823504c20dfc0db87930fe6127c2ca90df0dda511434d880b0bea0ad47c7449f888209dc24f83258cfa0c9224fc2b51fe110f6220834305ba16c4139826d00c7))) (q (ReplayFast.packedGroup 6 0x81207ac189002e0abc0e6828f002e286403896cf06aa2dd407a80c704ad0a3e4a1893f128e0e2c26082930c71073600b81cd14ca0c344a141cd855e062400b8091051e0c3449f81cd12910a3e0c4836301221bbc10281cd8a36573c386838b051e0732157c017060225020c4c017055e286c1b19269031206748f384ed09d613a404880e920ce061c19842bda68e06420c4d269032e0abc0c4870323ce140c27484610e7a005c1b193d7057a4dd454781710d5a1d0a15ec01714aa296caa289e4855f1184048843920010626926818885271f942f787e50f9e1f7c3e9838b0a1a585406d8498839b0e2c0e6428f8122183439b828b0d163f02146c46f0e6d04fe07a80dd027d0a0e495828284bb1064893840684af005c511920505ee2852118c1f7002e1882102c74d181907de4b9895683070174102962101d2117cb2a9801032e046c0c18f81074a3a9c42f844b146d060e02e875b03ee60040cb845f0a7e13a427382050a5206c43538429030612f436f84d30da20bb20fbc05d040a5884074845f2fb207da102c199300107de08d86c924863e0475b405d81d2017450b965501db14c4043405d80ba117c04880190c2a61b48a086a7075a0e94a9e88b5085618142f4800b072e03b433f88e281db61b434c859901cb162c74d405d88be017400c861530da1a9c1d683a5300222d40cd842b0bd21a0c0fb80e280bb117c02e8683047a14fc05284e90ec501763ad845f2caa024402e80e501da0294ab287051e7a0b72076c45f055e0174048875b01ca03b422f8545033a12e4382800b0506502ca4340ed88be595479e823c81cb0a34147405d88be22e402e86150be21a9c1d688b501c5017607280a5019e017407640e5aeca22e422f80e381c635e410280e481db1d6c22f96550362029406795d900c24bb407693810b96177c1498475019e0184ab295d90b0a0244294855306be136c352907b06c23b9c8fb814f033a1502076d5652ec503a622f853f01d2095c076845f04620294067806125da044402e97172aca576415e965502e20d8c04881b109d25d5c34187050b0a1534b07825d06c20c8c27f82e481d3095c0768231014a033c030956511b2576415e965502e20d8c04885290362558cafe84e709d613b428c839701d2154c92486d9056653c2074d563002e117c0748303149e112c44440e988be515c0bc80e884bb005c1c1862d2476286212bc0ed014a117c11880cf00c24bb408897172bb2095c12e82d905bb4f843b142d9802e0d8c22f96551e7a558c110881d2282104435689f930ce27ea15ec0ed046202943fa40ed802e59540768a2681cb039469840ed8eb65954118817101da0af41d2801708be28645118a25256a211c2e291410c7228720b8c01702e2289a076c45f057a0e9425b914101d90afe22f823c857b117c157d3e108510aae038844b07164ba46bc423188be54f400b845f2caa60040cb9141031208c4381893922ca2872076c17d002e2864c4b870681c7038c076428f812261b4495428d8bfe15fc2cc40e9a01635cc0748e04847b4f84215420180d627da0a0c09b00be137205cc1bf067e00a40e285d7040202e43098039001619c431185df044a60542d6814106f50816102934f1af1050610685e904be1a440a08b9105de26420dfc0b90ce2175c395828d037e18541bd41bf851a13f427784f50672071435b86bf0e5a1cac05c86130072002c33886230122175c2c781ad0b5a0c640df985d06ee08340e8825f080e3e0445383eb047a149c2318104851b071439687270e5602e433886230bae0a342d681bf0dbe083437e428d86f60a3418f850119de0adc651428d99da0adc65041c5817219c430985d7038a564cacf8629001604441bd41c5817219c42eb872b038a0a3c1bd40b98ce2175c2c7860b051a0df4155833f038a163c30585d70ce20a341be80b90c4616b410682db0df90aae146858f0c16175c338837d0b5a188c0488339000a564cc0a8316851f184c00581110ca6505a05cc60b0ce2175c2c7837d0d4206fc05c81c58ca6429a0dfc5d70d42163c309800d0b5a07143118039044a1aac37a85df0bc6057425784b9026e06fc109c029067d06fe19c8653037e084a146c3190ce2175c2f2824d04ef37dc15b8da684db377c1208e18847b1a6437b8690840b4d3c1024201847a184c01c80090402188a11ec72b0b3d080639586290c561124a91981503b9007e2ce801e839b10cc80641b986060bc45f0806b145106de20b8602834f1c8c1f941638122069a0abc31f08110496398851d0d69048e7c28122822f04940488019022e055c0358163240e5934358830917ce26c43fc923723f5058e00c8ba282af29049038a44822f47cc08b41258592045e00c8ba305e22e22084c1570a1644e207ec393002e2c9c5408b1324ca2ca2056c06d025e03bc36f815d03c24a048a180ad006e5d84068953e81df602c53f814e815b0c7418882ad0d421b7c09782e302ba1d0400c806d001e4a048a183c32f92016401b848911da1b0426e80ef09de03f40e6826b298602b207ec05900da0762077c50122460fbc203406d83c209b403680ef01fa4924078d45d215e603a077c1b70d56024400c811701e210fc4d68b6f18321afc6138e4f0682611407740f18032261c08b801903c21aac08480f11152398a08bc01913c2) (q (ReplayFast.packedGroup 6 0x1374054c0a9213d055e189831902ad081e1f38637086e42dc94842018a36024446382810d6e0cda0fbc00f0d721b041f483af080d07c615c8fa883db12ec37985c1029d079628a80b51336223c08387cb1389071e0fb8159129907060be8017140627d4b9d8a04836f165422184550b7618fa0d5c4e91dad066e04f85c111cd06660d1817d84022c820bbc85f2ed628f209fd86d241d03ce7b48fa50486386a064c1f1040e353a037cf39048e371a00fd1510db604fc06482a900de003c00f819926a2192c918864d02ee024478b86fd090a06cc2f186a902fa03ccbc088db2062238a079c6db001e04fc06482a903324d4400f8f17090a1aa4918864b0c9a05dc0c992f5036601bc0ca80910876107c07980912f02236c81880b081e706ac0a19780803f066c36d80c9027e0aa4007819926a20a7c4728635241a0d041428091305247cc9d686fd118e085c00f8983032202bc852857d13ba03cc3b290ab2c165e3c516419b8db6032409f82a9001e06640cd920d02f2005cc1494e3275a119c8528e44833717342a241998db61c3c38883850df9065610d86fc827f1b6c0cd81e3033214640ca819309d64d4409f920d09ce0324048852d036e074c84781c1038d078ebb286fc838f038c29e87888383109405290e0836f066428c819b246206540c998a309d6024427688b90665066e0ca819909d648340488283003a027c81883232f0106660ca80910a7e06640cd8283003a027c42881b7065261120cdc6db03361bf20d5d845030a06720cdd2310b1e066429f8195001e0324048852d09a2066c2e78507070206ac0e9803f207602f20d5c7c7082e0ca20cdd2310b1e003c29f81950326032436d80911d6a188c36a855b0a0e43b43e381e520d906660ca819324624d542c092f4832702440c94195832a05de36d8f1d2462003c06488bf0d6e05da0cac7130db61bf406493512292260a0c9c51b2b0d03260648199002e1b6c0ca819302fa595404898290afa035471a966f001e1312064c0c9033306540c9809103324c74bed89c0833359548a894e301aa024471c40c98192065636d91848193595436d80910326032436d819302fa005cb2a8091032a066454c8ff68333064cc4b41958d1a4d520c9c6db0a323f4c83d800f0241032600b851302fa625c50d8a19143a03247da41738c0a1a42091cef90c9e0062072c2d5190232141fc8c8281870dbc0d2409380320aa2037c2170df9013e00c80b7009e0d6c00c8093018601bc33f85f90b320ce46eb406f80de006404981930816003414d81730186048c05c935906720d5c1b580e523b60244027835b032a1d240cc82cb056506661668887056e37d20cac06f0032024c0c9840b001a05cc19c835723b60d6c1068195056609da0cac29b032605cc0618019024601bc05c935901260ce42cc804b23b60dac048835b000a0b7c249831b04f6147c6448c8b21a1064e091835b009e0a520b9c06f0bb60062091c01900de030c15085da818701bc049829b0032167c014979f0af606ac061804b02460a14477821725fa4be4205800900160fdc0cc953d019e2aca061c0190052013c14d835b01860db46eb40c380de06b404980190b3e071c2378029009e030c152804b0d02429c19540c38032167c2dc809300de15ec1ad80c3024623bc0258e1b1c2a049c33197831c21048e00c835b009e00a46eb40c38032071c03785e700520dca037c04f05360d6c00c806f0185039694f85350aca1662061c35b009e030624180188127162c027835b0032120c00c858b009e0a6c1ad806f86de0302027c29b06b600642ff809302e606640ca81c103da013c2cf85990b1615fc09180e505424f643a485430dae030c1a8806f2f2e078a091c319024503960728018809f0ce4049834f06e60a6c19c81ed2dbe1204bef81c101260d3c0ca81990a5e0d6c00c94a1032612bc153819b009d0a9ea5081c7054d013e00c82a1009e1b5ca4e88e683db024c1a7852f0bfe00642c385990e5207b4a5095e1018907b62888aff0125066e28e80c48127006405b81ed0126146c00c852906b63234062409383da02442ff835b003216642c385892a66001c04981ed0bfe00642cc85870b1254cc14d819b293a1b5a0f6c5ff05360d6c00c81ed067214441b785990b160b920f6c2dd057a07b216ec2dd05360d6c00c83010cfe0a84344836d20ca02dc70a8e051b9a07f41a9430186b60efa16ec35b11860efc00c859f2fbe071c1ad94a105ba02dc153d121137e0a9c70842ed9ed61bc47b142e585a23a6a14dc29b00310b8e22c844514ad0a9e21882a720d206ea170c2a7195d0b762cf85fd2dbe161cbcf42d98122146ca8d40c18182377a0f6c5ff03d90af6005973e855f08d414e989084c31c4413042ab801e15a2149c171142d0a3e14e871c84ff0c0c2f541b184fe06420d7c62b002505060d78140803f06c400f42798b42137a085c33b0215095e3a5827c83db044400c41b383661a8420341cd83da2d9a0c4d6890dc104fe2d2876a81c3283409340c988720e2c09f80e701c2032483940e9802e24e40748189002e286400b807105ea625c50a86df302a05f40478d7681eb024422f844b200103a60c48017012203d422f80e9039a250c49f838b08962a2480680af2c520af2102cdd704f1073607a845f03120d8c1868b750556) (ReplayFast.packedGroup 6 0x4d8c463800f0122068c01684cd005e00c414784f68063024413c8464805f231c3d9935d095a12cc010809126c6068c01698150bbe0cfc0df808d043d00b62ef800f053a0cfc0b0872d086a1cac39385010c020fac016402180420184017803105420cfc14e403180c200bc01088c7001e012492492f90dfa42bc25d84ad09661b6c014833f04ca09ac036885f02c201bc11181dd1d8600540bd81f721d6122421783df106600c2037c1490f1d01260148061005e003c46385d908321bd401082110d56041c19f806d04a60584095816502ba049c42f90af082a0cd422c92a506820124533883714d10126010821b00c200bc19f806d2682094c00788c70bb210640b082110dea04ac0ae90af066a05e40b2809110be14bc13585e30736085c0248113091210bc236842d0061018601091cf0df21bfc36c821707d900be04886bf1dce00bc07f831b023a010c01b873f00c24d74014807908da01ba03cc02f0d7e03fc773811d008600dc030935d0e7e02440dd406f82c2098a030c8c70dbe1bd467c402f80421cb435f8727049e3b9c35e872b118e003c21a8091210a1cfc03082170bbe1bd403c83b108c608e4037802f05f648341308311056a33aa03cc52b07d6140423680e480df1cfc01088c701220ec42318239005e21a412981e8805f13d42778607097a00bc095806c80c31cfc010872d0d7e1c9c12786bd0e56231c007843501221bf425684b309ca140430383eb005a118c11c833b005f1b9c037402d812215da010c8c7004200b401780790dea089c0218ee500c101e637f85e3001e231c01685d908de4e9c46d9359005e0244818846d03764daa017c02d00421b6436f9035118e021403f802f00c31b6c25984ad001e024437a86bf0e5a10d4395811d01fe1804348846d020900b601086d90dbe40d425984ad118e003c016814900fe01e424d802f0dea55a494c858f0912097412d402f8dfe08647a9402d80421b6436f9035118e02449a2802d26b21bfc10985d900323d4c13881a3001e05840538187011100b601093450dbe1b6425b84b3095a12ec463800f01221bd4b74822723b6218c94c85d70b1e122c244827100da13dc20c83df02c218045308ec308ca038a010c8c701224d749d686f90dfa176401092f5005a00bc0c5821d0286084c036852f261212f4093808921ae01840ed81bb1f9108760c586fd0bb21be40999281268201b43739300831700bc9ae8021005a1be4007814900fe01e40f1849b04ae0c4c9428379007b0cfc036402f801e00849ae802d0df200f4017814900f205140f1849b043a027c04d818b1b5e01b210ed40b005f1bf42ec800f118e008437c935d054e101c35c821304e201b410e8bcf005d0a9e37e85d9001e231c01084190df24bd49ae888d0912084c036852f207640c2010d3ad0df20e6c9ca88db20621be4393872b118e003c21a872d275a0e6c9ca935d01220a9c03f81e308da5d8408e8257005206ec07f81010c0e008413142a7a75a1be41cd93951dce0a9c0a1833b0e5606fc12b874126010a9e7739281268201b40df930085371aec361840683df07bc794425b826606320acc1591cc20adc782415985720b1472a410985fe114c12d8159021225aa0eac85f142e166c0ea40c9912607f40644281801e43442ed858b0501032e90283590dbe0584095852f08e242643b48421019612244e64281966a101a086cf81002e04320c7c1110ca6236a086c15912660434362417d825603ba0b2c33b12164c2208fcc770632047a0a0c16520761404055840482070cec02b40eb8122035c0be40578502015c0758f530202050438f811d006e004c7a9831904fa0c4400c80910536217c0c79109010207cc164810304973cfc1618fa68207092c6ab8f6702063cc2125c2c3205e25f470e41418122006402b80eb02820a6c42f81f28283015c0758f530502050416d88bb1ea60c440808019001e024414d91750a96217c9e481a5010204542af82a705220a74093865508d203841259020854f0f3c10e86ac828322ec7a9831106320a0408080130032024414d91750a9604dc0d282e7022a44240a0827c8537068c104418d822a1d42075c0570b02430c4858019012203ac93583a881d700640f9885f0751015e140800f0a5a1c4c8f99149052a06347a98581222e1b24acf890b27121b1c244855d01d64c2447283152b0a0e942528057082e0f720c6c2810e260a540098019001e0a6c2c092f52b3e242c27080eb26120c4c341818d04f90a960d0878e85370a043898f53052b040418895430e9d0a069d5858100263a54861872d0c39018603083cd083a0ec213fc0a501a509ee44f8ecb0b8102a681d80a904f90636389852d0d921cec24485d48063049c048818d08d603840188d7883e709fc0f98a40822f045c52142778122309408b86ee83ff09dc138823b04ca5d940ff827b0572039c69c427b81ce222a13bc27104760994bb281ff058a0adc0738d68849b0dc411d824d03fd09261248e8e84db299400b8c1c84c702440d18ec6849f1ad41354245850a4d0c127826d048a3802127c24d200a0a1405c902f047e3e8c18c82b91fdd079621c81e484970b8c00b826284930be412582b50491091605c83191c3a0ae46fb406f9ebe0914127806e848b371c70682451bb10296052809b04ad04160828126841b)))) (q (q (ReplayFast.packedGroup 6 0x12243608ef9083501b6036808c814b023403680a181720c6404f80a0811b02340e284a1011a0ce4acf820e8143170474a408d85a20016021801900da0ce418c8313012202341bc82131172093433b86e90d2217b405096e90b6e001405b87491791028604888cb20b6067a046c04306320dbc0ac804300321ba403fc2a1005101b6021801905a21d1402182d100da006418c86ff0cee0932036c0190b861bfa021c2d104b2010c2d3818f067d010e1688259016e0b4418c88b9047500f6c22800c80675dd47ea865d0cd63f5a00dccf119920aec652400d800e02440d2800d000e45d40ea400d800e02440d0800d02360434731400d8066006c04880070342023419f803d1d9e003473182c70142036201ec0130f32436c0168dbc8037024400381a10036010c9058e63067e01b41628f268037024400381a10036482c01e815a8037024400381a100363c549ca833f002601b479180bb07fe43cc6de403388f2024400381a100fe041c05281df010e010c767801b1e2a4e5419f801300663c8c22383ff23b1010e04880070342232c02181011e0e02b4309806c815b0ae479340a580fe003474f980b0dfd003604880070342023419f80a5054a001c857800d04e50296048800703420822046c0070d7e14749ca943b0f3202ea03fc091000e06849fb8007168d01e6298801f010d01be15a82c10ce63f6a01bc17303a50086048851b0519006e2458487287602ea006c00700361b7c00686f880370244061400db156001c006816d22ea02441528ecf2896042415681fb27823532006c00722ea003436f86fd00361604c5591850b8e023c0108019038e3532010c00f067e0d344018407027e0c643a0823705be16d409c401b8d1204c2006c3391231001e010801b006e003436f9249025e01bc056800702ba0cfc2d1836f1e25001e003800d00de008400d812f01de492436f8037015a057418c833f009e095c35994d480df006c0068037000e024435f83390622068ca3c400d80360084003945d001a562c0948319215e01bc00c814d0c620dbc060406f8036001c01b8091034603c2024c0bd04f900de0249197004200dc1e24049809204ac29780070036003c36f92492f821604238922d0832032c0ae404980420ce400d872b0d7e001c0be812b0122012436f924902ba0d6419d83910ec20c6415180a525ba1bcc0b4404986721caca2e833b06320a8c3188256806f60a442f400780de006c01080370092006419c862300fe22340038e9506de236c9a285c102221bf4344920e800f01bc77c802100920ce403f97c503ae006c00c8623006e01e435580071d2901fe00d802100920064311803700de3be400786b90d82101c20c804f011a054c1b7807e811b11c400c800f022a1224046836f06d2054425a812d09360cb2046c08d046e055c2e08c76811b095c79a8695056a0cba03fc01b0042012400c862330da01fa003c1070032024400383a707b20a240da81ef1aa101260378ef900360084024833f011a075c86c920501590236024801b0042024401b92dd301601e43de808d10be029e04883a8811b0244356808d0751012600d8021012200dc96e806f1df21afc19d8ee711b60a8c38a81d90b8237bc3de80b3078900de00d802114fe01e40378ef9009253643de8e950292029c8cb8369006e342477f40378036008453f806f1df2536474a81491d72006c0108a7f1d2a00dcbb08149028a03441e840a78036008453f806f1df2536474a80372ec205240a2829101a21e0203fc04f0491012600d802114fe01fc19c833b0e2a3a3c0a4804880ff008400d8a7f1d2a01bc77c802129b21ef400d8a7f00f21aac0078091028a052401b976100fe17748c297af04a212cc26b845d067a55e40539197256206bc13f40a788f603f203fc0372ec205240a2806f1df20084a6c87bd003629fc03c86ab001e1f24bcc808b023a015436084892562106406883d104a203f400c85c102ae158a03cc06f0036008400780910db623cc9aa84c9099612c432491512612068c06a887f02ce01e4697406f805201bc00d802101224b74c05807f0db64c241d4407f80360084048806f25ba602c1d49341055201fa046c081038101fe04881272a0a0bcc14b819880df01bc19d806f0032006c0108a7f01223a540a48079075245d442f82a90d5a02fc0e04079806e051400d80210a5a1b6c37e858125ea0f42037c02100520a8c14385e480933a3c19f872b04f5006e00d801900421bfc31786f90db2473c1c680190dfe18bc7a9401b8092006c7a94049a39e012400d93aa809304f481a401b8036473c01086ff2ec6003418740319c3219ac70a402fa02219ac807401b80360cfc01086ff1d3e07fa016cf1507fe3c8a00dc021239e1be437f92130db2006c74f83ec80370ce40a797651cd20c64159833b003607b415181351ec90086010802d0dfe484c0a78219275500b6010802d005e00c4024808500de004c0369829024e01e474a86a106320c442a58f4d04ad01e6048976508da06ec80f901b0cd63f22037c33f0cae1cac030d86d094101260188021029e496c095812900da517405c8e94806300bc010809100620124969814e80930084017802d012202140ca97d30db6049c20a845906e900c6bf980fa805f00a4016d815024600849ae86d9096612b4c0a87b30bbe) (q (ReplayFast.packedGroup 6 0xa419f8161001a217c09594c7003600140f98359240a2f3c06380b702ee3234142824509061cbc140402b882a00a400980910346003442f81a5000e0a2c0f99205018e5daa014c33b012226a400980910346003442f81a5000e1f1408b400d802602440d18713034a04ac006800507e20a540a74013803600340028dbd1dd6353406d80e71c5a3bec014813b1d9e004c791979b0f421e44a09802b2d32442478f4029803636f40068d4d01ce3bec132801b0052001419f987102aa012c312872b0bf61bfc24a86af2cd209b2014c005003261c40aa813b00fe0ef200dc02d00360034002986d04d6004c7758ecf2c7e3c8ca5b8028805b61b4138401bb0da09ac00d835b0122068c003800d0206541411380ea80370d6c0028091034a006ca25827117060552014c00d1a9a004c43d8f228037414c818400d8052003400d802f02c600b4879878e805b00a4017816300360824016801b005200340178163120e004c1358035000a024401883a9196a1c7c18e848901520122018c029001a00bc0b18031013611fa018c00d206200be0168013003600bc7b382c11d6500be00d8e95001a00b41358029000a00bc79f8f4b06223d7401e8365020620547b1879d040620a2017c00d005a09ac1608e8d03ea001473e801b1d2a00a41888ea3007a0d9408188151d5a1e74414402db0da003200dc00d04e22e0cbe9867100365d9400282c5006200bc01682411f3d00be0068b832fa609c433880291d1a00bc2f24031801a09c45c197d30ce2006c16282b900523acc7f7802f867e0c74092402d801a09c45c197d30ce2006c16282b90c3e15442a78029000a003c120866b1cfa3e3c19f831d2d565d142538126801b00a400680051bbe00b4be980392eca37bc02f8e1500263864018802f1ba2082cac58e1d0dfe010c0d381491b7900be2f982030b2e0234115402d801a373416082b51b4e37dc08093c91b7900a6002835b0052013c0d8402986b60064be9803900bd006e0028fa7205e09047ec400d8036006400680291d2a058c3c7402980360cec00d8019012200a40d2800702c6078400280af0026003413e802d053a02141fa402d803203ac06b830704ed00a6014801b00260034a25810121d600b2014c01b003200349d581630411006e00680af000a120c1d0800d000a02bc20281af015e00340028483080a00a433f80f30d16196c017839f01224f6400d8243074617d41768f610ae206dc5e44029801a00140578405005206bc00d93ab0486058c767402f801a02bc002802f0906101410d868900520a8a017c005015e004c006827d043600bc02a805700760f5c0454057800a02bc009800d04fa015c3468013015e238a02bc005015e004c006827d0436024a017c005015e004c006827d04360064154868d005e015c1fe8e4480af00140578013001a09f400c821b05521a3406f8f1902c65042017c0131c92037c80f401b800a092a006c00d0072562cbb286ff005e006c01c800d0f3202bcbe9805f0032015a017c0af2fa600e402f80190036058c006958b002640bc1628eb280375f4c057803900be004c00687990059003605797d30072017c00c8005001a3bac0b18e7d058a0adc7d38f8f0032058c04881a5000e0214853801b2b250036be980af041600e402f80132eca00bc0068fcf00d23f5202fc6090065003632d820b2fa600bc7b797651f9e165c0ef80910032004c7ea800d078219a47198fc9083e11ac042840c805f5f4cbb2823f0026017c32d800d005e19ac337901f0026006404880dd1e46392420f846b010a0692017c65b047e004c04890270cda406c06e8e47083e11ac1ff83d5005d017e036823f0026025c05781df2eca024402f902701ba165c724808d045e52fc2a4902d00ca238c20f8465076616fc40687f30f2a1eac03a408d8f421e743ac87a500eb0724175829880cb004cbb297d30122524434c8347203d017e036823f2fa6082c0ef976500be62743d0879d0eb21e9414c82eb0392151c032406d847e004cbe9820b2eca3de47bd866b00d315bc02f80658be6091c1fe90bb29220ecc80d8f77039a3f2202fd765048e077c10583ff1f82403c7ba856f313a1e843ce88110f4a01a4181829880af00e40d3958b02920ffc80a82c51d49010e1628da6806700141228fd5056237ba00dc51d2f510016002833b000a006402180330122347400d40438066001400c831904b20244152403386320c4c00d8033001e001400c8043007a1b24119818d00ae09640534057a40a017c16f4033800a0c6412c8e948037001400c8043062600f43648471270e096412980572ad20192006c0332052409c3308fce800b0014006862b008500360278005863200340028f52801b0234189801b0c26163c00585e9022241942b0800d0d8e1b2c396817480370234189806d01421cb401e801b013e072ca0b942d14dd006e189808d014200f4396861506420c7c18c807528d6505c08888db194e006c0a040a1867e02360148339063201b41b782a10c46028408880a5000e1b24238832101190296829816681430ce42a892f5111a01b4150862306de0c8418c808d81a2059c244815680db0284036862b014202e404684a0814301b4021408d80da0284021406d809e01b405c80a5011a001c007833906320c4c18f811f0492046c10984710d52) (ReplayFast.packedGroup 6 0x1f4054870d00ee126c27190850d7e140404980ab09ba3a54156813c816f018c01d86cf00ed018ec4183d5007601942bc9403175a16ac04f800f01be1afc14d813d08e2018c05b40eb9ea603c45b940dfa8763d4a04fc8fd007601940d68591268e42eca4894030796027c2d582350152036409e849d213204dc05bc0b7017618ca06cc6bf055502a629484ef09e213cc2958b6505c1027e04f82150f31027ea48934711fa450434c8347023a3c62030c44f0151006600c8a248097116c02840218096019401080df00c203ac06c95e901e6027ca05950481d7012c03280df001e177c157869901d611943d9802e8097019401080610d7e0954133878516f2012ca2540df8c36003c27c4061805608d4c36802b27b200ac11a806101be06a437f40e5844e53b407940e183ae0b4c7a940dd8a0a4b02065c48f0d464242056ca1b002e00da04dc0e1002e04ea040c3df00a1004600880ac80ab45049a3404b81f21e14025404d809a165c0f3941c807f02fcad280b880730e9402840358d92017a009c01f0245001607a8051000a00e401a8080800b060c22f9141007200d4049845f000a4d9402083a52a990016009960f00a200e401a801d0126117c29f84e9266600143418581057e06ac0d98edf1d29004eb078051007200d400e801b00260a740904013807200d40094039807e117cafe8519268e026c028803900aa0a7406e80f280ab039410b8004807f00fc01a8183019500e6afe84e908be015421483ad0071015602a80398072026c01a845f0116086410a8698813757f428c934708be0e94b07976507b500feafe8519268e13a401f92d11e9a583a01fc45f007e00d4c368d0304ce0d2a01fc03f08be61b405e82670136040200cc01917e5051600c81b882830064a63413f80320a4a09ec019070d04ee00c863c824b006443b40ff8032490a07cc0190345039600c82a2818b006415440bb80320672054c0191479024600c8b9e811f00644c3408380322a7a02ec01906c1013e00c8ba6806b57f401a805d0cf6117c027405d806a19ec22f84e9084e0eb428d854530be450402e808302924b82041c21901064eaa02ec45f006a19ec11e8f4d09d2109c1d6985f0d12022c04780392fb2017405c40838bbe08646c08e94809f617c02891412c5202a201ac45f006a558c02891412c520012024c81d044203ca01ac03500922e0c0414049b0da159a01ac45f009216842b39141112e00d4027808f053a060c05c404f88be151429f814909d24eac74a9333036500d6024856708be450444b96550a5206b447786970c8e135423a804f0a8a039486b87af0db21b8c3758034809f00e498580e48093117c024804f11de00e434b85f901761662027c049009e19fc2fc80b901f20242027c45f009d012622f858b0092013e11e86972942013a024c58b0cfe012205dc0ff046902462cc8529046a146c062408388be450444b986d046a09bc34b80830a8a340c4c68619024a3a5492494468107117c8a08897306d02068368f4d0306024a01bc019173500d60738122804300840178019006e08d401586bf0042046c926808f046200d47c08082806b493405d811b006a005c074894b076a29a44d380908043008411a8037005629fc09d80928043006401b823500561afc35e800f1df203cc01092dd30163b9c0ec8080827708d401586bd0d6e3be402d4037801e08d42ef84f9053a00da09cc3e300a104d60428050804b0094011412383d6048a098c70d0149049611381492755048e00c8ba2824301cc079411f8c2200ca028c05100322e6208ec019034903ce00c829081bb01cc00d4031803200c2054c0a900360ee40164035823a003c3cd86db003e14b44248851308a1914320918526aa1be42ef867b006a11cc090811f02363a5407980dd0a3e56aa08fc6f9006a11dc08f8e9516f202fa08fc0191d3e078c96e402f803200ba08ec00f0db6132437e411980322e2208bc12f02520aca08ac0191351044600c8a168133006404c40618092018205bc19f0051006600c8065816e61b403440438066019432e8042821b5ba40a19122800b0014167406f800a01ba01bc005006d042600281f081f3001407c4105800a1f6a081c005199d0406002822c81ff001436640fd800a05aa07dc0050c2d03ce00281bc81e3001416b4023800a008a077c0050e0903ae002855881cf0014bf34053800a014a072c005023102c600280b081c700140c440df800a375a06ec0050da9036600286d281af00147ca40d1800a561a065c00503a5031e002848c81870014c0340c1800a4f1205fc005050502ee00295ce8173001410240b3800a103a057c00519e902b60028734815300147fd40a7800a1ce2052c0050e6d02860028cbc812f00147ad4093800a064200ec005003902460028e96811b00147404083800a34ea03fc00518d901d60028f4280db00147db4069800a3802032c0052005017e002900880af001471c404f800a523a025c0050e1a05840fc4001800a0002024c0052c6d010e0029006807b00147de40358b0206ca019c005200900c60029664805f0694014402d800a4002009c0052f5a00140cd8012805700143994029800a3c3200dc0051ae1004e0028082801b50b42634007876648ca002c01b0026001400c836f009e00ca002c0130122068c0d280070056))) (q (ReplayFast.packedGroup 6 0x11c4245811308d2157c902804e802f026c940807d00aa048c0a99345002d015617b8086809f03ac9d54001800a026c02780a30001013e00180050136027c234868b01c9007600e95010171011e2c48dbe8077000c002809b013e100a00dc02b19c5001601d80050052047407c812b003601140a7401b80760014014811d01f204ac001801b006e08a45788399008e1a1414e83ad0a9e155c2c680cd02be0384033403b8052001408e8003007605249d5858d0731011e1cc854f2536006c0018037053a03cc04581d9019100de0018046803716241cc4013991a31cc06d8c98800b000c00d8047000a004c04c84310712182c2c4839901520114905910302461aac00380368037004c04c800508620e24142801b0c1616241cc80a9008a482c88181230d5600da00dc2d90009004e89d80058006004c04c80050036011c2b383990012002c020803b009d006e009809900060a7434680f300e6006c01d840280370e64053858d0a3245cc00d91a702922b9a027c0d30111011e05f801d0082516a01bc5b3166214ea009c047009e006c0388013073200240058041008a01a406d803700ad004e32d854f0aa216242c180430e4219442d98012809f14f447e868f0b1a039c05a40478032011c01d83990b12047a023c019023e57442c483990012002c0208045016200de067814b0105003604880d500ad000e2c88047073201542188003001a00641c4805300964d1c04c804f003e048c02d80370fde18440bf404f81320064027805b852e047c13484ce809f013c38d803680ab0154001c02f000615343cc8591008e0e6402d9085016602d637f812281671e642c880470732016c03dd08501cd016e09a925b029e12ec37e80b480071e642c88047073204d4001812300b21bfc842825e80070c0c00680190d621e642c88047073204d40d6811505e2593408c87f924b61f348b490851176000c02d822500f6027c04c844d2045016e0e781d10936016c05982d301c5000e00680190712070c001931b0131021637d80850979018602980988007000c03040b5800603da048c0030af9023e001813e810f000c50a4083800624e203cc003144d018e0018a1c806b000c4ee40178452016404090850df5001e00180068023000c0884007852e0442001c003002e023c0318011001e001c06883090245000e01a80630022001c298856b01ae021c00780630326121400140358022018c01a8197010500d6008917300c5001e03180110a3214a400c8515000e0264308803502461fbc019883f12ea566c3be8978806b01e40314007800e004405a8123006a0244041c063002e02b40f280828123018c28c921d0616024205ac0630a32005c05681e501064874047830505de03ccc0a8118806b03b40314007806a018c00280990032004428c8611006601e4acd96812206001ca99403580c6001404c80190022146400785290a62012c01c8611010e00ccac8968112ea13f406f4011802200d404c806300f2048c46292190fc620ec3f7403580c614c40088087003e006431d86ab0326182c46280b5021e004404c851500c6005c22880d92a7a012c01a80ad02460f9c00f91f5009e125c1034035821e130cc1d911e8023018c298801700f2021c389801101fe00d2078c0050131024600b808f05fa0462031c01700c60242077c0530a7d037e242842681bb019410040d9889661ea035c4bf01b9000e032800280c701ac03140d18a720e3a065c065227502de03285aa815701942bc408b8766022a054c3b30729029e1d9839680a30f8402840a388ba014204fc3d300a1026e1ea8050810b0f24028407d878e014203dc5e100a101de032800301a1018e298803080b3178c028405388c20142011c7010e060064008c0650c190036006859121764d1c0d680650f321744011400d8b224d1c0d680650046011ca01805900a600440068799044a074409e405980ca1afc03d4053808e1644a01806504d204c2015c09b024d00460068047268e42ec2c894030022469c35d81ad00ca053c3f68129022e042c26e40258a5a1b9425e4011a68e011c2c8940305d242ec70981ad00ca421402c8011050a00ac05385ab004a4c34155402b828613c438580cb00ed00969a381ad0b2201940158025024601640a280f8805700441428059268e011c2c8940305d2384c0d680650a5200ac0868022805701940069085005609d4008828507f6014a008c059028642140238591280606b40089085008e1644a0181ad00ca018c03dc0fd0df501de086846e80c7019403182690055018eab3812280b34d1c023859128060ba409981ad268e063484280470b22500c17490bb001a01940a884b500b2018c05382690f12028c45e4063a68a43fc09181ad0e161c24247966880b3011c2c89403210a019413a8076801b00ec02c800d0b224d1c85d9403010a0ba2006c05911fa00ec032807d210a16343679403073a02141ea80f30e1a003411a9141068e018c7b0400d801e01ec04f814d08e212d40068129041a024a04fc08501e611c40a381411d82041203ec05911fa019401585ab0af208d45d69883092202141ea814901e603643198123068e0bb4031c1fd2035016601d809f00b20e742c6811b2755016603180f3013e23f493d80590209018e28e8471001e018c04f803b00ca03bc14e80b707aa) (q (ReplayFast.packedGroup 5 0x25400780030002006428d870d014a02ac06e87f08003005438c800b0006019400b8033000a048c00086ab003620f4411800d0b621c6401e9249001201bc04b4001800e017c000800927563d4c8e79034800301b408482c50586000404680752a665aaa002c7190dda1ac4002805e8007025408a8003002600b2001c003005203e408e812b0a5e1fc402c8135029e019400e8051027212dc25590850109007600e800100720202001c01f0005007600e80028037183c00140098012000a003c007000500160028002802f0a5c00140158c22000a009c4590005003633c800280171144001c011001a0454001800b0031000e0068115000601e40148015032e020c00985190036450407880ad07ce008428993b105ea000404395330d564cc43af4015801a045407880ad0872000c03c8171006a024406a8e4500c2002c1938018801b003429883030246005c00c800311f201e2006c0870a620c0c09180170032003428497470ff245a40b7400d80f2000e0068413018e030c1ae84a301f64c0c119800301a60054aa1400d806203c400640218046026200fc65b0451007632d8468803703bc04c401780420262009c0e90131002e06580988013196cac440078cb65642002c65b2b35000e32480988003005c002800100a60264025809f0006001c004800b0caa44dc93880188017001400080530132027c00380428013014c04c804b0a7a02ec02180c10ca9001e0018017000a0004025805300fa001c4c180470caa00942d2913723be061405d4007803609bc2c48003000a00040298017009614a404d8431005214f405d860b0132001c00780ad001200ac03c86751afe386c40f80db2ee5002603b85350302434a001c01b000a0004025809b08e20024000800500a611c4025809f0136000c0058573053e0e74a7d80270126028405792830206013403f400b80561954688400984de53fc004800b01a6004a00dc0050002014c04c80070096027c04d8003009200dc017801f095a11c400e92832526006a017c5890a5200fc0209501017a027428c8974803f000400280530132001c025801f0c7600acc1c401f800a000401b80b70a36005c025852900061c948b6801f017602e40b09560802f00140008053013e026c001801701e60314a76401f808202f404e965e802f0004002804b00a6027c03e809b0006005c091850f04460354048801f097604bc09692a12e8200ac725401f80f6053a00bc529003e00ac32a850f01aa02440478e3b192e0174092950e80030014001803b000203cc01b829d005e0454008801701f204ac04d814f001e03e4297807d0712041c022806b00c6) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38533 : (runProg 6 (evenMask 217) (s38533,get4 s38533 0) p38533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h28 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u28 Z1006 28),(R Z5085 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u38 Z1964 38),Z5705,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2718 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z182,(R Z4154 u78 78),Z182,Z182⟩,⟨Z1146,Z5198,Z1146,Z1146⟩,⟨Z2178,Z6074,Z2178,Z2178⟩,⟨Z2872,(R Z7229 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),Z4504,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R Z5328 u23 23) u87 87),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 Z2328 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,(R Z7347 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z753,Z4964,Z753,Z753⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5505,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z7569 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R (R Z7841 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1038,Z1038⟩,⟨Z2035,Z5778,Z2035,Z2035⟩,⟨Z2771,(R Z7054 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z4226,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1245,(R (R Z5226 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u43 Z2221 43),Z6218,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4679,Z512,Z512⟩,⟨(R u93 Z1501 93),Z5377,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6717,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7392 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4998,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z5547 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z6910,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3521,Z7628,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,(R Z5154 u78 78),Z1099,Z1099⟩,⟨Z2057,Z5809,Z2057,Z2057⟩,⟨Z2815,Z7159,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4299,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5270,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2244 43),Z6326,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,(R (R Z7298 u16 16) u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),(R Z4914 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R (R Z5419 u23 23) u87 87),Z1572,Z1572⟩,⟨(R Z2483 u108 108),(R Z6764 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3234 u64 64),Z7423,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,Z5043,Z932,Z932⟩,⟨Z1859,(R (R Z5574 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,⟨Z3641,(R (R Z7672 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R Z5178 u78 78),Z1130,Z1130⟩,⟨Z2092,Z5870,Z2092,Z2092⟩,⟨Z2844,(R Z7186 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4400 u23 23) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1408 u92 92),Z5295,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2311 45),Z6476,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4934,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1623 u87 87),Z5453,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2515 113),Z6821,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R (R Z7478 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z990,(R Z5063 u78 78),Z990,Z990⟩,⟨(R Z1888 u108 108),Z5667,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2673,Z6971,Z2673,Z2673⟩,⟨Z3708,(R (R Z7722 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1016,(R Z5093 u78 78),Z1016,Z1016⟩,⟨(R u38 Z1969 38),Z5756,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2731,Z7018,Z2731,Z2731⟩⟩,⟨⟨(R Z189 u72 72),(R Z4168 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1213 8),Z5206,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2200,Z6094,Z2200,Z2200⟩,⟨Z2879,Z7235,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z471 26),Z4556,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R (R Z5335 u23 23) u87 87),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u45 Z2332 45),Z6658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z767,(R (R Z4970 u23 23) u87 87),Z767,Z767⟩,⟨Z1731,(R (R Z5522 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z6889,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7847 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5128 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2044,Z5783,Z2044,Z2044⟩,⟨(R Z2781 u102 102),(R Z7062 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4245,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5232 u23 23) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2225 43),(R Z6236 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z7283,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1507 93),Z5381,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6725,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3201,Z7399,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5012,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5553 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6917 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3547,(R Z7634 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨Z1107,(R Z5159 u78 78),Z1107,Z1107⟩,⟨(R u38 Z2061 38),Z5842,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2821,(R (R Z7169 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z309 8),Z4352,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1360,Z5274,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2995 u90 90),(R Z7302 u16 16),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z602,(R Z4919 u78 78),Z602,Z602⟩,⟨Z1591,(R (R Z5425 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z6771 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3250,Z7432,Z3250,Z3250⟩⟩,⟨⟨(R Z958 u23 23),Z5048,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1866,(R (R Z5578 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2660,Z6942,Z2660,Z2660⟩,⟨Z3656,(R (R Z7677 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨Z1134,(R Z5182 u78 78),Z1134,Z1134⟩,⟨(R (R Z2099 u72 72) u102 102),Z5972,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2852,Z7191,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4414 u23 23) u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,Z5300,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3045 107),(R Z7330 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4940,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1653,Z5478,Z1653,Z1653⟩,⟨(R u113 Z2519 113),Z6837,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R (R Z7487 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u28 Z994 28),(R Z5068 u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u45 (R u38 Z1899 38) 45),Z5674,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2677,Z6976,Z2677,Z2677⟩,⟨Z3715,(R (R Z7726 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R (R Z7829 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1022,(R Z5099 u78 78),Z1022,Z1022⟩,⟨Z2020,Z5768,Z2020,Z2020⟩,⟨(R u38 Z2748 38),(R (R Z7026 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4188 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1218 8),Z5213,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2204 u108 108),(R Z6108 u16 16),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2888 u128 128),Z7244,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z481,Z4584,Z481,Z481⟩,⟨(R u93 Z1493 93),(R (R Z5339 u23 23) u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),(R Z7377 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z775,(R (R Z4975 u23 23) u87 87),Z775,Z775⟩,⟨Z1772,(R (R Z5528 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6898,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,(R Z7598 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5135 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2049,Z5788,Z2049,Z2049⟩,⟨(R Z2785 u102 102),Z7112,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z4252,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u93 Z1299 93),Z5249,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2235 107),(R Z6272 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2959 26),Z7288,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4732,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1516 93),Z5405,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,Z6736,Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5020,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5558 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2628,(R (R Z6923 u16 16) u30 30),Z2628,Z2628⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3918 u23 23) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,(R Z5163 u78 78),Z1122,Z1122⟩,⟨(R u38 (R u8 Z2065 8) 38),Z5851,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨(R Z2835 u87 87),(R Z7175 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z348 u72 72),Z4368,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u28 Z1369 28),Z5279,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u43 Z2252 43),(R Z6368 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,(R Z7307 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4923 u23 23) u87 87),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u93 Z1602 93),(R (R Z5429 u23 23) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2507 113),Z6781,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3261 u128 128),Z7442,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z971,Z5053,Z971,Z971⟩,⟨Z1873,(R (R Z5582 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2664,(R (R Z6958 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3677,Z7682,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4128 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1138,(R Z5187 u78 78),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6012,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4476,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5307,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u109 Z2320 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u28 Z3067 28),(R Z7337 u16 16),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4949,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1672 u92 92),Z5493,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2524 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R Z7534 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R u28 Z998 28),(R Z5072 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1939 u102 102),Z5687,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2682 49),Z6987,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R (R Z7731 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,Z7834,(R u65 Z27 65)⟩,⟨Z1031,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z2026,Z5774,Z2026,Z2026⟩,⟨Z2756,(R (R Z7033 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4200 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1223 u23 23),Z5220,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z6166 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u128 128),(R Z7259 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1497 93),Z5358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4992,Z813,Z813⟩,⟨(R Z1780 u102 102),(R (R Z5542 u23 23) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2588 49),Z6904,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R (R Z7617 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),(R Z5150 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 (R u8 Z2053 8) 38),Z5799,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨Z2801,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u38 Z267 38),Z4268,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5255,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7293 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1549 93),Z5410,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6753,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3209,Z7417,Z3209,Z3209⟩⟩,⟨⟨Z921,Z5028,Z921,Z921⟩,⟨Z1850,(R (R Z5570 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2648,(R Z6927 u16 16),Z2648,Z2648⟩,⟨Z3619,(R Z7656 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4068 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R Z5174 u78 78),Z1126,Z1126⟩,⟨(R u8 Z2069 8),Z5856,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2839 u87 87),(R Z7181 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4384 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1400,Z5283,Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7316 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4930,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1610 93),Z5449,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2511 113),Z6794,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,(R Z7459 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z985 u87 87),(R Z5057 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1882,(R (R Z5586 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2669,Z6965,Z2669,Z2669⟩,⟨Z3684,(R (R Z7687 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z175,(R Z4142 u78 78),Z175,Z175⟩,⟨Z1142,(R Z5191 u78 78),Z1142,Z1142⟩,⟨Z2155,Z6052,Z2155,Z2155⟩,⟨(R Z2866 u64 64),Z7223,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1421 28),Z5311,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2324 109),(R Z6588 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7341 u16 16),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4954,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5500,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,(R (R Z7560 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1002,(R Z5079 u78 78),Z1002,Z1002⟩,⟨(R u38 Z1955 38),Z5697,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2708 113),(R Z7002 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3759,(R Z7777 u30 30),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u28 Z1007 28),(R Z5086 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u38 Z1965 38),Z5706,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2719 113),Z7010,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,(R Z4156 u78 78),Z183,Z183⟩,⟨Z1147,Z5199,Z1147,Z1147⟩,⟨Z2180,Z6078,Z2180,Z2180⟩,⟨Z2873,Z7231,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R (R Z5330 u23 23) u87 87),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨Z2329,Z6630,Z2329,Z2329⟩,⟨(R u45 Z3108 45),(R Z7349 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z755,Z4965,Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5506,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6885 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,Z7574,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7842 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2038,Z5779,Z2038,Z2038⟩,⟨Z2773,(R Z7055 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z231 65),Z4232,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5229 u23 23) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2222 43),Z6220,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2930 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4688,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1503 93),Z5378,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6719,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4999,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u43 Z1801 43),(R (R Z5548 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),Z6913,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3525,(R (R Z7629 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5155 u78 78),Z1101,Z1101⟩,⟨(R u8 Z2058 8),Z5810,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2816,Z7160,Z2816,Z2816⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4304,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5271,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2245 43),Z6328,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,(R Z7299 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z592,(R Z4915 u78 78),Z592,Z592⟩,⟨Z1578,(R (R Z5421 u23 23) u87 87),Z1578,Z1578⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6766 u16 16),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R Z3235 u64 64),(R Z7425 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z5045,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1862,(R (R Z5575 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2653,Z6935,Z2653,Z2653⟩,⟨Z3652,Z7673,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z5179 u78 78),Z1131,Z1131⟩,⟨(R Z2096 u102 102),Z5871,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2846,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4404 u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1409 u92 92),Z5296,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2312 45),Z6482,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),(R Z7325 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4935,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1625,Z5474,Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z6824,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R (R Z7482 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z991 28),(R Z5064 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1889 u108 108),Z5669,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2674,(R Z6973 u30 30),Z2674,Z2674⟩,⟨Z3710,Z7723,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R (R Z7807 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1018,(R Z5095 u78 78),Z1018,Z1018⟩,⟨Z1996,Z5757,Z1996,Z1996⟩,⟨Z2734,(R (R Z7021 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z190 u72 72),(R Z4172 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),Z5207,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2201,Z6096,Z2201,Z2201⟩,⟨Z2882,Z7236,Z2882,Z2882⟩⟩,⟨⟨Z472,Z4568,Z472,Z472⟩,⟨(R u28 Z1430 28),(R (R Z5336 u23 23) u87 87),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2333 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),(R (R Z7368 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z772,(R (R Z4972 u23 23) u87 87),Z772,Z772⟩,⟨(R u38 Z1742 38),(R (R Z5525 u23 23) u87 87),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2555 113),(R Z6892 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R (R Z7848 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5129 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2046,Z5784,Z2046,Z2046⟩,⟨Z2782,(R Z7065 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),Z4246,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1253 u72 72),(R (R Z5233 u23 23) u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2232 107),(R Z6248 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z7284,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4712,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1513 93),Z5384,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6727,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R Z7402 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5554 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6918 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3551,Z7638,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z5160 u78 78),Z1108,Z1108⟩,⟨(R u38 (R u8 Z2062 8) 38),Z5843,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨Z2827,(R (R Z7171 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z341,Z4356,Z341,Z341⟩,⟨(R u28 Z1361 28),Z5275,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2249 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2996 u90 90),(R Z7303 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4920 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5426 u23 23) u87 87),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3255,(R (R Z7433 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R Z959 u23 23),Z5049,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1867,(R (R Z5579 u23 23) u87 87),Z1867,Z1867⟩,⟨Z2661,Z6944,Z2661,Z2661⟩,⟨Z3671,Z7678,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4120,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1135,(R Z5183 u78 78),Z1135,Z1135⟩,⟨(R Z2100 u72 72),Z5984,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,(R Z7193 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4416 u23 23) u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5301,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u109 Z2316 109),Z6510,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4942,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1654,Z5480,Z1654,Z1654⟩,⟨(R u113 Z2521 113),(R Z6849 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,(R (R Z7488 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z995,(R Z5069 u78 78),Z995,Z995⟩,⟨(R u109 Z1930 109),Z5675,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,Z6978,Z2678,Z2678⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7831 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1025,(R Z5101 u78 78),Z1025,Z1025⟩,⟨Z2021,Z5769,Z2021,Z2021⟩,⟨Z2749,Z7027,Z2749,Z2749⟩⟩,⟨⟨Z194,Z4192,Z194,Z194⟩,⟨Z1219,Z5215,Z1219,Z1219⟩,⟨(R Z2205 u108 108),Z6112,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2889,Z7246,Z2889,Z2889⟩⟩,⟨⟨Z489,Z4586,Z489,Z489⟩,⟨(R u93 Z1494 93),Z5353,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7379 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,(R (R Z4976 u23 23) u87 87),Z776,Z776⟩,⟨Z1777,(R (R Z5529 u23 23) u87 87),Z1777,Z1777⟩,⟨Z2575,(R (R Z6900 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3496,(R Z7601 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z5136 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2050 38),Z5796,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2786 u102 102),(R (R Z7117 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4258 u23 23) u87 87),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1304 u90 90),Z5251,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2236 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2962 26),(R (R Z7289 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4904 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1517 93),Z5406,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2456 u64 64),(R Z6739 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3206 u128 128),Z7411,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5023,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R Z5566 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2645,(R Z6924 u16 16),Z2645,Z2645⟩,⟨Z3615,(R (R Z7642 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1123,(R Z5164 u78 78),Z1123,Z1123⟩,⟨Z2066,Z5853,Z2066,Z2066⟩,⟨(R Z2836 u87 87),(R Z7176 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4374 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1397,Z5280,Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3005 43),(R Z7308 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4925,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1604,(R (R Z5430 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6788,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3262 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z982,Z5054,Z982,Z982⟩,⟨Z1875,(R (R Z5583 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2665,Z6959,Z2665,Z2665⟩,⟨Z3680,Z7683,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4132 u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1139,(R Z5188 u78 78),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),Z7215,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4478,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u28 Z1418 28),Z5308,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2321 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),(R Z7338 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z724,Z4950,Z724,Z724⟩,⟨(R (R Z1673 u92 92) u128 128),Z5494,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z999,(R (R (R Z5074 u23 23) u78 78) u87 87),Z999,Z999⟩,⟨(R u38 Z1949 38),Z5691,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u49 Z2688 49),Z6988,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3735,(R (R Z7732 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R (R Z7836 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1034,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1034,Z1034⟩,⟨Z2028,Z5775,Z2028,Z2028⟩,⟨Z2762,(R (R Z7035 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z4216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,Z5221,Z1238,Z1238⟩,⟨(R u43 Z2214 43),(R (R Z6168 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,(R Z7261 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4620,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1498 93),Z5361,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7388 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z822,Z4993,Z822,Z822⟩,⟨Z1781,(R (R Z5544 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2591 49),Z6905,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,Z7619,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5151 u78 78),Z1095,Z1095⟩,⟨Z2054,Z5805,Z2054,Z2054⟩,⟨Z2804,Z7149,Z2804,Z2804⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4280,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 Z1315 26),Z5256,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2240 107),Z6304,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,(R Z7294 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z559,(R Z4909 u78 78),Z559,Z559⟩,⟨(R u93 Z1554 93),Z5411,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6755 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),Z7419,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z922,Z5039,Z922,Z922⟩,⟨Z1853,(R (R Z5571 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2649,(R Z6928 u16 16),Z2649,Z2649⟩,⟨Z3620,(R Z7658 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R Z5175 u78 78),Z1127,Z1127⟩,⟨Z2080,Z5864,Z2080,Z2080⟩,⟨Z2840,(R Z7183 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4388 u23 23) u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨(R u45 Z2308 45),Z6452,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3031 107),(R Z7318 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z627 45),Z4931,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1611 93),Z5450,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z986,(R Z5058 u78 78),Z986,Z986⟩,⟨(R Z1884 u108 108),Z5663,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2670,Z6967,Z2670,Z2670⟩,⟨Z3686,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z176,(R Z4144 u78 78),Z176,Z176⟩,⟨Z1143,(R Z5192 u78 78),Z1143,Z1143⟩,⟨Z2175,Z6054,Z2175,Z2175⟩,⟨Z2867,Z7225,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1422 28),Z5312,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2325 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z749 u16 16),Z4960,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5502,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R (R Z7563 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u28 Z1003 28),(R Z5082 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u38 Z1956 38),Z5699,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2712 113),(R Z7003 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3760,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1008,(R Z5087 u78 78),Z1008,Z1008⟩,⟨(R u38 Z1966 38),Z5707,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2720 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z187,(R Z4162 u78 78),Z187,Z187⟩,⟨Z1201,Z5202,Z1201,Z1201⟩,⟨Z2198,Z6086,Z2198,Z2198⟩,⟨Z2876,Z7233,Z2876,Z2876⟩⟩,⟨⟨Z455,Z4510,Z455,Z455⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (R Z5333 u23 23) u87 87),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 Z2330 45),Z6638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3117 45),(R Z7351 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z756,(R (R Z4967 u23 23) u87 87),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5507,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6886,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,Z7576,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7843,(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2041,Z5780,Z2041,Z2041⟩,⟨Z2775,(R Z7056 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z4234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5230 u23 23) u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2223 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4696,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1504 93),Z5379,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3189,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5000,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5549 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z6915,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,(R (R Z7631 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5156 u78 78),Z1102,Z1102⟩,⟨(R u8 Z2059 8),Z5811,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2818,(R (R Z7162 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4312,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5272,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2246 43),Z6332,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,(R Z7300 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z593,(R Z4917 u78 78),Z593,Z593⟩,⟨Z1579,(R (R Z5422 u23 23) u87 87),Z1579,Z1579⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z6767 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨(R Z3236 u64 64),Z7429,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z5046,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,(R (R Z5576 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2654,(R Z6937 u30 30),Z2654,Z2654⟩,⟨Z3653,Z7674,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z5180 u78 78),Z1132,Z1132⟩,⟨(R (R Z2097 u72 72) u102 102),Z5872,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2847,Z7189,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4408 u23 23) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1410 u92 92),Z5298,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),Z6484,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),(R Z7327 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4936,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u28 Z1630 28),Z5476,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2517 113),Z6825,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,Z7484,Z3392,Z3392⟩⟩,⟨⟨Z992,(R Z5066 u78 78),Z992,Z992⟩,⟨Z1890,Z5670,Z1890,Z1890⟩,⟨Z2675,Z6974,Z2675,Z2675⟩,⟨Z3712,Z7724,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R Z7822 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1019,(R Z5097 u78 78),Z1019,Z1019⟩,⟨Z2017,Z5758,Z2017,Z2017⟩,⟨(R u38 Z2737 38),Z7023,(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z191,(R Z4176 u78 78),Z191,Z191⟩,⟨Z1216,(R (R Z5208 u23 23) u87 87),Z1216,Z1216⟩,⟨(R Z2202 u108 108),(R (R Z6098 u64 64) u128 128),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2885,(R (R Z7237 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z475 26),Z4572,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1432 28),(R (R Z5337 u23 23) u87 87),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z6688 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z773,(R (R Z4973 u23 23) u87 87),Z773,Z773⟩,⟨Z1755,(R (R Z5526 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6895,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7850 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1065 u23 23),(R Z5131 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2047,Z5786,Z2047,Z2047⟩,⟨(R Z2783 u102 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z244,Z4247,Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z5234 u23 23) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2233 107),(R Z6252 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R (R Z7286 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z547 107),Z4716,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1514 93),Z5397,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,Z7406,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5555 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6919 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3608,Z7639,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z5161 u78 78),Z1111,Z1111⟩,⟨(R u38 Z2063 38),Z5849,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2830,(R Z7173 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z344,Z4364,Z344,Z344⟩,⟨(R u28 Z1362 28),Z5276,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2250 43),Z6356,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2997 u90 90),(R Z7305 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4921,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u93 Z1599 93),(R (R Z5427 u23 23) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3258 u128 128),Z7438,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z960,Z5050,Z960,Z960⟩,⟨Z1869,(R (R Z5580 u23 23) u87 87),Z1869,Z1869⟩,⟨Z2662,(R (R Z6945 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3672,Z7679,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4122 u78 78),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1136,(R Z5184 u78 78),Z1136,Z1136⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5994 u30 30),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2856,Z7196,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4420 u23 23) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5302,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z7332 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4946,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨Z2522,(R Z6850 u30 30),Z2522,Z2522⟩,⟨Z3399,Z7507,Z3399,Z3399⟩⟩,⟨⟨Z996,(R Z5070 u78 78),Z996,Z996⟩,⟨(R u109 Z1931 109),Z5678,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,Z6980,Z2679,Z2679⟩,⟨Z3719,Z7728,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R (R Z7832 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1027,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1027,Z1027⟩,⟨Z2022,Z5770,Z2022,Z2022⟩,⟨(R u38 Z2750 38),(R (R Z7030 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1220 8),Z5218,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2206,Z6152,Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u93 Z1495 93),Z5354,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z6709 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z809,(R (R Z4977 u23 23) u87 87),Z809,Z809⟩,⟨(R Z1778 u102 102),(R (R Z5530 u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6901 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,(R Z7603 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z5137 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2051 38),Z5797,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2787,(R Z7138 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R (R Z4260 u23 23) u87 87),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5252,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2237 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u26 Z2965 26),(R (R Z7291 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4905 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1518 93),Z5407,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),(R (R Z6747 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),Z7412,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u26 Z894 26),Z5024,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1840,(R (R Z5567 u23 23) u87 87),Z1840,Z1840⟩,⟨Z2646,(R Z6925 u16 16),Z2646,Z2646⟩,⟨Z3617,(R Z7653 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,(R Z5172 u78 78),Z1124,Z1124⟩,⟨(R u8 Z2067 8),Z5854,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2837 u87 87),(R Z7177 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4376 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1398,Z5281,Z1398,Z1398⟩,⟨(R u45 Z2300 45),(R Z6416 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R Z7309 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨Z1605,Z5445,Z1605,Z1605⟩,⟨(R u113 Z2509 113),Z6789,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z7456 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z983 u87 87),Z5055,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R (R Z5584 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2666,Z6960,Z2666,Z2666⟩,⟨Z3682,(R (R Z7684 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4134 u23 23) u78 78) u87 87),Z161,Z161⟩,⟨Z1140,(R Z5189 u78 78),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),Z7216,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4480,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u28 Z1419 28),Z5309,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2322 109),(R Z6582 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R Z7339 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z746 u16 16),Z4951,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5495,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,(R (R Z7551 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u28 Z1000 28),(R Z5076 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u38 Z1950 38),Z5692,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2694 49),Z6990,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3756,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,Z7837,(R u65 Z29 65)⟩,⟨(R Z1036 u92 92),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2029,Z5776,Z2029,Z2029⟩,⟨Z2764,(R (R Z7036 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z4218,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1240,(R (R Z5223 u23 23) u87 87),Z1240,Z1240⟩,⟨(R u43 Z2216 43),(R Z6170 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2921 113),(R Z7262 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4676,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1499 93),Z5362,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z6715 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7389 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4996,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1782 u102 102),(R (R Z5545 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),Z6906,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R (R Z7622 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R Z5152 u78 78),Z1096,Z1096⟩,⟨Z2055,Z5806,Z2055,Z2055⟩,⟨(R Z2809 u23 23),Z7152,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4292,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1316 26),Z5257,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6314 u30 30),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2983,(R Z7295 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z565,(R Z4911 u78 78),Z565,Z565⟩,⟨Z1560,Z5413,Z1560,Z1560⟩,⟨Z2476,Z6762,Z2476,Z2476⟩,⟨Z3211,Z7421,Z3211,Z3211⟩⟩,⟨⟨(R Z930 u90 90),Z5041,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1856,(R (R Z5572 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2650,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2650,Z2650⟩,⟨Z3633,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R Z5176 u78 78),Z1128,Z1128⟩,⟨Z2081,Z5865,Z2081,Z2081⟩,⟨Z2841,(R Z7184 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4396 u23 23) u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1404,Z5293,Z1404,Z1404⟩,⟨(R u45 Z2309 45),(R Z6458 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4932,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1614 93),Z5451,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2513 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R (R Z7467 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1885 u108 108),Z5665,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2671,Z6969,Z2671,Z2671⟩,⟨Z3688,Z7713,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z177,(R Z4150 u78 78),Z177,Z177⟩,⟨Z1144,(R (R Z5194 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2176,(R Z6066 u30 30),Z2176,Z2176⟩,⟨Z2869,(R (R Z7226 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),Z4500,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1423 28),(R (R Z5313 u23 23) u87 87),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2326 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7344 u16 16) u30 30),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z750,Z4961,Z750,Z750⟩,⟨Z1678,Z5503,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R Z7566 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u28 Z1004 28),(R Z5083 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u38 Z1959 38),Z5700,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2713 113),(R Z7005 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R Z7782 u30 30),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u28 Z1009 28),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u38 Z1967 38),Z5754,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2726 113),Z7016,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4166 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨Z2199,Z6088,Z2199,Z2199⟩,⟨Z2878,Z7234,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨(R u28 (R u26 Z1428 26) 28),(R (R Z5334 u23 23) u87 87),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6650 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z758,(R (R Z4969 u23 23) u87 87),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5508,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6888,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R Z7577 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R (R Z7845 u64 64) u128 128),Z35⟩,⟨(R Z1041 u92 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2043,Z5781,Z2043,Z2043⟩,⟨Z2778,(R (R Z7059 u16 16) u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z4240,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5231 u23 23) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4704,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1506 93),Z5380,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6724,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3191,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5001,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z5550 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3546,(R (R Z7632 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5158 u78 78),Z1105,Z1105⟩,⟨(R u38 Z2060 38),Z5813,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2819,(R (R Z7166 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u26 Z1327 26),Z5273,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2247 43),Z6336,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2994 u90 90),(R Z7301 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z596,(R Z4918 u78 78),Z596,Z596⟩,⟨Z1582,(R (R Z5424 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7430,Z3237,Z3237⟩⟩,⟨⟨(R Z957 u23 23),Z5047,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1864,(R (R Z5577 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2659,Z6940,Z2659,Z2659⟩,⟨Z3654,Z7675,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,⟨Z1133,(R Z5181 u78 78),Z1133,Z1133⟩,⟨(R (R Z2098 u72 72) u102 102),Z5960,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2850,Z7190,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4412 u23 23) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1411 u92 92),Z5299,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3044 107),(R Z7328 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4938 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5477,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R (R Z7485 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z993,(R Z5067 u78 78),Z993,Z993⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5671,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2676,Z6975,Z2676,Z2676⟩,⟨Z3713,Z7725,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R Z7826 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1021,(R Z5098 u78 78),Z1021,Z1021⟩,⟨Z2018,Z5759,Z2018,Z2018⟩,⟨(R u38 Z2746 38),Z7024,(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4184 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1217 8),Z5210,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2203 u108 108),(R (R Z6100 u64 64) u128 128),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2887 u128 128),Z7242,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u26 Z478 26),Z4576,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u28 Z1433 28),(R (R Z5338 u23 23) u87 87),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2335 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z774,(R (R Z4974 u23 23) u87 87),Z774,Z774⟩,⟨Z1771,(R (R Z5527 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6897,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R Z7587 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z7851 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1067 u29 29),(R Z5133 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2048,Z5787,Z2048,Z2048⟩,⟨(R Z2784 u102 102),(R Z7109 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5248,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2234 107),(R Z6270 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,Z7287,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z548 107),Z4720,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1515 93),Z5402,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,Z7409,Z3204,Z3204⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5018,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z5557 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6920 u16 16),Z2626,Z2626⟩,⟨Z3613,Z7640,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5162 u78 78),Z1114,Z1114⟩,⟨(R u38 (R u8 Z2064 8) 38),Z5850,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2834,(R Z7174 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4366,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u28 Z1365 28),Z5278,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2251 43),(R Z6366 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2998 u90 90),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4922,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1601 93),(R (R Z5428 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2506 113),Z6779,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3260 u128 128),Z7440,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z970,Z5052,Z970,Z970⟩,⟨Z1870,(R (R Z5581 u23 23) u87 87),Z1870,Z1870⟩,⟨Z2663,(R Z6950 u30 30),Z2663,Z2663⟩,⟨Z3675,(R (R Z7681 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4124 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1137,(R Z5185 u78 78),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,Z7200,Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4474,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5306,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u109 Z2319 109),Z6520,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u28 Z3061 28),(R Z7335 u16 16),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z696 u30 30),Z4947,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1665,Z5491,Z1665,Z1665⟩,⟨(R u49 Z2523 49),(R Z6851 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,(R (R Z7511 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u28 Z997 28),(R Z5071 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z1936 109),Z5679,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2680,(R (R Z6981 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3721,(R (R Z7729 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,Z7833,(R u65 Z26 65)⟩,⟨Z1028,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1028,Z1028⟩,⟨Z2025,Z5771,Z2025,Z2025⟩,⟨(R u38 Z2754 38),Z7032,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u1 Z200 1),Z4196,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1221 8),Z5219,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2212 43),Z6158,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u128 128),(R Z7258 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4604,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1496 93),Z5357,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7384 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z810,(R (R Z4978 u23 23) u87 87),Z810,Z810⟩,⟨(R Z1779 u102 102),(R (R Z5531 u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),Z6902,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R Z5148 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2052 38),Z5798,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2795,(R Z7139 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z4266,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5253,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2238 107),Z6296,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,(R (R Z7292 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z557 107),(R Z4906 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1547 93),Z5409,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6748 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R Z7414 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z906,Z5027,Z906,Z906⟩,⟨Z1849,(R (R Z5569 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2647,(R Z6926 u16 16),Z2647,Z2647⟩,⟨Z3618,(R Z7654 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R Z5173 u78 78),Z1125,Z1125⟩,⟨(R u8 Z2068 8),Z5855,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2838 u87 87),(R (R Z7179 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4382 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1399,Z5282,Z1399,Z1399⟩,⟨(R u45 Z2301 45),Z6436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R Z7315 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4928,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1608,Z5447,Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R Z7457 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z984 u87 87),Z5056,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1879,(R (R Z5585 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2667,(R Z6962 u30 30),Z2667,Z2667⟩,⟨Z3683,(R (R Z7686 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4136 u23 23) u78 78) u87 87),Z165,Z165⟩,⟨Z1141,(R Z5190 u78 78),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6044,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7218 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4492,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u28 Z1420 28),Z5310,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2323 109),(R Z6584 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7340 u16 16),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4952 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u128 128),Z5499,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,(R (R Z7556 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1001,(R Z5078 u78 78),Z1001,Z1001⟩,⟨(R u38 Z1953 38),Z5693,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u49 Z2700 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3758,(R Z7776 u30 30),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7839 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2032,Z5777,Z2032,Z2032⟩,⟨Z2769,(R Z7053 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4220,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R (R Z5225 u23 23) u87 87),Z1242,Z1242⟩,⟨(R u43 Z2217 43),(R Z6172 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2924 113),(R Z7263 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4677,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1500 93),Z5373,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6716,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4997,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1784,(R (R Z5546 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6908 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3519,(R (R Z7626 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R Z5153 u78 78),Z1098,Z1098⟩,⟨(R u8 Z2056 8),Z5807,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2810 u23 23),(R (R Z7157 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4296,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u26 Z1317 26),Z5268,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2243 43),(R Z6316 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,(R Z7296 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u28 Z579 28),(R Z4912 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5415,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z5042,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1858,(R (R Z5573 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2651,Z6933,Z2651,Z2651⟩,⟨Z3639,Z7661,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z5177 u78 78),Z1129,Z1129⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨Z2843,(R Z7185 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4398 u23 23) u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1407 u92 92),Z5294,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6460 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),(R Z7320 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4933,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,Z5452,Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R Z6820 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z7475,Z3337,Z3337⟩⟩,⟨⟨Z989,(R Z5061 u78 78),Z989,Z989⟩,⟨(R Z1887 u108 108),Z5666,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2672,(R (R Z6970 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3707,Z7718,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z181,(R Z4152 u78 78),Z181,Z181⟩,⟨Z1145,Z5196,Z1145,Z1145⟩,⟨Z2177,(R Z6068 u30 30),Z2177,Z2177⟩,⟨Z2870,Z7227,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5324,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u109 Z2327 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z7345 u16 16),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z752,Z4963,Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5504,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,Z7567,Z3458,Z3458⟩⟩,⟨⟨Z1005,(R Z5084 u78 78),Z1005,Z1005⟩,⟨(R u38 Z1962 38),Z5701,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2714 113),(R Z7007 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7784 u30 30),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38533 ok38533)
