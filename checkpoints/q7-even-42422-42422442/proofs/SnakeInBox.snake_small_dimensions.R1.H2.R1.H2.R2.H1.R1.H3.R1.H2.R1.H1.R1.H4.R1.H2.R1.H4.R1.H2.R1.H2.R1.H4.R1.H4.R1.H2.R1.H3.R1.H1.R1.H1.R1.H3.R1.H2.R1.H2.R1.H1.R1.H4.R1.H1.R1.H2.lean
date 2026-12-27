import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s35592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1062952877965000844) (lf 927847087629516840) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071971074416623758) (lf 8560036922513145774088) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826438291535) (lf 936852087995236394) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 9371900852629469298742) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 1062952875548573708) (lf 974919) (lf 974919)) (node (lf 68727597867061) (lf 1098992666072973368) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10738630792) (lf 116561118781524) (lf 10738630792) (lf 10738630792)) (node (lf 106115691421857) (lf 9298113888429124780108) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 10738630676) (lf 1925283) (lf 1925283)) (lf 1040507)) (node (node (lf 22542605918217) (lf 1008905279020367900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747652) (lf 116011094638640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803301) (lf 8560081973902582349860) (lf 136905372803301) (lf 136905372803301)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228210703) (lf 9372062974519473537064) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192781) (lf 104462731952136) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712696983758) (lf 1062946276330897456) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9887797112474035109892) (lf 136352529055772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796951) (lf 1117002671636545608) (lf 31339772796951) (lf 31339772796951)) (node (lf 614427) (lf 747685508603494414) (lf 614427) (lf 614427)) (node (lf 136905641205973) (lf 1062977068025610344) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12819062927) (lf 138551351337084) (lf 12819062927) (lf 12819062927)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 936830091722686484) (lf 16443580645) (lf 16443580645)) (lf 139104664527037)) (node (node (lf 57727649128457) (lf 113262583201820) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 1728568) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 1098981674178215972) (lf 1925227) (lf 1925227)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 12953460905) (lf 7822338320538517733428) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353737) (lf 81373255860236) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 114361021104176) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435940873) (lf 105565196288035) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220161190) (lf 1008922877649223764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 7674611224670521081870) (lf 16980386013) (lf 16980386013)) (node (lf 8121147447) (lf 8707908152260916215888) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1098994316951322636) (lf 5302198343) (lf 5302198343)) (node (lf 108203214782563847118569510) (lf 792724804620124198) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 140204578824383)) (node (node (lf 8560081976655523119240) (lf 1080976068271767580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871749) (lf 15570985064) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 7674638259462424887334) (lf 68727060930661) (lf 68727060930661)) (lf 3473723))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 1089970077883973778) (lf 954868686333313078) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544182333624451366932) (lf 8560054939110678544396) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085497268139327664) (lf 9002866889763781591090) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 945853788618653843) (lf 954863187500105782) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953559221) (lf 7822338331533634011208) (lf 12953559221) (lf 12953559221)) (node (lf 15101198496) (lf 9529917454) (lf 15101198496) (lf 15101198496)) (lf 66528306077753)) (node (node (lf 3691323431) (lf 1135043458626453624) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 950357388916310052) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 12751994942) (lf 66528037642341) (lf 66528037642341)) (lf 3424519)) (node (node (lf 12684976269) (lf 1144037459110920220) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 6493893499862860808200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 12617826342) (lf 16175177957) (lf 16175177957)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 4228259883) (lf 1116998271979421736) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412365) (lf 8781415865796572561416) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 114360618450986) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403029131) (lf 12885188636) (lf 10403029131) (lf 10403029131)) (node (lf 103915996881045) (lf 9371954895824997842998) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 107761535320076) (lf 1728711) (lf 1728711)) (node (lf 68727329169461) (lf 15838576696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 123158188548192) (lf 1269787) (lf 1269787)) (node (lf 106115624304800) (lf 9372081008709192351820) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069)) (lf 16980599027)) (node (node (lf 57727649128487) (lf 1144013269854748700) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044949476249731208) (lf 116010422566962) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899561) (lf 7674647265562168016932) (lf 136904835899561) (lf 136904835899561)) (lf 3473693))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 7449600039) (lf 8855256909476329340980) (lf 7449600039) (lf 7449600039)) (node (lf 6510223433) (lf 8781713103371979554824) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 936852088397889584) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 878301994170105896) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 954875284074168396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 10738581518) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 15839232108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12751945870) (lf 139650862964862) (lf 12751945870) (lf 12751945870)) (node (lf 112713432342661) (lf 950340894362599432) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 12617678868) (lf 15906676933) (lf 15906676933)) (lf 1139548161054572732)) (node (node (lf 97318121824421) (lf 136352327729180) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 1540179) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 8781587017975575740452) (lf 7315742763) (lf 7315742763)) (lf 3522863))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131954281685160) (lf 9371900851529957670964) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898670284) (lf 6493992581253686394892) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074449) (lf 8781713125362212110384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219405) (lf 918841538447507508) (lf 5436219405) (lf 5436219405)) (node (lf 66524279119913) (lf 1144030866470584404) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 93468018163726) (lf 794719) (lf 794719)) (node (lf 7986798647) (lf 8781713142954398154832) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348921001831055364) (lf 1008922871206674499) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302181895) (lf 116011094360078) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 11141382182) (lf 15638257831) (lf 15638257831)) (lf 140204511707326)) (node (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 16376291444) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148749317144652) (lf 96768163708966) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3547567))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 31339638579221) (lf 1135012671428460598) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 7231916387398939181068) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 130853829984306) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 1080963977066709046) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551351550132) (lf 8265069196502723313736) (lf 138551351550132) (lf 138551351550132)) (node (lf 106994141370981130044981282) (lf 12617629710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 13872496543862660726840)) (node (node (lf 88859811120682653817520134) (lf 918826688060915740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 1071972720797663268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 15839002732) (lf 66528037642281) (lf 66528037642281)) (lf 3293453)) (node (node (lf 11879620749) (lf 1144050653250650140) (lf 11879620749) (lf 11879620749)) (node (lf 100948774286038799349235726) (lf 8781289765007005958152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 8707908129171172032550) (lf 139104127590605) (lf 139104127590605)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 3288653839) (lf 9371900844932887904296) (lf 3288653839) (lf 3288653839)) (node (lf 62127843434569) (lf 8781442887394336833544) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 129753781469226) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476787339) (lf 109964249595932) (lf 11476787339) (lf 11476787339)) (node (lf 846776247694688404) (lf 9298276005921082507318) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288981) (lf 8707908114877520871436) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 1062953978281427006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279038238836817932) (lf 131954281570416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 581699) (lf 9298167936022699835476) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 846773496901402644) (lf 7047258149) (lf 7047258149)) (lf 1144052860663513322)) (node (node (lf 31339370061861) (lf 954863182198259740) (lf 31339370061861) (lf 31339370061861)) (node (lf 5167996939) (lf 1098994319501459506) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 855774093315080228) (lf 132506789159081) (lf 132506789159081)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567661961254) (lf 927847088434823220) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 123709085573325) (lf 6124958620587021942796) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695761) (lf 12617908272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 647183) (lf 954855490918711336) (lf 647183) (lf 647183)) (node (lf 105015642841255) (lf 1135019269169315916) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 8707800055974254477374) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15101075617) (lf 1080973872671359048) (lf 15101075617) (lf 15101075617)) (node (lf 125908377247941) (lf 950340894631034892) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 129752305074196) (lf 15369543845) (lf 15369543845)) (lf 2089087)) (node (node (lf 128104984289447) (lf 954873077803057180) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 14161526846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 130852890460196) (lf 16846282987) (lf 16846282987)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 7717969971) (lf 9371954894725486215220) (lf 7717969971) (lf 7717969971)) (node (lf 680003) (lf 747674507715854348) (lf 680003) (lf 680003)) (node (lf 132507057856689) (lf 103366038847538) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023082331226124) (lf 1116991674574110772) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1405189058262892584) (lf 1144037463540351072) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401457315920) (lf 8560081961807954444302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712130743) (lf 8781713156148537688168) (lf 16712130743) (lf 16712130743))) (node (node (lf 11342749829) (lf 1117009268907638868) (lf 11342749829) (lf 11342749829)) (node (lf 13490512007) (lf 950349691261059092) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 11812470832) (lf 16577781927) (lf 16577781927)) (lf 3227907)) (node (node (lf 128654337392778) (lf 1008922871206674460) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306960629957) (lf 6493884492663606050824) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 103365233541158) (lf 139104396091627) (lf 139104396091627)) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (node (lf 64324987412501) (lf 7822338321638029361206) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 8781442889593360089100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 134153036005432) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 109964250579016) (lf 14295408787) (lf 14295408787)) (node (lf 1040447) (lf 8855446071655795523656) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 8707908115977032499214) (lf 1876163) (lf 1876163)) (lf 16712122612)) (node (node (lf 819747502366670982) (lf 1116985074618007580) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 110514274869385) (lf 855775194236043302) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 747687701855387684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440913)) (node (node (lf 15906250893) (lf 8855247895680004816936) (lf 15906250893) (lf 15906250893)) (node (lf 131405666967755) (lf 6493992579054663139336) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368016167116) (lf 7674638261661448142890) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 7449485327) (lf 9371954888128416448552) (lf 7449485327) (lf 7449485327)) (node (lf 7583965263) (lf 9127264264) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374758) (lf 97868346441776) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 123156241842204) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 927851487286640712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967257) (lf 9003074034455920082956) (lf 8120967257) (lf 8120967257)) (node (lf 134706483601589) (lf 1044949475376562256) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156132597465100) (lf 136352328081528) (lf 156132597465100) (lf 156132597465100)) (node (lf 1663171) (lf 9372062998708729348180) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 7674647256766074994708) (lf 7852564549) (lf 7852564549)) (lf 208915598884972)) (node (node (lf 57728185999397) (lf 1135007169977434140) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 116012436029496) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1098968476816965668) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 401449) (lf 1116998272784728116) (lf 401449) (lf 401449)) (node (lf 132506252353743) (lf 8559928838321111941132) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 107763951239216) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739465) (lf 1116985077504344104) (lf 1006739465) (lf 1006739465)) (node (lf 104465887019174) (lf 1080977173152399438) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056347) (lf 8707610878401625505806) (lf 2056347) (lf 2056347)) (node (lf 9298276040562678857908) (lf 127556503011396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 950367282910494732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 90170691354660) (lf 7047274535) (lf 7047274535)) (lf 14093884494345342271550)) (node (node (lf 128104447385737) (lf 1135017065582231580) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531386380) (lf 14161576004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15772246187) (lf 93469628776486) (lf 15772246187) (lf 15772246187)) (lf 3211577))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 133602810945683) (lf 9372080995515052818484) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728659) (lf 8560036924712169029644) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 936852088532107314) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422724115) (lf 105565330628662) (lf 3422724115) (lf 3422724115)) (node (lf 1414197357364789274) (lf 1135043458425127032) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 15101296848) (lf 846774596010393614) (lf 15101296848) (lf 15101296848)) (node (lf 17114783927) (lf 130857722298476) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369412773) (lf 1144030866671910996) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 1071972719723921428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 127554087092280) (lf 62129454243913) (lf 62129454243913)) (lf 3318163)) (node (node (lf 15906250923) (lf 1144030862041055260) (lf 15906250923) (lf 15906250923)) (node (lf 8117504253868195217548) (lf 8781280757807751200776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 11140530214) (lf 16980484331) (lf 16980484331)) (lf 3457353))) (node (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 8855364996966898057270) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 1062926485121597452) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 12751192120) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 112163273834572) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 8855365009061525962828) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 129751902421006) (lf 1892547) (lf 1892547)) (lf 2056315)) (node (node (lf 1035927981061849222) (lf 105565196288028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 14161330214) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 846770199440212004) (lf 132506789404841) (lf 132506789404841)) (lf 3178773)) (node (node (lf 15906349197) (lf 8855256902879259574312) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 6272640657369000624136) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 97867943788586) (lf 69826572574799) (lf 69826572574799)) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877562298508) (lf 954868685393788968) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1071970524325265550) (lf 8781397851398063046664) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 12617859114) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033271307) (lf 107214463729692) (lf 5033271307) (lf 5033271307)) (node (lf 99517816152213) (lf 8855446061760190873654) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 12617613324) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 13959299128) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1310868) (lf 116561118134339) (lf 1310868) (lf 1310868)) (node (lf 106115691323553) (lf 9371900864724097204300) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990851) (lf 6567779561946705330196) (lf 1990851) (lf 1990851)) (lf 1007731)) (node (node (lf 57727112241189) (lf 1080962874132037660) (lf 57727112241189) (lf 57727112241189)) (node (lf 936859236700815496) (lf 950363986791481392) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789388489) (lf 96768029491236) (lf 132506789388489) (lf 132506789388489)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 7449600043) (lf 864791196093300788) (lf 7449600043) (lf 7449600043)) (node (lf 6510223437) (lf 114358336749576) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 1071953475719856176) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 138549404860444) (lf 13758472331) (lf 13758472331)) (node (lf 34638441930791) (lf 1135017070146060360) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007643) (lf 765699907113009166) (lf 1007643) (lf 1007643)) (node (lf 136905641205941) (lf 1071984267280367720) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10738679950) (lf 138551351017539) (lf 10738679950) (lf 10738679950)) (node (lf 97926681115943859833552900) (lf 9372081019704308629600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1098959680723943444) (lf 15638241477) (lf 15638241477)) (lf 139104664395965)) (node (node (lf 57728185999369) (lf 116561118134300) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 116012436914256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 12617809956) (lf 7449976939) (lf 7449976939)) (lf 3408175))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 16174686377) (lf 9298077846437966217268) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 747685508469276684) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 8707908134668730171440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5436219407) (lf 105565197197364) (lf 5436219407) (lf 5436219407)) (node (lf 31339772813353) (lf 1080980471687282772) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 8560054940210190172174) (lf 14832804045) (lf 14832804045)) (node (lf 8523800691) (lf 8781695128555888640080) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351717) (lf 1144027568137027662) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 950340894765252622) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 91270202982438) (lf 16040927463) (lf 16040927463)) (lf 140204310388927)) (node (node (lf 1044928033423917192) (lf 1135019264605519900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1099008065611399276) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 8560081975002093977638) (lf 68727060930637) (lf 68727060930637)) (lf 3506491))) (node (node (node (lf 891803995215036551) (lf 3187075) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1089971177395601554) (lf 1008911881861857334) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308436063486623764) (lf 8781415867995595816972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1990771) (lf 114361155321906) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 8265060189303468556360) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 855787292823371790) (lf 843877) (lf 843877)) (lf 13872496543863466164312)) (node (node (lf 56628540153895) (lf 810740295393411100) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 116009483042852) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 13154648132) (lf 62129454227529) (lf 62129454227529)) (lf 3490055)) (node (node (lf 15906349227) (lf 1135039055815114780) (lf 15906349227) (lf 15906349227)) (node (lf 1695823) (lf 846754804398145544) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 104464745218086) (lf 139104396091597) (lf 139104396091597)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 3288686607) (lf 1135012670488936488) (lf 3288686607) (lf 3288686607)) (node (lf 62127843434573) (lf 846773496096096264) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 8707908131370195288106) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476770955) (lf 12886237212) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460773) (lf 9150666024534118629430) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 8781587004781436207116) (lf 2023635) (lf 2023635)) (node (lf 112434676557187077582389300) (lf 15972810808) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 237595) (lf 123158187999299) (lf 237595) (lf 237595)) (node (lf 106115624206496) (lf 8855446074954330406990) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 9002749779680795328532) (lf 7315726437) (lf 7315726437)) (lf 16980599019)) (node (node (lf 31338833174537) (lf 105565330522140) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 950367285460631602) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 9002812838871671652388) (lf 128108474212521) (lf 128108474212521)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 7449403407) (lf 9371765743541136310324) (lf 7449403407) (lf 7449403407)) (node (lf 7583965257) (lf 129751499767816) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 1044938479454978096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723147) (lf 105564391890984) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 1008918479602712652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 6493992582353198022670) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 15973449838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1581217) (lf 139650862661699) (lf 1581217) (lf 1581217)) (node (lf 125908377215173) (lf 116007603994632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901)) (lf 1139548160517701820)) (node (node (lf 92919941079177) (lf 138551351017500) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1728700) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235)) (lf 3309875))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 7674584201973245181964) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 129754184122416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219401) (lf 927848737702264884) (lf 5436219401) (lf 5436219401)) (node (lf 1405154423445291048) (lf 1080987068757049440) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 778319) (lf 846773496498749454) (lf 778319) (lf 778319)) (node (lf 16712130803) (lf 129756331606096) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912794631) (lf 950363984509779982) (lf 6912794631) (lf 6912794631)) (node (lf 16577847527) (lf 792727003643379754) (lf 16577847527) (lf 16577847527)) (lf 140204243271870)) (node (node (lf 352267) (lf 1080977167783411740) (lf 352267) (lf 352267)) (node (lf 130306960662733) (lf 5239505895649074839560) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788193594314408012) (lf 801731996895559718) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178821))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864371) (lf 1144019870683217974) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 7674638245168773726220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 134152364916786) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 1080971125167358006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 8855365006862502707272) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 104463134605326) (lf 1892581) (lf 1892581)) (lf 13872496542763149099064)) (node (node (lf 100616656707719) (lf 954855485616750620) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 1098994318561935396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 15973220462) (lf 62129453998121) (lf 62129453998121)) (lf 3326221)) (node (node (lf 15906250917) (lf 1144052852273938460) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929465358) (lf 78074452492296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 8781695105466144456742) (lf 16980484325) (lf 16980484325)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 7449485351) (lf 8855446054063609479208) (lf 7449485351) (lf 7449485351)) (node (lf 5436465225) (lf 96766150443016) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 130853293113386) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476885643) (lf 113262784528412) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574692) (lf 9372062982216054931510) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973385289) (lf 8781695091172493295628) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 12752224318) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156132597514260) (lf 131954281152579) (lf 156132597514260) (lf 156132597514260)) (node (lf 614467) (lf 9371954912317672259668) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 96766955749396) (lf 7852630117) (lf 7852630117)) (lf 2072701)) (node (node (lf 26940786647049) (lf 1008906378532012060) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 14161428530) (lf 7181295691) (lf 7181295691)) (node (lf 136904835670185) (lf 882795691481956388) (lf 136904835670185) (lf 136904835670185)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567661961230) (lf 954868686199095348) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 132505178595533) (lf 6272532573176966791180) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 8781505959779352690736) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 954870334661230632) (lf 13892706443) (lf 13892706443)) (node (lf 135802505322675) (lf 1144026468424073292) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728667) (lf 6494001589552452780046) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 114361960628286) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 87970326142988) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 130851816718356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544902529118)) (node (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 950373883738456132) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 134151425392676) (lf 16040943819) (lf 16040943819)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 9372026952319524274228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 846767998806310924) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 936846584397103154) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226120) (lf 1116999922052169780) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4228276267) (lf 1117024661869101168) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401457315920) (lf 8707655914397899292686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114783987) (lf 129757942218856) (lf 17114783987) (lf 17114783987))) (node (node (lf 15369314469) (lf 1135023665269669972) (lf 15369314469) (lf 15369314469)) (node (lf 15503843527) (lf 950367283447365652) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 103366039699506) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 11879669925) (lf 1080980466318344220) (lf 11879669925) (lf 11879669925)) (node (lf 121509793800333) (lf 846753704886501384) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 855775192826708006) (lf 132507057873101) (lf 132507057873101)) (lf 3342661))) (node (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 31339638464533) (lf 8855355989767643299894) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 96766418878476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1540152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925125) (lf 112163071557667) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 9372062992111659581512) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 8781695092272004923406) (lf 1876131) (lf 1876131)) (lf 136905708437736)) (node (node (lf 1035927981128999074) (lf 1134999473395925020) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 950363986120392742) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 846768000416923684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457297)) (node (node (lf 12684927117) (lf 9150395800859894513704) (lf 12684927117) (lf 12684927117)) (node (lf 131405666967751) (lf 738665109437841416) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 4228210727) (lf 9150666016837537234984) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395977) (lf 936852085713534984) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 103365904629808) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1946263563) (lf 123158389325852) (lf 1946263563) (lf 1946263563)) (node (lf 1098981675319459988) (lf 954873085050912840) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901705) (lf 129751768203276) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 1062963873886077008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805797007) (lf 136352327729219) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 9002812830075578630164) (lf 7852564517) (lf 7852564517)) (lf 139105067245805)) (node (node (lf 57727112224777) (lf 1144014369366392860) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 127557509644344) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 11006312484) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 1135012671294242868) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 8707502790911056789516) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225344864161882050265136) (lf 8560226095687728234544) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3288457229) (lf 1116999921246863400) (lf 3288457229) (lf 3288457229)) (node (lf 135252682399922) (lf 1117005970171428942) (lf 135252682399922) (lf 135252682399922)) (node (lf 1126020867216195738) (lf 8781397854696597929998) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 950373879980359692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 103365100175396) (lf 7986864231) (lf 7986864231)) (lf 115457101795695841518534718)) (node (node (lf 128104984289417) (lf 1144024264971190300) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124497688531337228) (lf 1062965524495695952) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224444023324234301610) (lf 792724797640802342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277113))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 819754100241744018) (lf 900825490804768822) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 8781397853597086302220) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 1071960077353467954) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 107215270101046) (lf 10403094675) (lf 10403094675)) (node (lf 1414197357364723738) (lf 1144050657679884408) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 123709823778976) (lf 8781451897892126474254) (lf 123709823778976) (lf 123709823778976)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369281669) (lf 1135030264486920288) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 14161182740) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1310776) (lf 62129454243881) (lf 62129454243881)) (lf 3326211)) (node (node (lf 12684976293) (lf 1080987063388209180) (lf 12684976293) (lf 12684976293)) (node (lf 8707800064226900869260) (lf 76974940848136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 855787294433984550) (lf 15906726093) (lf 15906726093)) (lf 3490121))) (node (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741530132) (lf 8265096208204882935862) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729111) (lf 9395699724) (lf 729111) (lf 729111)) (node (lf 68727329415253) (lf 13153894456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175943) (lf 113262583898190) (lf 3691175943) (lf 3691175943)) (node (lf 17114325175) (lf 8265096220299510841420) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 130851414065166) (lf 1892515) (lf 1892515)) (lf 8523849851)) (node (node (lf 1384489) (lf 900818886352863260) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 14161362986) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 93469494558756) (lf 136904835915977) (lf 136904835915977)) (lf 3227925)) (node (node (lf 846773498378748044) (lf 9150404808059149271080) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074416656582) (lf 6494001586253917896712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523751535) (lf 103365501976618) (lf 8523751535) (lf 8523751535)) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1062952877964951692) (lf 1008911880922333224) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 104465013653546) (lf 8523735119) (lf 8523735119))) (node (node (lf 5033517067) (lf 100066497314844) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573477) (lf 9150593966940080570422) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 7674701295563557027852) (lf 974871) (lf 974871)) (node (lf 66528305913909) (lf 15570108472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1212552) (lf 116561320345684) (lf 1212552) (lf 1212552)) (node (lf 869299194305052832) (lf 8855446073854818779212) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990819) (lf 738671706507608084) (lf 1990819) (lf 1990819)) (lf 1007723)) (node (node (lf 31339370061863) (lf 1116991671687872540) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044945627757707400) (lf 950373882396278832) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 801730897383931940) (lf 132506789388457) (lf 132506789388457)) (lf 3391773))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 7449436175) (lf 7527091336166825705524) (lf 7449436175) (lf 7449436175)) (node (lf 7583965261) (lf 8781695088973470040072) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 11811618864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472325) (lf 138551552344092) (lf 13758472325) (lf 13758472325)) (node (lf 34638307680295) (lf 1144024269400817736) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844098957338) (lf 792721504877281294) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136905641074869) (lf 15570796648) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12751995034) (lf 138551552901244) (lf 12751995034) (lf 12751995034)) (node (lf 117111747322053) (lf 9372081032898448162936) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9932570644) (lf 15638241445) (lf 15638241445)) (lf 1139548161054703836)) (node (node (lf 89464347826477860678582280) (lf 123158187999260) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 130856045215854) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 104464611000356) (lf 8255283307) (lf 8255283307)) (lf 3440943))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 9371864822732938641460) (lf 16174817457) (lf 16174817457)) (node (lf 1008921229322191048) (lf 882793497290637324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 8781695110963702595632) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288440841) (lf 105565196410932) (lf 3288440841) (lf 3288440841)) (node (lf 66524279136309) (lf 1117009268706312276) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 8707628892800135020558) (lf 16980353237) (lf 16980353237)) (node (lf 8523800679) (lf 9003056057440805912656) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773132748219717271556) (lf 1008922871206674467) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528711) (lf 950349690858405902) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 1044926383753330726) (lf 16577798375) (lf 16577798375)) (lf 140204511772910)) (node (node (lf 1044931881915957384) (lf 1144026463994478620) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 121510062301381) (lf 15839420524) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630988) (lf 8707655927592038826022) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1080969475899916342) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 93467883945996) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 127555295051826) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1008906383028650038) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123837) (lf 8855355999663247949896) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 936852086116188174) (lf 876645) (lf 876645)) (lf 13872496543863466164280)) (node (node (lf 3691307015) (lf 819747494782369820) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485877828) (lf 950373881590972452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 13959954512) (lf 66527500738633) (lf 66527500738633)) (lf 3293449)) (node (node (lf 15906201741) (lf 1144046255204073500) (lf 15906201741) (lf 15906201741)) (node (lf 61028331806735) (lf 8559928836122088685576) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 107763280150566) (lf 16980517101) (lf 16980517101)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 7449485355) (lf 1144019869743693864) (lf 7449485355) (lf 7449485355)) (node (lf 5436465229) (lf 8560081958509419560968) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 8781695107665167712298) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624254603) (lf 12885450780) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 9298239977124063477814) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 9002947933666353479692) (lf 2023623) (lf 2023623)) (node (lf 112434528969722038816768052) (lf 16375513144) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269907) (lf 123158390112352) (lf 1269907) (lf 1269907)) (node (lf 106115489988768) (lf 8855446078252865290324) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852597349) (lf 90169885884436) (lf 7852597349) (lf 7852597349)) (lf 17114816755)) (node (node (lf 57728185999399) (lf 900819985864507420) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 950373882530496562) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 97867541135396) (lf 136905372803273) (lf 136905372803273)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 7449600015) (lf 900825490670551092) (lf 7449600015) (lf 7449600015)) (node (lf 7584096337) (lf 130851011411976) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913457) (lf 1071960077219250224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122887) (lf 107215269986344) (lf 122887) (lf 122887)) (node (lf 93696104730989123407757334) (lf 1080976073640771660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 846766899428884494) (lf 1810587) (lf 1810587)) (node (lf 134705544077493) (lf 16376103028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843361) (lf 139651064529022) (lf 1843361) (lf 1843361)) (node (lf 117111478853765) (lf 1044951121154342920) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 114359142055956) (lf 16443547845) (lf 16443547845)) (lf 9335178535360133824700)) (node (node (lf 128104447402149) (lf 139650862661660) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 1540191) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898653896) (lf 90169349013516) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 130853695766576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023080049508360) (lf 1008905283517022260) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1405189058262908980) (lf 1117015865776078944) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1040479) (lf 7231916388498450808846) (lf 1040479) (lf 1040479)) (node (lf 17114800375) (lf 130855843250256) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348927598900822020) (lf 1080980469741125716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893181639) (lf 1071972719321268238) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 11409817642) (lf 16040911047) (lf 16040911047)) (lf 1148555360443678910)) (node (node (lf 876587) (lf 1135020364117164060) (lf 876587) (lf 876587)) (node (lf 121510062301325) (lf 6124949611188743929864) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590604) (lf 846774597621006374) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195205))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 29140480991253) (lf 8265042165009354391606) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 8560081960708442816524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846348531) (lf 127555966140472) (lf 16846348531) (lf 16846348531))) (node (node (lf 10182981059645083369476) (lf 109964048269347) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 8265096218100487585864) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8781587005880947834894) (lf 1925349) (lf 1925349)) (lf 136905775554793)) (node (node (lf 127005875314855) (lf 1008898681950502940) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 14161313828) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 16375873652) (lf 66527500509225) (lf 66527500509225)) (lf 3375377)) (node (node (lf 12685025421) (lf 864790095776350248) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929432590) (lf 10738532360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 8781713119864653971494) (lf 15906676941) (lf 15906676941)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 4228259855) (lf 9150593959243499175976) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192783) (lf 103363220275208) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 134151828045866) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624500363) (lf 116559171977244) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 9372080996614564446262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901717) (lf 127552744914956) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 936856487249707076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 156132597514252) (lf 131954483134576) (lf 156132597514252) (lf 156132597514252)) (node (lf 1614019) (lf 9150666041026793046100) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 801722101290909716) (lf 7315693637) (lf 7315693637)) (lf 1711436586065756268)) (node (node (lf 57727649128485) (lf 1080963973643681820) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 14161510456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 936838887815708708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567661928462) (lf 1008911881727639604) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573321) (lf 6493893502061884063756) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 104465416306736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706439) (lf 1008898686447255592) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 954876383585796174) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 846767998940528654) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 130854635290686) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 954875282128011340) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 950356287794053132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455)) (lf 14093884496544902398014)) (node (node (lf 97318121808009) (lf 1080973869248479260) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1062965523690389572) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6494019617145101828134) (lf 16040943787) (lf 16040943787)) (lf 3522871))) (node (node (node (lf 79187223900077411688054791) (lf 3375481) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100617462112403) (lf 9298276004821570879540) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 7010510422517748121612) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 1098976173398360114) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1225023082331209736) (lf 105565330522147) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1414164371210584090) (lf 1135039060378615920) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 193520556818520) (lf 8781442890692871716878) (lf 193520556818520) (lf 193520556818520)) (node (lf 16577880247) (lf 130857453863016) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517145063557) (lf 1135023667417153620) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 1044951121959649300) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 11946688562) (lf 1908841) (lf 1908841)) (lf 3260675)) (node (node (lf 12685025451) (lf 1117009263874179100) (lf 12685025451) (lf 12685025451)) (node (lf 130305886822541) (lf 8559919828922833928200) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177963) (lf 936839987327336486) (lf 16175177963) (lf 16175177963)) (lf 3408201))) (node (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 9298077847537477845046) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 97865930522636) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 936853181466918968) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 112163072270412) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 7822347340931912024140) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 127552879132686) (lf 1925351) (lf 1925351)) (lf 16712122600)) (node (node (lf 1035920284480454790) (lf 1144006672784883740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 950373881725190182) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 8560036937906308562980) (lf 136905372803303) (lf 136905372803303)) (lf 3490065)) (node (node (lf 15906349221) (lf 864791195287994408) (lf 15906349221) (lf 15906349221)) (node (lf 114912858267791) (lf 8560027915313891016712) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574823) (lf 96768432144426) (lf 69826572574823) (lf 69826572574823)) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 2886000655) (lf 9298239969427482083368) (lf 2886000655) (lf 2886000655)) (node (lf 62127843418185) (lf 1044938476770623496) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 936845484885475376) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1946263557) (lf 131954482479132) (lf 1946263557) (lf 1946263557)) (node (lf 1499191) (lf 1008916280579457096) (lf 1499191) (lf 1499191)) (node (lf 1007699) (lf 130851279847436) (lf 1007699) (lf 1007699)) (node (lf 139104933028053) (lf 1071971073140834384) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12819112091) (lf 136352529645688) (lf 12819112091) (lf 12819112091)) (node (lf 46734412161093) (lf 9298240000213807661152) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 97866467393556) (lf 6778560549) (lf 6778560549)) (lf 139105067245757)) (node (node (lf 31339370061833) (lf 109964048269340) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 129756532932664) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 1044938478649671716) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 925745) (lf 1144019870549000244) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 8781289767206029213708) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 8707800048277673082928) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435940877) (lf 819754099167117364) (lf 5435940877) (lf 5435940877)) (node (lf 135252212596902) (lf 1135020368680943694) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305045) (lf 91268994875406) (lf 15101305045) (lf 15101305045)) (node (lf 8523817079) (lf 130855037943876) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368227) (lf 1080977173353726030) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1062965519932293132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1044925284241702948) (lf 7449927719) (lf 7449927719)) (lf 140204578889967)) (node (node (lf 792726454291169416) (lf 927853678659469340) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082885) (lf 14161674320) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 846773498109362214) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177462849698) (lf 918839889314283574) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135043605) (lf 91268860657676) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 1098981675117740082) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 1414197356559417370) (lf 1144052856703139964) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 15101296800) (lf 103363622928398) (lf 15101296800) (lf 15101296800)) (lf 9372063017957968363702)) (node (node (lf 8412526037914533249156) (lf 1117024659922944112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 116009618112550) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 134153036365940) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)) (node (node (lf 11476967565) (lf 1117015860944044060) (lf 11476967565) (lf 11476967565)) (node (lf 8707854109071898132620) (lf 6124958618387998687240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 1044938478783889446) (lf 139104396091621) (lf 139104396091621)) (lf 3162443))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 103915996995749) (lf 8855392018564662329398) (lf 103915996995749) (lf 103915996995749)) (node (lf 680007) (lf 936852085981970444) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 1062963868517138488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805747849) (lf 113262785462350) (lf 10805747849) (lf 10805747849)) (node (lf 139650863194294) (lf 8855392030659290234956) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990891) (lf 134149948997646) (lf 1990891) (lf 1990891)) (lf 8389615723)) (node (node (lf 26940786663461) (lf 918833285130780700) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 950357389721616432) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 792723698129174564) (lf 136904835915945) (lf 136904835915945)) (lf 3277077)) (node (node (lf 1062952877965000868) (lf 900825489865244712) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 936862535504150670) (lf 747672308692598792) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211023) (lf 11408965674) (lf 7584211023) (lf 7584211023)) (lf 3490133))))) (node (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 3288686631) (lf 1080969474960392232) (lf 3288686631) (lf 3288686631)) (node (lf 44535523156041) (lf 6494019600652427411464) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567834702) (lf 107763548586026) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9597722763) (lf 107214597963804) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9298167919530025418806) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 104463000387596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 1071986461069115448) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1310856) (lf 123158187999267) (lf 1310856) (lf 1310856)) (node (lf 106115624304816) (lf 9298276018015710412876) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 846766899831537684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17114833147)) (node (node (lf 26940786663433) (lf 1135006070465789980) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 14161412144) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 846774597486788644) (lf 136904835899593) (lf 136904835899593)) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 4228177935) (lf 8264961099116549947444) (lf 4228177935) (lf 4228177935)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 882808892869345328) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112159649513604) (lf 139651063988252) (lf 112159649513604) (lf 112159649513604)) (node (lf 93694038668630720082395158) (lf 927853686309896268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 1071944681774759950) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 1071986466303623276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12751995022) (lf 139650862661667) (lf 12751995022) (lf 12751995022)) (node (lf 125907840344261) (lf 950337595827666952) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1098981673104474132) (lf 16443613413) (lf 16443613413)) (lf 1139548161054703804)) (node (node (lf 89464347826477860678565896) (lf 131954281152540) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928820162635) (lf 134154580099188) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742795) (lf 107763145932836) (lf 7315742795) (lf 7315742795)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 8265096207105371308084) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360118984) (lf 10738565132) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 127555160834096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435924489) (lf 107215270084660) (lf 5435924489) (lf 5435924489)) (node (lf 66524279136297) (lf 1135023667215827028) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 8781415869095107444750) (lf 16980353229) (lf 16980353229)) (node (lf 8523800631) (lf 127557308317776) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348927599102173218) (lf 1008922875703066708) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6912860231) (lf 950350790370050062) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 1071947981517602854) (lf 15638257863) (lf 15638257863)) (lf 140204511772862)) (node (node (lf 1044931881915941000) (lf 954876376337989660) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323589) (lf 15973638254) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788193594314408036) (lf 8781442903887011250214) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 4899020807) (lf 3375485) (lf 4899020807) (lf 4899020807)) (node (lf 31339638579237) (lf 1116998272918945846) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 846773496364531724) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 129754318340146) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 1008913531129298998) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091061) (lf 9371864833728054919240) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 1071960074937548814) (lf 876647) (lf 876647)) (lf 13872496543863466033208)) (node (node (lf 6912663591) (lf 105564390883356) (lf 6912663591) (lf 6912663591)) (node (lf 99135164195684672269221896) (lf 1044951123033391140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 15570567272) (lf 66528037642313) (lf 66528037642313)) (lf 3244301)) (node (node (lf 12685025445) (lf 1135043453861691420) (lf 12685025445) (lf 12685025445)) (node (lf 100949364644900102929465414) (lf 8707502788712033533960) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 114360350015526) (lf 16175177933) (lf 16175177933)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 4228259879) (lf 8265096200508301541416) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412361) (lf 8707655911099364409352) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 8781713122063677227050) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403045515) (lf 13087801372) (lf 10403045515) (lf 10403045515)) (node (lf 134702322458773) (lf 9372026953419035902006) (lf 134702322458773) (lf 134702322458773)) (node (lf 16510501062) (lf 114358605185036) (lf 16510501062) (lf 16510501062)) (node (lf 139104933028083) (lf 936853188714823742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 131954281152547) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9150593983432754987092) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 93468420816916) (lf 7047258181) (lf 7047258181)) (lf 17114816747)) (node (node (lf 57727112241161) (lf 918834384642424860) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 1062965522482430002) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803241) (lf 103365099323428) (lf 136905372803241) (lf 136905372803241)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 11142112670088564097038) (lf 918839889180065844) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858317001) (lf 134149546344456) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 1098981674983522352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5301723143) (lf 927848736896958504) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730988573316399126) (lf 1117004870659801164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728715) (lf 8781388847497343172622) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 107764890763326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15101075617) (lf 918844280247222307) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 1071972718918615048) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813)) (lf 1139544861982818492)) (node (node (lf 97318121824393) (lf 918844280247222300) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 1071972722542493758) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3228021) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 9298167918430513791028) (lf 3691405331) (lf 3691405331)) (node (lf 696403) (lf 6494001588452941152268) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 134152230699056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457404407816) (lf 1008913530995081268) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1405189058262908968) (lf 1135030264285593696) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1843297) (lf 7674638246268285353998) (lf 1843297) (lf 1843297)) (node (lf 16712130791) (lf 134154378182736) (lf 16712130791) (lf 16712130791))) (node (node (lf 12148088997) (lf 1080980471888609364) (lf 12148088997) (lf 12148088997)) (node (lf 15503794375) (lf 14161133582) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1071953479075741744) (lf 16040911015) (lf 16040911015)) (lf 3162371)) (node (node (lf 15771984011) (lf 1144027563506122780) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 6272523563778688778248) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314358860) (lf 97867675353126) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227973))) (node (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 8855337975369133785142) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 8707655913298387664908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 130854501072952) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 109964049014856) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 9371900862525073948744) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (lf 136905708437736)) (node (node (lf 127004935774343) (lf 1080956277062172700) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 950356289538883622) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 6494001601647080685604) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408145)) (node (node (lf 15906349233) (lf 8264952085320225423400) (lf 15906349233) (lf 15906349233)) (node (lf 100949364644899552838074382) (lf 6125057697579801018376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 129753513033766) (lf 16980484301) (lf 16980484301)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 7449600049) (lf 9298167911833444024360) (lf 7449600049) (lf 7449600049)) (node (lf 6510223439) (lf 1044909887320424456) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017742) (lf 846774598292095024) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7453250302387237781643) (lf 116561319460892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 918844288031883336) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288969) (lf 8781713105571002810380) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 13154877508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279038238836817932) (lf 136352327729187) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 9372026969911710318676) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 846774596413046804) (lf 7315693605) (lf 7315693605)) (lf 208915598884980)) (node (node (lf 31338833158153) (lf 1116992771199516700) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 116011630624824) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 1044925280483213348) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 1080969475765698612) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 7674485122781442850828) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 8560172052492199690288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113259295359110) (lf 1008913530189774888) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322663) (lf 1008919579114340430) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 8560036925811680657422) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 114362363281476) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 950357387305697292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 747687708834709540) (lf 7449944167) (lf 7449944167)) (lf 14093884496544365527102)) (node (node (lf 128104984289445) (lf 1117002666804314140) (lf 128104984289445) (lf 128104984289445)) (node (lf 12248998395249496195084) (lf 1098994320709419076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16846250155) (lf 846770199574429734) (lf 16846250155) (lf 16846250155)) (lf 3178809))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 9372062981116543303732) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 7674593209172499939340) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587536) (lf 11945836594) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111379) (lf 105565331415094) (lf 1812111379) (lf 1812111379)) (node (lf 1414197357364789290) (lf 1144046259633373296) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 193520556818512) (lf 96766553096206) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114783975) (lf 134155988795496) (lf 17114783975) (lf 17114783975))) (node (node (lf 12148056197) (lf 1144030864524427348) (lf 12148056197) (lf 12148056197)) (node (lf 15503777927) (lf 1062965520469164052) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 12617777208) (lf 66528037642343) (lf 66528037642343)) (lf 3293443)) (node (node (lf 11879669901) (lf 1135023662652096540) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898132676) (lf 8707493781512778776584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1044926379994841126) (lf 139104127639757) (lf 139104127639757)) (lf 3424585))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864341) (lf 9371864823832450269238) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 103363488710668) (lf 729159) (lf 729159)) (node (lf 68727597867123) (lf 1044939574134423608) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295670933) (lf 112163071557699) (lf 14295670933) (lf 14295670933)) (node (lf 140200686117047) (lf 8265069198701746569292) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 8781713106670514438158) (lf 1990887) (lf 1990887)) (lf 16712106216)) (node (node (lf 8486322021408760414342) (lf 819754091852234780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 11140751398) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 91270471270436) (lf 132506789404873) (lf 132506789404873)) (lf 3522833)) (node (node (lf 15906152589) (lf 8264961092519480180776) (lf 15906152589) (lf 15906152589)) (node (lf 131405666967695) (lf 90169080578056) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 846774597889441834) (lf 7584211047) (lf 7584211047)) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 7449436199) (lf 9372026945722454507560) (lf 7449436199) (lf 7449436199)) (node (lf 5436448841) (lf 12617580552) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788341966) (lf 1044931877552980016) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5167620109) (lf 136350381572124) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 1080973874617516104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 134149814779916) (lf 1007691) (lf 1007691)) (node (lf 139104933028021) (lf 13960183888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12819112079) (lf 138551351017507) (lf 12819112079) (lf 12819112079)) (node (lf 55531042054213) (lf 9298276029010826690656) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 103364025581588) (lf 15906709733) (lf 15906709733)) (lf 139105067180221)) (node (node (lf 57728186064937) (lf 112163071557660) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 134154579509304) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 1071960076413943844) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 8265042163909842763828) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353741) (lf 78074720927756) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 8781587024572645507120) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288457225) (lf 878301994975412276) (lf 3288457225) (lf 3288457225)) (node (lf 135252682399910) (lf 1144027567935701070) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101305037) (lf 846770197963816974) (lf 15101305037) (lf 15101305037)) (node (lf 8121147495) (lf 134153572876356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1071933684510777356) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 11007164452) (lf 6912794663) (lf 6912794663)) (lf 140204578889919)) (node (node (lf 1044931881915957412) (lf 954875276826345500) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082829) (lf 1071984268823871592) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930667) (lf 7010555472807673069606) (lf 68727060930667) (lf 68727060930667)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 927847088569040950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308436063486623812) (lf 7674611223571009454092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085498367650955440) (lf 12617924658) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532353863706) (lf 7600977402648716738632) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 123709823778976) (lf 1071934784022183950) (lf 123709823778976) (lf 123709823778976)) (lf 2039929)) (node (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1728672) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 1540256) (lf 66527500754985) (lf 66527500754985)) (lf 3514795)) (node (node (lf 15906201765) (lf 1135030259721961500) (lf 15906201765) (lf 15906201765)) (node (lf 8707854107422429315212) (lf 6272532570977943535624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 1071960076548161574) (lf 132507057823949) (lf 132507057823949)) (lf 3244363))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995733) (lf 9150539923744552026166) (lf 103915996995733) (lf 103915996995733)) (node (lf 679959) (lf 1044938477039058956) (lf 679959) (lf 679959)) (node (lf 68727597867093) (lf 1071971067906097208) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10738630792) (lf 116561118134307) (lf 10738630792) (lf 10738630792)) (node (lf 106115691421873) (lf 9150539935839179931724) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 103364831641620) (lf 1925315) (lf 1925315)) (lf 1024123)) (node (node (lf 31338833174565) (lf 954862082686615580) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 116010288349232) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 846773497975144484) (lf 128108608430249) (lf 128108608430249)) (lf 3293461)) (node (node (lf 1062946280492531852) (lf 918839888374759464) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071971074416656526) (lf 846767998537875464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735147) (lf 855787294702420010) (lf 8523735147) (lf 8523735147)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p35592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x335a237c453098a11ba851c5dd0ba2406a850c2391b7d427e263872a8f531f243d4509d82c20ab284dc4371df9426611a909790fa1e9e42487a6a12b114c23750938dce41e683c8868a123417c373508f8d023eea846c49909921354407887710ea1af4380908b85e21cd2844c09f0221421e1cb84baa10b12dc1ef508381e20082840c6950a0d3ea624c8ee70d0a3ea283fc0f3004141f626486bd0e021cd443a8877101e410281ec4c90df640f283dc0e90d0a1e1a83cc86b10ad41de3c5881910e141d637f86810e2d40d681a86e2a0931b648245073902221ac3c29071a0c6044a837c0e3022541b6227867f08c541ae1cb844ca0d31324820881110d61e14833c0e320014196800906381c6040a830c4ad0249417e78a8856a0bb041c081905b806e40aa82cc6bd1f893eee26484991f751ec616c87b120af21ac3df5055889e0c7422f47af90ee1eba829cfe510a941461a0880190ee2004243504f8da61b5c283504d88821362825c87d0fdf21243f750498e0e1d1a823c6ab098a1ca2822c39707f50aae36082c50555410e171830ca083126426a503f89921b0438082ef207b1cd47f384d4a0770934779446f81ee11ba81cc49b0ace1ba2268c497084e134281bc5490b3140d62408368a06712fc21f84d8a06316048168506a05f1eec274883f1041407e26686c7203d40b62e8870b0e493e7e7cf8874a0570bd48148057024d40a617a8feb1f3604340105027892e10a42695025897e1372811c4c508dd40862fd863e9f07114c7c1501f85e61cd280ec4b90e511ece42d87b2a0371b3c3658506909f214c42750198d9a1bc280bc61107f5405617c812509721d1a809c3f70c354046387870d0a0d403e22b870d0ce5403622984c308dd402e229846ea0130c94235500781320452802c45308d5205e40c8816a007037412d50018216044a7ffc4c10e513ee62c08fb89edf150c28f8f6e9ffb093472f4ffb8cea3fc27fcc6930d46141a7fbc6cd0d1e1a6c3838fee8f0f113c3c34ff590223fce43588691fe31bfc38b4fef8e8a3fb6304860d0a0d3fae17a81248f6b1f243da4fe98b1a1bd23fbcfc10fed3f9e4078fe590ee21d27f1c4c70bc61caa7f0c4bd09b93f7e2fd87369fbb1b1c7e24fdb869a0e1a7eccf090e2d3f5e43588688ff321b43fc84629fab20447734fd38ffa206443887169fa30dac7e7c7f71f9b21ac3ea4fcb8dfe1c5c7848ee69f93038c7df47f990b61fe27e3c44f0922118c78b8ee69f8b133437d8fa10e6a3f0e4348fc190d621e23c3c4630ff2216c3c381129f7f04ac0814fbd8a861d127ddc71709aa3c2678488689f731b342ba85070e1e18243a24fb788a61a8478d85069f6b19d438b4fb38d1e1a6c2834fb18da21bc27d7cf0b02253eb643587849f57130426e4fa98dce3e9e40b881910bd3e9636c82ba9f471b343a34fa18df61c5a7cfc8770f053e7635286f09f37043c0924149806605227ccc4c3064a11b22a8c5530aa2123a7cbc5b50c313e5636c87469edb04f42a98f6c8a0313f428080df04c13e4e29684690d713e4628f85969f1f14842cb4f8d8a463ca42cd4f6b8a923daa7c2c1411f093e2e29686b09f1315240d88f589f0f150c30c4f8581ba0a1c40f47918f2221943dc4f83897a11ba7c0c5930de53dfe18783b506451f4640687d09efb0f4c25d4f7b8b5217327bcc5450a0d171e31285c69eef0d440104f75810202822e3c5a30b8d3dce29085989ee3011423480f89edf190c2cc4f6d80c205da78ec0451e3920b6429882c9ed701740bc4f6985ee18627b3c4fd0c311d3e3a780029ecb16dc25d4f6390a620da28cc30f0a3211741914f6187a20f0425d4f5f896a0f72397c5c709d220cc431881c8e4f1c9c255872e867b0c5419e4f5d80c2123a7adc5430b31214641f88509eb301740ba483b802203e23aec75d10751e6e431879a9eaf04ec023853102b93d5641985c8904b13a43ae88249ea70c5c02f83f90a9a0d627a8c66b0d611dfe18a80470a620ce23acc315008e14c419d43e181da1d643bf43db87c212a41ed4f4f87360f727a6c5cd1e9702847a4c8390ed320343b44f478ece3d1642987ce9e8720dc3c9c8530f253d0628b802f0299207e33582608ea71d4c40f84e89e7f12f426d4f3d8a46165279dc5290e493ce633582850d693cde79b8f3915ca10345754f39884a106456f4f378856107c2098af89e6b025425d4f338cd614843574f31812216bc0e84f2f8a9e16ac31047d990ba167e42487d88b3b167c275859c9e5b114c2474f2b831205f45fa4f2986de123a793c5b50c353c9678d86169e473bc40948f21821e008278fc34f06a205e278ec31508d214b419e4f1b8b6616c425d4f19873a12ec2d884029e2f204478ac86b0fed3c4e08780969e231184787c1110ff2216c3c34f0d8222134c785c7851e1321ac4084f07871a0eda3f8c39f08051d7e3af87f09e0b10d477d8f0389521362780c0f702093bfe1a68397085e0ff277ec34d08013bee1a6843507f93be621d8ef7897e136277ac39707ad187e2da81d08c3b187c27a861c9de7042c16c4ef1821a04a2777c5210b29175e2eb85e90a0d3bb62ec85eb0a0d0aae12682aa9dd71234774c07907093a8631586271d413b9e264849109a93b9621183b69dc7022404684ba9dc3037412f4edf8266052276ec03d014d) (ReplayFast.packedGroup 6 0x442633a9108a30b0d341fe5183816233b28bdc31d22f5460635e903ca2ff0d041f4517d80760cda8bdc67f1dce3c5e78b845ea2f3412c1f351778fd21fea8bac3ed20961cda8b9c4611e2a212e40884d28ebf1d7c42551718d7a45be37d8734a2db170c31e516b84aa03828b4c52d06711ae61a083ec8d671ae427786b2a2cf0e341f451658a223b7a8b1c4d31e2e118a8b0c54f02f1457e3c98edea2bb1d5c40150e18bf61ce2862c523067142760b582bea06340c43715041897a136281fc5c30c7140c62408364a04f18447dbc7070e893dfe8a587449e830e341f34f2b850606b415e4f11891a1bd2786c045067121de2fd82f30e7121ae1cd802090cb1b443794863869a0e0242dc037007611b242cc05b091d214e3f587e4909315d4818483f8d223eda41ec44f1e2120d62648f0c9063124c87048278d8e4272411c499207d208621b90c4903b132481341498a3a052240cc4c92081171e28585c6901b14547bf4187830e3caa3e4c1331e81094e09c825286430c3c1904323861e0c8a0a3c133028d0536099814c87d3132c1f44463889e118a22fc44f08bd135e26484d68e6b133439a4737899a1cda399c4cd0e651cee266873a87df132c1f743ed89960fb21f3c4cb07cd0fae26583ea829704cc0a54145826605123e2c7c90f891e7e3e4879e8f5b1f243d647e390321f8a3adc8190eb51dd640c87748f1720643c547db90321f6a3a8c8530ea11dee429877a8f9b21943e6480b90ca20d22a0c8490a811fa642487e88ee721243b9479d90921e72243c85b090d015642d80548fcf216c42c47dd90d61f723f0c86b0fcd1f1e43b87e08f7b21dc3de47a190ee1e823b0c7c70ec120263e388308fa71f1c3e947df901a1f7a3b2c80d0ec91eee41f87ba8efb20fc3be480590c620121cac86307291d3e431874e900f218c41e4541904e1502274c82109d1201640e84e89007208c27444a5901612923f1c80909491f8640284a48fbb201c25244879006121a1cac7dd07291f7e3f083948ec71f7c1ca47618fc60e5202ac76100a91d6e3b1805480071d6c00147558eaa000a3a8c7510005456e29c8169826a05a2268c4c909a1134e26484d2a2b3005c13050098986402239cc4cd0e7111ae262846aa00705048014519806214627b5c13d1ed53d6609e8f589e6304fc7984f398a5e3ce240fc141103d3c7e09e8f1e8c3f04fc30f415d8276057219ac31506690cee18a833a8ce7115c33940e188b203820bbc13d02ed05e609e817882eb04f40ba4173827a05ca0b8c13d02e111ce229847288db114c236447188a611c21d1c31907450cde18a833686730c5419c4359862e0d620e8c13f03a109860a0826084c70504131425f8282097a12dc14104b509760a0825c9dc305047704fa38e0e3e8a824c2f72091403e369900e9f1304f47c450e1883e43826e3c6f10dee371c3659030a2af1c3c386860d1f723fe437b5155869e123a8a9c39707b945462c686eea29f414c373514d85f6418288ac6fb0d7a4452235c4530d4e11aa7dec6d71f79452e35386951fd9452638390dea28f17448275145869a123a8a1c55506d54506179903ca27f15ac1b4513d84ee09e46c7513b86ee123a3fcc6890ff144e60969134a26f12fc21d84daa26b1104270513389221356264910109a944c611f863e9ec717243e7cf630f9d1e164358785200144be34487868ff3113c3fc512d8ffa21c27e6c3411e0e0d9c7e687e6a25714942cc47f98e2e03a43fc512982c23782893c6cd0de21bd43498fb8a24b19d437851238992135288ac4992229448633f911ca23f0b1c36086e6a23b1bfc7dd511b85e240f288cc12d0205445e1cb84bf08620f5a88ac6e710ae21a643588690e2d444e42b86e2a22303dc081463b8dde1c942aa85bd0c75443e20790d8a21b109c31f510b82c236f2884c0e32015441e0969062a20b1c2c38485068faf216c3eb51038a0e3ecc36586eea1ff177487f5101903640043c6c7c90f1943fe2e8850690eb21dc26688750e6943f67d386e8a1f721dc43a90eea1f3203c87bc87710ea3f7e3808fdea1eb178c39350f38da243c634f86f09edb2e146e08f6d091d3f7e17884cd1fbd43be380901e9f831b1c875908b0f7f3f043df50ed8da21bd2875c70105de40ea874c69f0ded3c860868f20a1cf0b1c36086e8a1cb08e40b08d40a1c720444358785022943862b68069063a0daa86fc2fb1f29422e38084cd211511862278460a1bb027c08a50db8ad6391a86cc34106d1435e3f5876c8f0f03a43c350d5863a0d92869c0e9022543461388112a19f19d48114757800620343ab446f8d5611ba866c51f0a0d408e2299022a197068c5fb50c9889e038c23150c781320442862c34d202d1ff640c87fc8eef1f243bb50c380be02da3f5c8770fd542f626686bd21794276179909ca183130485fc12d09b942f62fd863f0e7242ee7f28840a17310f41ed50a988a642a285bc41709920e34858876d0ee621dc42487eb102a0fa423b84d2a16b11ec23c82aca167113c24a80e90d0a118a804c453201142c604f840d01a13e662298f98a15f15b424d80690682104c1b448479092211a856c4c70bc61c926e3c6cf0aea1bba6dacdb5196608946e350ab898e1c925bacb75091d11ae195846aa1471a7c39390a30de142a634e9022a14f05846df50a58456)) (q (ReplayFast.packedGroup 6 0x35d40c58bf4982f305c0bf81971801305e60b81811bad4d364238814a6971314263833ca1fb0d6c2ca4c75813e31d25fdc5290a5a1c9a5f8cbf1032a06240d08bee97e32fc40cd818317f52fc687e8bf0a6930024053534785364d1606e8262a68703e4082534184820c1a62bc21b18ad458e2489162a67f0b4c701533d8eee206a99dc12b02494ce604f80d49cab0b1c72a533785ca04ac184533588621362999c1311f554cc69308596a65f093472b4f3b898a1a9c79d90048f0f042c3c3484b9f5a212a996c2d31a994cae1338d3ea5174a2c374532980e64c9e0368020a1fb063c6b74e55893215a487e91229b17261412689969b0b29341268a849a37005c07c4d15a00a03e2681cd151a36362c13b8d029a3709d41398d1a9a2b395468a82791b094c9624a907aa64700f407c51f98a9e47e2990c5450db94c7e87d9122a63b13142ee86a70e494c6e3a4874b0dae404298cc591250d4c5e21084d2a62b02d40598020a62701049884ca9817e32a2988c087014d4c3e04580a6a61b19841fb8658a617010c023846ca61313e427f861aa60f13b430d530582f21b5c2a7874ca1f743ec4074f7f8e563dfc39453038bc61982980c49f07cd4bfe776872aa5fb1ac4296846ca5f7441490f52f9869a0fdc1c352f7800a029a97ac55102f14bce2258f9908914bc60948f23096e4bbe1aa83fca5db081c16d4d478422351a8bcc03d008211b28a3c60506820e348bc873a9eff1c1c8a38f7ea5d7413c3a552e9810e02da973ce41018a323a972c4ef04b94b8e2b992e190121e6296fc70110e94b7625a83d6a5b7024430f52d98d0a35b2944c4fd0d691ed687787b5251140f6363903ca5af043409252d5a47a0c82969c10d01c14b4612e86710cd61ca2967c4c7259b17bc39552cb8bde0f7a13dd0b301d2093413d52c987ee1122963c6b50a5e4afa962c035014d4b0e20492c1871a0faa95fc1fd257b081404581d0a123125484852bb8bca1caa95cc6c10d7a266a95bc4dd095a0be409250518996414295ac5c30dfe1c62959c68122394ac633f8fd39fa6118a957c70f0e994ab63c98766a55707ec7988204a1271a0484952a98d0219fc52352a78bca0812952c4f70d694a8e2b390bca54317940fe529f808a0cf27f3cfe709a50dce1b9848ea53b151c2a2848ea4c31484930529b9d5a4a6672f826f1b454a5e2fd91cc90eb21d42695295863a1182949d12d1f414a46340914f8df6453c39a528f902e134a946c6e725173e9c26951778d7a1b045444881863a45da3dac7b511014a2617782aaa127424c83a5287869a10dc1c35285885a135a941c49910694a062c68fe90dee1234351838724b349641c0527f8d521c9a93ec2f105b149ee0858114a4f3178c77a52778da23fa243ac875101d49d608992738f161f0a7eacfad1fa91eb626385e307ad09ee3ff87ad04f549c6211809f106949be33f86e6a4db1af4773880f24d73f9484552698b1a0e028abc6cd0e8e455c3a548698dfe19d44345267a1f23b9a810c23d204149960488020a4c71d4c3b152618a3e1c9a92fc555046e190292ec6fb0ff1496e21983fea4b300ec19e52578a5e1aba92ac77701a5494e05883eca4a31b1c8a0524f8d123fc2926c39707bd407e37d901ea4971af4845524980e201dc01052478afe162c28352458a4e16ac283524390061f4419052418b261bd291fc1931c4948f63e98798a47718543098506a473402c802872501ea48de2948338a46b0084919c10f0166048a640c09f0b863202918c359091d45de783917708bd48be22f905fa0be1b8a622c31d188948b602b80b6a45711741b552298a423bbc913c4f70d6148962968334a4470b643e28872a4430e6c1ef521f8cd21ac290ec4c50d3a371a90dc2c50dcd3ed637d8fb50ded486603c8106a42f0d341fd52158bae484e8828724a423130c806846d0cea0c6c81843b9893e0ee2907c7e70fae40c2906c8712417205c26b520980da04128a3c5dd228d481e1c687c6a40b010419b5203896e0f72900c04123ff14b419d51fd8b1e1bd28fdc49108360c748b951f980ba05e28fbc56d21cd47d605883e8a3e746f4396439187220e3c8ae51f180ca041277ac4331de93d564028f54a3df169c3e3503580d215b481a51ed8d9a1bd28f5c70723d31b343a251e787da02fc31f51e58d8e45ba8f1c761000547862c48506a3bf14c419e51dd80f204127d4c6c11f51476e1488f33053547663f78814a3af0c6c1c251d581c604128e9c6cb04b947461a68448a39f17cc3a651a7813e469a8e6c23d0c79472e17d8124a393178c21e83d7096a1cb27e8c31d1fa211828e3c0410671465e8cb887ca30b10dc8c251c58b1e1bda8e1c7d706cd470633a845ea37f1b6417d82baa37b12d41ef51bb8d420cac80251b98db20bec3a651b78fea1ffc7f2878d0e66128c08851b58b86027c64d51b3a20a12ea864c675219146c611e863ea35f1bec39951ad890a1b9a8d5c03b006a0f6a8d4c4c109b1469e7d687e1022212841db51a58732141a848d0b30d0a42428d1c39907ad468636a82570ce5467e24f8732a33b141c8cdc39d0c160fea7f9cff310f146662d1850b0ae61724405882aa32f1fbc1f551958df6464e35e8732a3233c5422f518f89ee1aba7e7c36b1f9e117a8c6c5bd0c79462e38091898d7a1cd28c3c6050e71) (q (ReplayFast.packedGroup 6 0x13fc18c8c00a9474e8c08354a189e613ec09e813b0b2a06faa4fc49f076d527615f82b90daa0982a4dc2410619477e02391dea9330cdc19a877f0076148c0e354978c8a1d12a4acbfb0669524e27684f50b2d5246021815ca91f0dfc2ce4139826e04e416f548d829e0a6a9a3d3470525522e06e8260a9131b6c36a8eeca17b159c85e54878aa205caa42cf8322d24f1a42ac8551fca21da73fc6291cfd520e04a81d0a90305ac0de50bd847a42f2862c23f0ad21902836c37921893a1e24a906c9c433884743862f1cf916b629485ad0be114ae295815ca8ff16bc2f8547d8b5e0742654cbed19523542a3dc245061951e63348710a8ef13b427e86b09f2b0bdc7ca547589da13f435754418d825102a39c2b104c551c60df9435038d51be159848ea8db1b643a5546b8cd650daa34c4ef09fa17c2a33c49509362bb2a32c38d081218141f38738a8c7181405892c0a8c30d441c3545f8812134aa2ed09d0041516e2de8200a8b314bc0ae52918d7a4a42a2bc67504960a52a2ac3550805514e383872aa8a307f438592bca89f0d34796544d816233baa25c2c90dcd51261788874a88f175428354458e02510e2118874a8831af4547543f91d223ac01051d1870a47441c4543d8df621d290dc6c1243550ee0d7943980b201ea1d5cfd71e2a125433f845f0756502a78bc41b063a3c5c26954378a5e1ac29b3c52726ce4abc2f8471584820c121d5c3ab0e2950d602c8178a51313b4944543382760a42a18c85b020150be83c86e4a85717f4a15875f0c7950b621285fd28561d7c8b6542b8bfa4b02a14c4351fb5509e0718675053550961dc8718a84715e42c29010a8431b0435e8a6aa83f507c340867f1465507e51d8685158d50760a781bca8370c5c22a848ea83339ec74483b518f5505e27684f50b3550560a0813d057938be245845704c20af2713ce271c5e1174688541386a2018aa08c5230679503e02b803500f5503643c905705b1502e22787dca813225444b80208dd7221c44280208dcb1b9423c86eaa80f10742b38fd0a80b1af43408fc4a8071af42fc94018e72412c96053ff85360a443358262a7fb1af433f8fc4a7f710d426d5399827a4e629d2c13d27494b8e0ca92e29cab1b0472a517b892e45ea8e4c4c723913f462498fd09a332b7c68c536b882a4daa9a0c2e1268121de3638876855309dc15447df86261f7a1cac31307291d8e18987628ec30c4c3b053f985c64f9a16bc52d05ad4cd625f93349e270e7c789414982660522406c02d10194fde33784fd09ee186c338874ca2e712448b952b7825e4ada9fac24b05ba0724100827d03fd4c062fc93010e6d4fce2688427102a211c32053f182623f829f7c6d70da640447f68748a7db016c1b88358a7af0a6c148866b0d5d0eee21183bb27ae4e0a729c38d1ca54fae22a831727d31b3424753e78d3e1c9a7e9c6891fa54a3e9478870a563124495853e590f23f5c7d053e3897a40129f0c2e106193b0e18a850309e211b480280f70d613b0603c93e09a473b0471d86291d85342e35e92de981b340c69182671a15300630c840297e312e4395418797e230340c38d75032630029f0c315062e0e129efc24706194f7618a83170b223ba29edc455062e4f6636c848e8f5b10cc18a83190f594f5e3f48814a7ab0c5418c84c70bc60f7a9e9c5e505ce1c9a606cbf1181a36040c08dc2a4d30c5418b9268a7a3438c9c153cf88aa0c5c9e6c6d1091d4f2e34f9018a2db10948b653c9886e218a9e3c4bd08d90b5e234833a85ab0b5c25182d4a3c315f48f053c58a8616c428353c39556107c54e53c19412280c33f8a0aa77f20449c153bd82f2070a9ddcadb0c0a2aea9dcc54902e54ebe0d993aea76f1d943cb53b593220bbc4ec53b3814600829d8c37f00f54ebe2a4805902ed4eb62a78172a75701740b853a98b4617229d3c03700f54e962a49398a74701640ba53a180b205c29cfc059273b15240ba539b892e2a6a9ccc175002a141a9cbc4ed03a14e560d7939380b2153c0ba404f809e05a29c8c3cf25914b8e288862d0a6e4b8c0a3538f8c5a4e3629b8572a717188c9b353898bb6141a9c0c5b527014e1e37a86f10aea3fe29c2c28302094d563529354a707124426953818a9e18829bfca05140210244ff537d8a9e3d629bdc02b02890aa61398da0854f0aa424282a6a6f3009476f537780c201741fe53758a2e4dbc9b9cf430b914dc629b851125c64dba809c5ab0a9e1914809536f80563b7a9b6c77f067200ec0e3536986f61dfa271c4e309ce1722988c6050e6d394e1a0840f07d136562fe841507d5348609881029a1334246908d9504da394a6c4c035262134669b48ae5081e2be2684cd091a3209cc6c44d0984ce09a46844adf88422b7a9b5c40b08222b8a56fc415084e2b7a9b4c40908362baa9b3c5ab0be134066808d3f04e6356a696cd2d1b5609cc7415365898a1a7480253638c1e0d4c1fd536189860e5c21985df06620f5a789c0b31e2546ce26391b2a6bf0df4291803b06754d5607b900d26aa11c29aec497081e134a047c0db011e00829adc49709a54c1602e930488ef126c2b3920e87cf21f443f87ef102e0f9c23b84d2a6b3125c2138874a6af162437953558da21bcc08293538076148c1be8338a6a305841798dd2a69f091430c4c1782c2370a5facc171b2e) (ReplayFast.packedGroup 6 0x1ad45e08ba10dc22f22814ce470dc2393a467c8cf1c8e18ac72048cf8c5e18b4763488382563fac17a810f021a049ca4e813d00ba220c46480211f7e00dc08348c9801a03e4081488382560bd40938feb021a527402e813d096e042425681032862038c8148ec31f56233c24c8883062a448c4088fad0222422404c92cb119150c607a9430a63b19ac12e484b813e212c93d5081898a4c748408724a9230a3ca4855cd8a1614e41b186310ae5572e04881d0ab93105c26b55c7800e02da982d30502512bae20b8aea9b970b0c0b0824d1b95571624c84d2a33f1fac7f2919eaa271e0c43390011fe2038ca8955c385ea0c2297ec4c325fa4032ae0c1610469560e36786cb0a0e3eccac155bf8c2247aaadec46d0d6d56ee0ca936eab7335f46cb81891ae1341668282711b3156de2a892309fff1c1c7ff53e78256041a903c2e727cd218e2178862a1af108c26b50b18996481a1f5c38d081a02c41f590d7216156d626287070e4934d669a8e8d04e636caad9c45308ae1adaad8c2fd2b5956be36c874ca33f0fb41f58481233d56b60968126ab57008c28583b52b530d8419055a7a41621daad2d56f153a10ac56555a38d9a47f27e2c4791f89424e24c9092a4af495c14a55a1820e0c1402c81af02e9567e095810700ea40aaacec8d72b371b44a0a4ff79fee42b22c3c5870af64042accc49108c5519e248845e8b5b1264a3343c1878216b294ac4932529520e2dc9482a423126c90851e78832479a81ac49b206948e62629238a28f101c8a3520f8936483a7e7c4931f9d3f362038fcc95d710b42148aeaab2f197c1e38658ab2b0e642dd4ff59fea448aac9c69d2011564633586b6ab1f153c7cb558da6be00ec19d852d0de5562e29786b6ab1312447e95587901e135aaa3c6fb0e3130de61b80c5199d15662ac915ca6031ce42409300a8ab0e5ca2a552faa8e54bc54f5547884e551aac2c58d0711482e905887e900719ec3438802ab07160437b558181c64772a8cca03047e5462abfc70522b955ee2c1957a984302e4610557d8472034aabdc5770a0d55e62f383dd07b60e64a418203040255de1218f56aaeb184492d557381fa071292bd257052155c620b8a98aadf10a42168a9eaadb153430d556b87be0f6c1cb844aaad313c428186b4a173178c85c55678bc610f41eb544b8d7a512aab2ca0b0ada01a4857836926bb2af419f935caac7216403d5433828250caab0c06f02090ffe1cb83feaabf17bc396555d8d0a486a784cf090e31556e22c845704c55566216841714f1555e1cb843307b955568f88366aaa710f432d55518b220e0292dc39724b50cce199846c8f9b1f34415554f847a45b28c6c397085e552c1ee85f3231955360348368aa970e5c2179216a6bb0e5c2199016a3870e5c410440f881e470c9ae552f884e54baaa4c56727e5417e82f8462aa8f105454c55458d0a40c2aa1c353091d55062b682c90dd154665619519140554fe2b490e6aa7b0c6c0718460aa771ba43718277022554e63838fe2aa6f0b9ca46553581c60442a99c707263a4fbe9f78746aa631ea440d552f881e2ae2a96c529067954ae06e9529808603e2a93c06506d1549628b814685af011416b55238be644362b3910caa4311b48b4900aaa3f1aec24754f181ea53c2a8ed06f2015546e0a0813d058154662b4863eaa2f4d3431f55158d563e0aa89c6751f0554460ab81faa82705aca0950ad8e0e42b2a87c59f1029543607180feaa1728b44f691f714455426340921aa65b4cb46aa55078ace15b450354eb859253aaa82c41b1535540e8b887f71d0d54064388817103153fe2fe823280bf017c24754fd90e2205c26854fb8d324682937c49524dd53e633f9030a0f341e47f851f7893647da41ec09f063a20f27cfcf9f200153de03980f301fd53d60b08d4887c303641f054858d5a0cc423947e38fc61f0a3d5c4bd01ee50c4a42443f897e10fc26d43e187c21eaa3afc5fd0ebd53ce8bc80a6a9e30cb442d917926160122a60d4c10c2210e425484ab07f653be2468744a9db170c04f8425022a50963c4878d0fd221cca1254eb8ada1b92a74c43109b5539e19893e2a387470c409528d89324a323afc63f0ebe0fb28d6c47b235953961f9848e9f1711b47c5900aa9c741dc08a51d7867e475aa70c78d0fe540c620e9030a5b34b644c351678812459aa6fc2c9299153762b4856713f9536e18e94daa0630c742b3903087d30e341f454db892a117aa4fc7f50ff63f943f4949f0e6953466398c130172335a98cc07926314aa6a6892a9149d536636d9154a9af216c08254d58db23cb41b88104a063126c81854d39eee0e12a68c26525521a1458854cf8d521a5c28354cda12e08caa65cfbd0b2948be24a922ea1ab107486a54b58efe52d419c503188be1fec78a859f10ae40c2a64c5690dc9531e2dc83a2a98b103478354c383920b6a1f4c40d07d13dde18b8f76a96b14a40fe54a58d025292a15c425047a50aaa14d1052969496621a834d24b250a2a60c43909b152fe33a93e2a97b147c2ca540b871a502aa5dc67f0e2d52e6353900aa96f1c1c95d54b58e561ca434a8eeca96711f47a054b189e6141435854af807e5162913c4eb244d488e9118ff0a95b12bc20154ab82f20d4c2a78402a9534a742ca54a7837a3dac0e354a58cfe2922600c4f9062e)))) (q (q (ReplayFast.packedGroup 6 0x2a0c20283ab14e612fc2528a8b14ca4ccc54696832a022a3c532878515064ccc54684a515161bec38a82eb1fe6462238ac785150623a4475914c8757167c5379501094a2a2ca208a8f14ca1e145419333151a1bec4ca81312d0213341d2809f1e1e1eac53e867f07560c74a6d88570faa527c81a82eb05c21c544fc4f0faa022a3c532878515064ccc54684a515162654b40943e8b3f29943c28a83026244dc5399501151e4ccc54684a515161becb4084cd11d223ac2cf8f3f14fa0eac43c8a79a3120bac8a6459f94ca1e145418131226e29cca8084a5151651045479333151a1bec202843514f20e348cb44a5aa022a3c532878515064ccc54686fb132a04c4b4084cd1fc229f4af784e1089e12fc539809f0b3e29bc21a8a79071a12943c695350205167e4ca878515062994af784bf14e6027c09884e1080a3f8453e9333151a5a04a808a8f09260c747878fd10cea117c3fd859f05c20c24a4d82eb13f201a41b38481293d3f4637b85551fa13c3e4ca8a290d1203a4787845ea87f28a434094e31f411eae09887aaa0ef41dc08b4881893619fc44047858f0a29944ca943f1f5a5a040959070aa3f1a9484a543f902204ac091810d021e23a4475881d14de040c0839617006e00823c2ca652a022a3c05487850ede204443c881d14de04ac9f396170206019403c80370e020bc44fc823901a6108caac8a730166552c1a6943f0be61164a8f873aad173f2480047858256418c3c28994ad03042c4ca550194ca04ac17c9337256e234c0928a8d15062a2c25695012d015a2645e84d6ad0f129c2475685863619d4a3356819fe241d433a867f2d0228a2b41c6750cfe5a0684a8a7cacff19d47d0567d89263f4ab3dc5230ddd461e1789186a3e7131c2f791f2acf30f24989567787ee1872a48c52f292159d62478377020d59ce0a0813d057156a628795a8ace3130c19283d6acdf588c32b566d9d56380cb35c21f1bc1564636890ed0de21484ac8566984725702b33c23b0bfa08d2b32c0ef0205598e9f5892c9fa3040c08380e300ca3f42898c5692261497e17193f90dee0c342de925e8033004c00c80b6acc3115c130565f81c63f4ab2ed21b14b91f663ec90ae8ebf02c43af565b847a2b4ab2cc23f15593d1e7a380a0aadb507c56c8ac50d1228e202dc37500b60d629e6c48f1e3655b2753c42b0ace38ea751c107020600dc36884dd23fa44d425395629d434f342cb4e9b9d463a8474c86251d353a8e74e8ea30c623a9a896c67f1fe244b474356579ce6368c0bf8de0acab192cb11565380f24f9a89ec10f024539c675686e11d49347e68f913d1ce1594617b86d92c9f123c2588746a4ff107c18e8fce8bbb177493f564d8c16485ab25c6cd025a137425384ab095a123c8f48f530245592609684e0ac8f145c9b751978c0a02c48cb8732ac8b1fac7f28f4109021ccab21c6bd1f4d590636882baa9d312fca74563f81c63ebab1ec103020e00dc07c563b89d6152435b86f2ac7306c49ce4fc39f864ad2b1bc131293558d617c9633825658c499d511b89321af488d5631abaa049ab17c6d11f6204c469095ef09c21bd40838f85094e0dcc290929d057a06cc2cc540d8e020bbc126940d21dd58b65d894871bc558ae37f8ef2ac5339e417f8e24ac4f17949035181893246027dcd0df0e1a3ee487643ef8fba1fbc23e83eeac433fc4071824b0cea0a5aad6c2e7296d453609696212b59430e09686d905f6472c8a695ad1f3612cc26d848f07ea430ab12c06102e9588e7dc870d23d15886aea8124ac3f07240ff50938d82424ab0ecb872289488e37f9222ac371bfc1269222ac33467c40745458e521bdc37885452209585e03781068bbf177c283440f892e0d04207485b90b65482b0ac51f0ded584e05180a50041490e1879242ac231b343a5560f8a923d62b06c3a10b7612e404b560b875e0d7c19055fd86f20cd27a1c5e707b5353e7a1814c9a8f0df4afe4ca5994a353c6a38ca6994b329410c822b1a8132966528213194102260448122ac132a742098ab69b43125c5504d87801e001c03d4d179a2e341c6d082711b0d345eb048d1704de349ab04c27904da3972b03c6292751581631393a88ccb00bc0198d2a81db036407642538cca094ab01d3131b120e0a6b0cd5f1ac20bfc6a85601ab5e57fe25c8128abfb148c2cd55fb9eee00840378382a66f0be499b55f981c63482afbd273022d57d602b92e8abe7043409155f189ee0982af7c13109b94cb69968d609a3b3474139826d1cad347669282671a3957b68e8844cabd7368c694826d1cbd57a660f83611d2d579e29691c6abcb0a1c77055e38a421bb435855e1873a100aaefc011002e02da984d1f90a9e4c2430e861b21be13b480855dd8c5a18cc76c54038816500aa3ed47d0409576e1da9374abb317e48cf533d83fa1cb438581d0a517126494552cb9f5a204426b48d19fae4ad245fd0d7117b4cf406848838d7a1b0451542a591a62344441812b05f2049415288bf117a5752152c2f90256234c46892cb25ae220c12d82a51ac13e9e24c856709a23e9c37155d790e2205c9c148d382561b3480a48d191a604ac17c812511a25752469d3eb11a55756083810300ae00dc04742a59a920a946aa55d380725746292815cab9f116422980f8a597017444181791ed613ac27b855108a6) (ReplayFast.packedGroup 6 0x1f5c43e87ef108e340c478887909fe13e430b84cb001a006c447810b1df223e4053838d013e2cfc3ee4d038832126c2b3834121b1337e3c28177062a0c5c66f890d218240cc44084412aa1220644788f9013e1034492891d11e22204358890499bf1e1448e8177082e12649ee88f119be2494447810b09a6203c40887eb1f5a02c472988f9200e4f5266fc91d26b620447eb9075118e336e18a8ff1224219d4b62890499770becaff90de981b02c4abe4b338bde4fe249ec4911e2d09b61368d0304d609bc682493b88e224123c2c93b0256234c00f85030f0a0a74131817709fe006c27c801503a205e405b8621016224f4651821f194124f666d8cdf053e32ea49dc17712761e14b31890d082e22a690590ee8f0b1e149e788da8f0b24ec45493cf02ee13fc00d84f9002a239c20b8b330f0a234c0958617243202dc2fe893c966713fc27c858f2b46091c09593df28e218840fa865891bb02dc09348a996663034454893b11ce05dc006801f003600549f3807b24d210f446e80b1047242dc3754c0d801a13e400a86d124ee3ec403d81752bca0412599c93b16664f3c4734b33825605dc27f801b09f200549e7878511a6185c05b85fd0162329a4a1c6d10206528caf28fb0928312e4392493b82ee250449d493f918e3f04496493b801a006c096888f2cc6042c380893b127e23e249dc12d279e236cb3182ef097e40cc89b84db122a23c420285f9068224ec43e87ef24a5250609895ef095a006c00a80b7024524fe26583a5071a437404f80a70f062ccc3e3493d8896460a49dc7010bf21cda49cc315001a007c00d801528124d9445248fd85f63e8a46fd26f0cfe41e2465d0fb1dcd05de0bb88fc8d6312f4761417782ee30344a0417782ee4ccc49d41778d62237c0bb893f266e208c4a146b1927a24ec35888cb181a250423790491272250c0bb926d127d303649e893b0d62232c0bb893f062a448488e89390cea5b1249ec6b1119605dc49f813126663484888894101c644b449c48938d7a49aa358c93d12721ac49f8893a8d63140c0bb84f104ca303435884c5127e0c5423690691125303618a96e702ee24fc18a93e312764acc4a0493d82ee24fc24a893d12821bfcb2f889302ee24fc07492b11a4224ea136cd03181a09a41368d98927b05dc132845b2ad224fc342800d003e224c07c80e905ca349a0bbc1772ddd22be0dc95d282ef5bb49e788d30256250c46f84ff09f20054170949b27c222bc0bb8245269e058449e85fb1bbd5bc635296c4addf4f3c46f56ed9196224c7e088d312855bae258848ea21f125c88748bd917a134a5f8c4ad17e15ba62fe8abeadcf131480254478bc2511aaebc307023e0c32931c0bb19d1493eaeb924ea4bf1a7c92f51e786820d0c93150d9a3ce436297bc08725ee4ba2ae3c0f9000a571ab72c7e9076d5b8e3de962aadc30c549b256df849a3552b6ec8112db73eb493d56d9a24611e48b756d78b1e1962972d2e502b95b560c88dc890ab2154a9f56d3898e421ab68c5f92c893dde1c3838906523dda70fc17f1c3d3c3e34b8f0ead9f187472642e385c6570ab66c6d123f946c621685f30ace46c2b65c12b20b959d6b3a86f2ad935ad486b4119813e435c7858118ad8f02a4b4456c581ee11c2547c0f7151d4c067f287eb0bf2106498056c3886a1382b60c6c70e715afe21c84e0a8db0beca3656bd897e57bab5dc13d027606fab5cc48d0d964672adbcf5d2b6d49d6085927521d55ade0749162a4ff01a42aa927ead6b3c2c86e47bf8d8e1c0487587bf0e755ace0d9939ead630c6c93cc4c724f15abe21983daabcb3e1415e4d458cd6579269bcd45033234da9a8c16105864d4417f8dd08aeb1b3c2ba86f4a48b1b3c36592449dd73bac03c96ad9e3a0412922c661248a197ab55c4f70db6098415d56a9810e3b7213dc685058a09eaad4c0272b515a9e30485ba9baf1b342c386f49b77375c0ca8dbaad4b124c23156238d9a588c37a56a3891e5a867a981289f9b0c747e6569fa75a521c25891e8ad3b011419b47b18f620a9ab4dc173275a1b5c7db5699a756049ab4bc5f32d2b10dc90b50d3a1d6042c3e1878b21a55a4e1d993749eff13143838f7ead231a447f6568f8c0a0faab46c3c920d95a0e2619094a06f06c481b51c786b60f248e35681807648dab0cc4fd0d6d53de0db86f6a46b53dc90c81070206111c03680ef2469449677388111fae44947f8555981ee3e0a781c4351e06485aa9ac6d1248148f691e8148aa033e2437b549f80ba02daa20c2e5257550fe8e584b92371484e36890ed1ee61bc28d0c34108260fb28bac60522e9453e3808736a20358649c147a98f521fca835c7b321693fce24a867f0d7a453a5bfd58d07bd2df65bf8b7d053e2dba5dfc6290c662efa787c70923412a3e352900c951b003c0534a8b8b260e1a541c12f09c129f604f94c494f3042c3e34a73a202134a537c81114cb3eb4514c10b21b927e626284ba932b04b47f048eb9dce03a488048e98982136434e9365215203d437886f70d9e41b429183c724251eae3c18fad1fca204439a847922451c563028d6a8b3f3bb490344a5a0d6100a1d5ca650f0a2a0c098859f14de129438a84db097e29cc20f83aa894b12945459501151e29943c28a8326662a3437d88e911d628a43408fa110ce3f9453c47158f0a)) (q (ReplayFast.packedGroup 6 0x2cbe25584dc96571d047494b2980ba15440ba4b278456087c66c95cb1bed1f8e3a08fa48f931c3438784b121da375cb1191e1253a484a3abc4592cc116be5a58bb3177502be03f8769014202bc072875685a7145c6a785c883c71bfc08587e305b505165d582d316f6078c5958b4f04ca16bc5938b5f165205143cc875d178a2cbc5df8517046e09942298bc1178e4b8c2d187c906b64dd45dc83a529312cae13285af164e2d7c59481450f321d745a782d316f6078c1708b2f16552d0e29195fc965f114c5e38bc50a2e18a42d187c90b922ee41d283b30a4657f45de4b2b846e19645e08bc70c5a281a594cb6d164f0b4c5bd81db175516be2d7817d030a2d8c2d7818505a62dec0ed8b948b5f16bc5bc47c98c52168c1da85c88b5f05ec5a782d316f62ca45958b432c1e15242d78b450322064c5938b9d0f9202ec5a647c988a64d7c13285170f9218a42d187990eba17241da8b96964f2c9c5974b4582f6583c5b48219168916be09f845708aa16ba5a1cb2b168606440ca8b9a96872d9c0cf8b6296572cac5ae8104964f08645934b2d895e114c25391df0eb20de41ee4b2b8a922cac0ce81a117352cae2a48b43165a067c5954b4385a62dec01c845508b204fc02c80210122076c5a482d316f6076c5a7821917492ca65a782d316f604fc22a845916b22d445d7854916aa0684594803900b200840488b42975f2d445a78b5902f62d7459481a116aa583c5a1c21916852d460bd8b51032a2d54b0780bb168516be2d790cc969f0b4c5bd92db01762d3a5b9c54f02ea2d1e007861e85a70b4c103820917622d1c5bc4b5f805600a45a84b4b87622ed2169c2d317252d1e22b845928e50b4e169824b168e0834245820b16be0aec5a54b5f96be082c08f8b4e96bb06ac9d14b4b969647e45d74b47840e082c5b98b47023e2d72b7ac45708a6122c297828b2de71bd435a47cd8f9a15cab77c45308b24d0aa94c45308b254a2b76c03b2a595a9e28881830a7215cab3dc6492591191e32385ab0c35598e0d7939eacbf00f4ae7564d83760922b22c45708b209fc1304bb3876a2eca82ac4eb09da18625dac3b317692b96214842d15c9349e24990549a3f038c94a4d0780f23f6a571c425085a2b8a64dc56708563b1a644cc9b19123adc1d98eba9937341c76583b11935341e1d783b5191d0aa668f82a91a0e09d4693561995460c74563560ba5662ac2b00d56b08994ede0128145276e01aa7bcc6d51ef157961ae8e1eabc73c242695225866a4894b3d55d3a47647aa7f3c4991fce4652a6dc67f29b5527e04383f7293d572632692c8a61304f4984484b8846212aa16c23d2859387e0198e1e8f7f0bbc3df55b98e1e5a9aac3c2f9024d3fde3d68ff6aafb1454b055093858a424aab3c5171ef538be22c8e2e86471474191555d873a5932a63c6672bc530066008176812b0254a6347ad8f5a05daa8cd5191585417e24a905ea85b02c4a16554189365502a15c0b12855535607b94d4aaa31254aae54a3898e559aa09c07128254aee26092ba864700cc19154498e66412e82591a0a8373d740bc54178d9e152437a53dd8d9e15f437a52d582560c2a45fc423117d387e28e92d50291370e28b8ede9b770a0406f881e9b2f140478d4d819b2e063c6b8433389860cca6bac447204a112a6b7cd6f1c3e56e40c2818d1b0135be6b78dbb032206646e14d6f9ae235bc0cf8d749c3f05f40c18e1ea7ab30640c08d9aa6f313b4b0c534f8a2e4de2937d4170cb149b61ef8444a4d301d40805253a4a637b410c8cb8a4a7084c1088cf69b8b313c638822b1869334e6e28e490456334a3c8c7910595482e1ad8358a3270f7c1ee844b06f604128c1c8172b91444e40b881ca1f702740738110a1b3053c8ed50799d8e3b2c3128ecca0d301940665049a33e561a803d1d927050f9e1c683e72c8a1ccc407847909a5329e40d87770199328e21e92689943130c23648dd81c619d4681443f8cfe04c46b64177887e006c00a812b11ba02dc21f812b02ee13fc00d84f9002a049c0e8862105ea02c40bc8ca11946087c65348dd8036005446e4f1785f24cea46ec2f911b9340e8008cdb8f1a21cc7f84b3f897e42fa49dc4c31d851e16203838d068247d221fc785123a05dc21f890d12762cfc4964c8d887a179cb384b3f882e57144078fe51a0524ee66d88ad02ee1e1448e843f121a126420b84d310261f5c85788f10fce204418a8455062e4f6446d90e72a7e447c2aa8915070210f447c888f0cea1f847d683150216422453e80e308ba24ea21fccdb115a1e1448e8455062e10fc096941b1f564f6435d89250d62236c4828881858e237a21fcb3f0f0a24740bb800d0a06006c278812d087e3eac44788f9014e2494358840d013e241435788810cfe11046464ec1925a394e35e8ddf8e021264a244d998cfe2412681c7010d7a18143994cdf85f6580266dc78519be245459f8cdb123a115418b93d911b61b0468190c1124a1ac437f89050cfe1254682c7171fae444a66dccdf167e05dc48a84190f0a2474486888f27b6336c681c5550ace3b044784cdb91b61b0424c84d310261f9c4088fd71f5a042c281953b0dc6231c33a8cdb029e4d1c1738924967f05dc48a84190f0a247449687010bf2464c43f8817167e57144864b3f82ee1e1448e8915125a17e4380919310f6) (q (ReplayFast.packedGroup 6 0x5c0e25a9363220927e622989f8ab0715d47d995830de15c06008800501f15bfe80d86f0adfb024c09156fb872e4d8ab7cc27718f53e1e2d586431f0d3476ae784ba8a8f34742a38d0cadef1b4415f56df80f2164c0e35611873246ca8c7c6751f6134d694e859a9a37001c68d4b6184d62d82692c757231d09e669a827904ea09dc68642799a4a09e46cd52e7a5ce308a8c7cdbb0975356611b80cb017e30da6a1c4eb231d34f63608fa69a73538417083089a6f34e469b8d429a7334e46ac817f1a7934e60c1818d1a71515e0719456a69358441708d5e89bf12fc26f5259885a19026aec057016e043c99d4d578aa24e8a6a9c61d20aa49621f5c5fd07d534ee00b934899ff355c6a9826704d609a46ae8d3b292233fab08d6112d6f0bfc6af52cd897212b496656a38986043c051839b267e12ec2f785db28f11fc605987f0acc3524445786f69ecf13dc7b3561f908218f2aafc4c72abd5846120830903aa571c96b825b265957f60859222ab8f4b5c093949d2d563d62a76c6891ad93e561298f94a9c74cec25690bea9c31b341298746a97312d43a08402a933130c80251338bde131cab54fc3816245d27aac5131ea927ee41b85c893e73f0c87748bb9f7e22e60719132916f58cc17588b58f564002459d631024922c645a88b10256234c78b82f9024e043412d88b325660a92459c9fb2dbe27ca458c8d302560be40938f17116222ec45c95d4916304ac88882f9024e3c5c086810f0dfe041c08180e3256200dc02b88b31162008245ac12b05f2049c78b88b5116e5752a39c12b05f2049c78b84b90e9218440bb80192ba91ffe33a82eb2c351f163e287fea41b108490653a9a0ae58aa3c0c5c90eba1e0299fc4c324414ca612e931d0cde1bc2975d5df2b8d4b8e30f81fca07f108481f528f8636519a8f9c31b23e549ce99480fea48b204c3f388111e2a125ca3383610dc548ae2b6922b206947be37e91ef0e31329e6539382a427204486b51bbab6e0af28ccc567085618fa3e7c5151ca21f3c2e6512f84ce09ac6d951098bd20f7a866c4c5297141ee3669150a0ef1a147e3500789163c6c80d4ffda38a091c92286f49e1b4f8c7868f829fdb015c1fb8dd69e6f0a14a2c4e5d8c4a4ea2728c515005a0c826fbc6252331375e04880b69acb14440cd8ede8ce71a3c3394d4f8bde5bb266dc4c707b92f1e2619086978b130c8a94bc18a4a06dc2cc4bbf8e56131c0534bbd835a4df25dccd89183d2ed608594ec97671ab48054bb19e6e35925d7c24d05da488a5bcc10b29c63fc2593c2a929164a6a463ce93267e397a439c70d0e1e3fb497547e38a5e51c23d8c2db0132587a39ec2c3049a1cf23c6ce3119d21cfe1088de084a71cfc129473d85da05843d84587a85e3fc22a3cd9b04d236321f0c421251e4ad2129c3e104a61e343668b270b0e042c386870f09561f8cace873d14c6236c5d78a6116f2141cb7586cd0a8e0d3c3778a5b0cea125c7fa47e390e6094a3e4c25d1cbd1cf69e7873c84a712ac85f878d0e0e0ba46af87c90fc60bac36682528fc71e3451a88c3118e1b3425c84b1095658442f98129091e02a41fc833f0a9a3d4c51890112376105c519900707d91f263c688c3118e1cf639e87e30f912ebe248912e974b170c5654b9d82da0afa439c70d053a097438382e91ff91e3637c87070b0e2c9c1f088730e1a12ac7c5948b0f1921ceab688731472447451a487390e61e1c2488495159921ce560908f15891e3625586f90e0e1c342c38b2705d20f845d793db0db2042c2588f8b01c6044c7d68811174a1e3448c88730cea2e7480248738b0e2c9c383810b09561c347c580e319b6044a3c6c10b09561c1c3868f8b01c6044c7d68811174a1e344399074973b2e742a8929b0a6240425d7c25d175e55b43598e5d1762447451a824d14c52ec651c824d14cd2ebe12e810b1f16038c0898fad10222e947fe8a63211e299a5d2ca39103228d25cecf8b1737522c15e4b79907e1a843774b2789723c5c5934b2f8852493a593c9790b0e2c9c4d486810e0e0ba438684ab165e522c7c58b66965f25e43838b2f049a46fc4c54b2f85d2397a593c88f11162c9c39ec6cd0e1a1c1c12e95910e7a1f22593c9790e0e0ba459787411f4a2c9a597c979111e222c38382e90f922c9e7fe898a8b0f1c1c2c389ab0e7f12e478b458789723c5c597870705d2161c386870f096251b412e8a69049a396c5cd873f164e2de46e64b9b965e1c1c2c3946d14d20934386825d05d2584456c82c51ca120fe291852120091cf625c84ab0de21bd42a1883e8b0f161c3a084b92675161e1f0873d0e8217cc597870d0e0e12e425884ab159e042c09480a90b0e2b6424c907b158e3e2c5cd848f01c62af419f8113082e53841f645878e0e2494490873d0e1a1c3c25884ab091e15347a983f90a0e161c8dd8abd0dde2b1c20b86752d6d2e6e25c84b1289e5a8a597c707097228ec597933a972f002403d4b2f8e0e0be451d4b2b825a357a1f0c12d165d094e2588e931656047c5cb40d981b200a41f08252972f2de45caceab19d208ac6f04b798aa2506a5b4c2691a512d9e3598eac96bf4004939962a96ab2d543794b598de604145aac8af05512d4608590771fe12d3e0968124969b017497a4b4ba3f237825a4c6f909563eb47eb811322121c5a5a2c0432ba1) (ReplayFast.packedGroup 6 0x2a6c83791dc91ff2b0c5648781a1f24a12155c8490f5a131cacd86d105551d1e49a88e1046a179c311810b11fe240c3c082fb0db245245088ac7158a292437f8819223a19dc7d2880f10220afc12587bd1f5a3f5c16e927b0e3216a404c8f5512b214d412187471eb257fa3c0c29d15921e04563884f909e3eb482b8fd705e20362427c81110f20bc4b6c47819592179c17884c715921c04482890102161eaca889001022a1b4407180991fd2560c082839916fd0aaeac1857523fa1bc438583991fc6349415e8aff002205d211ac78111c224d4530810b11fe240c5619285101e20443d087bd1f5a3f5c1558ac7022a044c37f8719013a026c2e085bf0dfe0bb411e962b2076094412780ed0ef220143a785f702ce02b411a42ab95864a144088fad085a298442784cf0bde25441558ac4893b1274382915d01f60d2440042ab9caa280c36084c7250a205442388130fce20447d6810b022a044c04c80e3055628cc8ee9537153619d47d342ab847a1b0421682c5055640e455a918d1535254638389051202042c36693cb215628cc34d868f263a044c12695d31726038c731848f020a0dd4225484f926e2b223c0c935109e23844ab862314c2042c56386ff12a22b148498819223a203c408867d0f7a3eb47eb9001022a1c6401482ed05b60b642d4878101d9254648289012b46449cb4f8a0305d244a2427c93511c2255c530970f12a2188c0858ac715923f04877887920ae3f5cb1582db1f421c6412885a90a26172441b884f10461a324abca6115022b1424c882310322b2440990ad12ae1f9c33a921b14652a064808ff72c4e2b247e08a3285570b1412682ed0932105c05884d3101e1ebc3de87eb05560a9c16a8483043e0fb2524ca33158e4acc5624a118db2566c9e790ed1fee588c80c8fe9224e160430895b32b2246ea4acc29d02162b1c56286ff1032203c40887bd1f5a3f5c9fa80d905d63e924abc2e72a7125461778ac891c32384471c12b05f23c5cac3901525ae12e436c86d304c61d2496d932c91c324d447088e302562bd458b895912ae10b482e8b191032204c3eb87e710223eb424c8b1715023954508934924322bbc2b3895127c2292257ad08d162a10b426b880f1fca5c424a8c10b200254ec07184812a4e03fa471c93511c204ac57a88e3211a0bd4b39812b024e3fac4a895d495eb2c6440c880f10221ef41228a7f2e1e2c6c7dd8af5294929fe122812b208643d2471c8e30e020bbc3d5906491c7423453f48e19ac24bb445a88b7ab3604ac7df93e7279e416a45ad70f1f7e038c45a8b17085a4b2c80048b59f7e038c45a88e111c622da976c12b258f0b946af4d618aea371cb87812b1f7e4f9c4a180372a02358245ac2ef11693586071812b021603e4089801125ae1e0c0bc82eb0f7a35249768d60a4534d7c3304dc79f7e4f9c01b8575098e1eb491495cf01f200740868dc72b061a6cb0850f58bc6131c122944105ca1c2c38492c721e95c668828fe2928743b42c7857512852bd61708fd71f5a1bfc57a57178b7e209257ad0010e2e515c0858af505b95c5640788110f7a3eb47eb80d8ae2702a479157119fbe422c35e8b14ae1f1c0437f8b1aaa232b2483e8ac490931b4426387ad1091540612293e090933c3c34f941510912bd60e48af4a687131c17285ef28a548a62f193f8a39f18fc80891cea2af094c8f44ddf80e603cc08245df82aa341a2e9c5d30bbd341e03981bc95ff15d48fe8afe96b310f403c8a8a9607131c34f8dc695c33eb47eb8ae095ff05d49d1800526852bee2178d0695eb3eb47eb81150e320264a2d4ae182263e84071867516b12aa605295109093212437b4a718972437a520c6cd0e9926fe1e48204926f10b4ad34935955224dc49a8a4114e2567c5709157160626fc57f86bd15ea2bec580c4291bbd29068ab8b03137e2bfc57a882315f526fe4df9157160624dc49a8fbf2c66038c17582f514e229045808f9f23c9290649b89352c660bd45388fbf01c648a452090f10d961b3c2cf5229937e455c93a8b02a2eb0bd436882bf2c823fac086812705c60c2c40f9500a2af2aa449b89352c692bf68ab94e095eb2bd457e90bf245204b4b2484ad14e2048c4df8aa9256e2c0cb3b85fb0f7e3aac1708a4095eb04b489a8ae1217e592425684050872048c57a80a906822aa45a782eb21822c0495b8b030df645d27fec58f1ff948a649b8935155243460968107205600dc69040d9821658ac7f8900124f6434406c51d7825a5afa783c3e923ae3c1a5fec18317f93c3625e9229107e3c32080c12d020148f6719811f19a90c8e91e8322ae1b4f1c1e49040aba300fcae856d588364d6a945cc1f1b46066c752512f9f661c9a814c19d1add39ae360928a9bc7199c36e4d8d9bc6395c6c682751cd53816158854696d32da472f4de3a25e366c1378e8c9827304c6d68bf70342360a107d0291c4908261078de3041236e2107c207041e38129d7c20b1c0506760ce8c13275e5b54712817d1bb15b560bf96d4833b366c6c1819d030a2fdc9d78d76a47f304c6cd8d83033a2fda609d23f18320644609523f832e48fab85c31706320fec0bb57098cba150c3305707898a1c2434a8728aad33b3410f8de6a817132ca054e178a5e05740d6813b2ad24a2479c8f790579344670d8d1104d2385ab82d2db0cb9))))) (q (q (q (ReplayFast.packedGroup 6 0x2b043a3849914de4c5a182c117060a04b41f58ac9217e592425684bf169e048c49a82eb0152500c55a843514922a6a1f5c305022e04b4563810b0dfe08f48618a6105da0fac49a8425013e4ad458c886710e221bc07187bd0eea211c08082db22da019411280ce87d712fc89b84db153610142188567068e2ad2182c117158e2b04580874682c708f41f5411985f61b6421d90df28da12e4b5096ea822f045c44b8895025604647df93e7006e0c144e9816313ae560c2e893f901f2004406d81232bbe182c1ce9695274e0b94a4d416382c624d408c8117112e2254b1982f511a627644c886c70e020c144e9895513a2108c17590ef28ca21d443c89c7092e3f5c4d8894d11c10c1608c8117112e2254b1982f511a627644c886c70e020bac0958163126a17ec11e84250e7621ec43e887f0f66211c40b916d13ae4ccc4e884d1262e497c4d8847b12fe4864126896b02c20aba08cc11702c624d44ea8905060a275c9999337023227444ec93b525721264a224305920a045c4ea8895112e058c49a86ff060a2644360895513a21264b1a89d9276a510a4aac1170256058c49a92b7226a27649da84e1136210e48a389c6860b058c49a8905022e27540958895112e0bd4346959f13a226c420d935b102209147eb830520ea0b844bf4905822e27540b1893513a624144eb9333266e27444ec84211ca5241608b89d302c624d437f895513221b0450789d1120a126421089d9276a21d2507c1171322058c49a85c3256e2764877887d108e109494b4955822e274c0b18935112a225c346959f13a22bfc4d84953873a16ea4a7c87d108e2a024a6c4372501252e36a82ba907700dc41d807a91c74c3c0fe4117a5da045a171c2e528f5046609582f505c60c2c12395c6822f042c0b18935022e3efc07190891f5a484a08bc163126a0464471894b0256027c08b84e11a42137421c84ad02465404975411782162c445898a7b05de3f048778a4710f23eb482b8fd705c2045cb1594571fe1252e4a58163126a0bd4095812701520c2c11b88be929704ac17a906109ba049c7f596731296575245ad3a910f1046645a8163126a04644a7894d21a20eac95b8b17021643bc43c8fad1a42038c8444119916a2c340b189351f92046245ac163126a22d49998425021604ac4a9895522ea3efc0718a0f250a3c2c8444a0f94f63f048778a4710fa211c92f495592a64ccc212812b15ea2c3c53f8a7b05de43bc43e88470bf608f489892a3141e48645764953a66e4ccc04f810b1626438c9424947847a035245ac163126a251c3988163126a027c09588b5150613749f384ad024617ec6c49677193922d63988935084a027c0958fbf27ce038c01b8b1912aa254c588902b11692c6608585c3162b509408b4947884a027c0858947256e2c6c2e194252bf2045a4a3c10b128e5ad49424947884a027c085812b16262c444a3894b11a63c5c2e192b5161e0434087942510de045c42380e324e643145074b0189320f8257fd4fd25692a360028a8c95df21e443e87dd0fde52ca1f7c4cd071a1814988887907de21f245fc09f117d2a062fd954e92931bdc36586b6928b10cc93c8bfb2e0522c68c386050162412a3ffc5430de9058eb5e8163074a1d1c58687ff109921ce14a820101c6431a426c12b28f51ffe1d2874713a21ffc589812b02c62c344398b0f128629ec7e0884c90e70e943a387ff16261af484588791fae0b941708b1125523fc2426c2e1148d1ffeb5e83a50e8e252c4a396348ebf21cc9f74163ad7a058c1d2874713a2042c3af8a7b05ca0b845888a471f822c4c4268b0f025634e43ff9018909b29ec4e88a471f822c4c1268b110216252c4a392a924460bac09596311e2d1d7e0b182e10ebe1b440958103020e58f406e82bd2d6643b23afc3a50e8e058c1728b1105c2291c587907510ce3f943af8fdf16251d7e1708f948d1b0bd4b3990d08ab738c41818e928a8317e4a244163ad7a058a23ec567068f0d0411e875e82c70e943a38a8102c629ec0958b0f293639cc1638a0e82c70e943a38a8114f62744095816316264d0c588949b2d3e44a445841638dbe042c4a48945074a133438090ef0d8e3f04177887910fa291c7d690571fae2ccc588962b1fe21c6416d824b04a219d42e085bf05260a54346814f01c621345078117100a02042fa81630ab6150423e8347072a1f72540c3a50e8e22dc587812b14fe2c4c17b9349060929fe11e894b128e0bc4acf8aed08564a8a538c1c928b5292621590bc942339cc6948b6904ee207c75649598dfe578a3a3c935046a268c3a38905912a225cb1a474793b21d1c3c089d28e8f268c3a382f5112e2254b1948ff8d7a2c023a3c74713ae1bfc44a8897132223fc4ea84990d82424c4bf9635025627649da8875082e10a44e389b124664f9cb0b8103006e03bca0448ff825626443a389d711a627649da91e510f23f5ca8088e1932225fc994824d1fe2395c33a82c3238a25aa3a3cdc714fd08d649a88e1046a1d1c47f8ac3158e1bfc482928510223eb47eb900124f61c6407180990b7a133c17d946d21be12ac25a84b923260f741fb812892af1bcc08296b3057d254653891ca920b2b1c561829d15924a14481c2f12e2923fe08588ff0e0e46e42f982fb1f462b145618819102220547d68847085a08f4a8c863f0ace) (ReplayFast.packedGroup 6 0x573c52183ab14b33e7c7ef4a43a0060bc437d8245148615d433a8fa110ce1ef47f282db22de1cdc35d820d043e506c6e44a539456294c8254a43a38a59846c64a2b96462944544824d05da3efc0718b5e944b234451a8a631f822b42468d5f1026234845158a430756296454a8fdf204a21e44688a2494b304c47df902502163f7c0718a7514b221e254ac1310df63efc7f080e329c6045c7e982eb0d1211e49f290e0948728ac0988fc114a6042c8778fbf204a21e40718a4314b33eb48444a5385e2479443c8fad2d1528ae690813114a62a545158fbf204a3f840718a77022e027c3448b5094a704c45d78a5914a6042c5418fbf204a10140718a450b86027c58a4baf826242445d78b251f7e4f9c8128fe1049a4ca468d80371612029c63a4bafaa26045c344810b175d544e37f82ed20761ef4a8950918d8242449f881169a4304c4af796bf27e212b409192eb1a4157c617e8904a1230b148484fdd85e63f725cec6db17392d2e7558b4b19d14a8633a867f212a0c122c2d4230b0a54dc3a650538d7a4384829953ea4d303cc9344d07829e0b9c2f28243040a4a840458d06a0ff03bc12a92d29a0f053c68382b102d641fc14855d3912e21e2ae8d37d00ea3c8aae6d71301a5554e2f39552ab7f0db424755bb821e04a2acfd4871b9148de91b8204a9a75a646ed528f898e17bc33a928f2ad5341e0a78d0728394cfe121941c97671c3c25593db01ee2eca0e6c705039a0b6a993c0990aaa4cfca694d079a0e4c9aa12c165284916561b98594ab230ed4754542581f60ab2924c099039250928bed17d2d3a0402815c4950cfe40aa23ec41908f93dde923843b24923ddaac3c5d307ad55f607180650201274e4e990be88130e5ca4b91b287cf10241f353578d464d5a72ec50b1cb944262639108aabb063cae64d65804a3592728c3b51ca119ce3658672a8d70a14a354027804e55f2aa7c5112b75268e08b89a2aa870104b46553b886e5572a9bc60d0c1218440bb8506aa4f47ac304860d2b7e05dc7d948c9803e23228f3c31323cd547627b963a9cb71b3cb5c4df7ae1659ba6e6c5371bed33666e68cd90456396a89bd13729d256daa8dc6db23393e2e3358f8aa9e73b8ca7954e79f320a34804519d891a1b548ce4beb81762faa356c6ad29cd546604c9556aa233f0454247758c0a1dd2a80c42911512ece5d98506a9fb444c3e154b38bc6529621e945b2ce1525e36d9542a093105c3029048a8cb0fd424751d98c0a4762a2dc39b1f320c9421e80f12bf54fbe1c693eea8af20e42e445d58baa413ca4b544983920b52a21c6ab2a6d37ee7378dfb044a33727f7c6cd0b021a943488feea88305741014fef8d9a094c7f7542584020a2c0ff507b8d9a455c83d85812d21505eb6482348b031a842c086eea8073d5c23853ef880e45fa199c0f50665403e12d900e80b704b425e94311e7e4edc22986d1279e566c08181071e5a03c485e83752b6e016caf882bca76f03dc88c53b5abbe3bc29d4d34d20412c6e3028b1aa7131a9407b96f1151e04149a986f6a68718448f4532d846a027cb6e90d6a16f02c485b51d988124764961432d865a11c2980c4ad021254728ecd1d909ad4b2e07880e0a553087470152a7843a378294bc3fd02ed4a4e1958470929b170c4a652818bde481a46ecf9911ba402293fc69d203149ce33a900ca4bf3f948b7525daabe5a1493c501d895a40728fac41723e948c621b955d26c6533a832d065052518063008732a44719d493f521581e6055c1485213a0364e1a8e5c6cf0d96511a5acc48d0b1e2d6477551bba5d6040a85ed23311c242f401051a5894e12bc1ef5193896604a28c6c41f00d24ce28c3c065250d1d4e3a8875301f60d2c2434db5845636d28bac5fb1c99451e3688956a1eb416c15e50e3898e4852868c04d276d43262a68f24a18f164c7759240a18b03cc1738157053542f64eb8858a16b44f40104f0b9e160f6c1ee83272349426e20c85f92602587a832d0c9052141762189044a0b7123c2a89624a0973f045274f738de23dcc37a4fc58d123f1492e502ba526118a80ad41727453fde12990de9fb3184484d4fc985ce4b3a7d1d4871b7d20f6249883c912f3eb482b88969e1717b49c44e578bca0b9c0a7824325424a9c95f808b177e13d400281791a0d371e211809f27a13656275858528e1358625f843122a5327636c82fb057d2e4e7db85d9209d2dfe01a8d87014d2cce30f92db2df92c6e058966896330efc1e684ba962f07f4ae88200962700449184b1183fa52bc1004b0fab362c369e7912695fb1b3417d951b28da2bf4308817696030c7c8ae4aff9fb2448a57ad6e3101d2bbe1b995b6932313dc4c84aed82c23722540c6cd2c96592485f84a7091e0dcc7884a7f948e0afa44bcfd7112d29ee0dd8a6fa0ce0412523ca472372337c2588b28948f0bec2a7937d02ea04a403084b327b11d6e07d8165015a019c1a2875a941f081c16a49d78966048a4e9c4ad0245271e68990031c3126c60588d94932313f430d497f8bde42aa4aac56b0c7d2536210863c920b42fc2568b4e91c348cc05a8020912f58acb109000860b0c1408b8ac2912b0e3420585fb099a042c7ef870115dd21d62fe877581624682182c305022e2b123a3c4bf0232136a39dd06723b90fae0b090b52a7d0c1618290c1022e)) (q (ReplayFast.packedGroup 6 0x1fc75595c919d1553e0e98e02a71f553c0ca8799101202ec9c78ce91d5657fe32292c8abf32eac10f8de1035e2ca29f2d5c9272a4f927a3c02d1e8e0c82af8c37f1fda3a9472e8eaaabdf3d64674542fa096133c05c8ce92b9207646af8eab1c06047ca1755d3832e39ca0c0cda3183e0ed470f928b03023784ae3c0b91f1233a2ae0cda30292064473955ab990638c482584cf019256862268e9ea61b38c482584cf088a498c01c8057261a06e403d512b83564e4a497c543037244aa417cc830f97031471845c58b52380a2b7c623183e412c26780c71d3e19543268eab0ade0f8c222456f8b463a9429b850b183e412c2b78e970efe368c945934f0f1e1e6440388090c0e394c2b8456f8b4614dc2858023076a0d84ad5892f0f961f449218807107220bc30385c50ae615bc35e81a30cee4a32ac8c18b1ce5550604081d91c055476267844d2a27031c74f551184323aaa4e5c3b307623aa4b408e968ca3194475243e587ca272aa79c2251d55538e5d28e02a94b047ca4dc2171d2552261118e02a8fb0ecc1da8e9f28630dec74b542f84463a4aa0dc1831d490c0e12483032691501670181b5035e080c6f08d892803087467453e5a54e33a29b5ca6302c228129b0c35b08894c961fb8f26a5db2aac560831d15394a66053808b275d488e351833ca33b047c6af4b47968e45828bbc2131bc1412e595904aa2eb26b4177898aa26f02c44d050e185da262a84cc4c128a5424674b95911905414e2fd8f8aa097357c09589a4a04b16dcae54ae9a6d62ba420e8af69fa708347014bb98192030c0658bb89f8b047c6744f9f844a33a27c5c9e50bfa273a7b2c9c5063a26ea782d3951bc12d2e103820b041a2d2a280c50109753bce17889ac96bb2d745674ec3935219fc4d14e918cfe50ba63ad65913fd2ee66748bb91905313ea418f64975f39cc6d19657032e4e5460f4ba5841a3aaa5aecba515552d462db8710916b43bc17788b4962b43bc17795d295c32de456e4a958ab6357a53ac2c51ce529c6071902294db05846274739a1321ce252cc0dd2645294e517831d1459294654f831d1559292e19994a4948708f411c8a12947f3e2c8054a2b88a653ca474d6e111d1289e11f918c944b082c674494382363bea468c5fb0c0a2ae244ac3972ce1213611e91748ff319d45bc47c9813229c2361cde10422081c1098ce91c0617fe96d8eaa87d302c41f443ef886a0d347829603191d09ae1788a4880b7016c976826a85574d24186426b84d6016c8608a3515a20fbc53185ff158203a41558a5915950aae56086d105565b347f486f51f622aac5029223153917fe368890d1212114c9b2869d243a1bcc56585551e523f7cad2887d108e40821f7cad11f8228d2172c23b2b8109ae02d90c10d8604ac3fc826b022e04ac3e483ef22ee045c24a85ff05e2289c845810b0e0221e482b82db03920b94525905313de48645248a3e85cb0b942f2824529362c44393426b825609ac3fcc2f525ae5aaca4e82e52b4109ae13587c996425444526426b8ff204ac1358a4b14a20bc45138fdf10f61f9c3d98a49147e0fac90c89ee87d70b1c1f5426ba2ee1fe4172812b098a50c43e4826b0e023f041d58a6d1fbe11ac178887910f6415c3f38ef32432092c4fb815d2532537a135c7011f820eac7ef82f110f221ec82b87e704d63bca3fcc2e510991f261728a89049a5c1c3e446c380b6430451a8acd02161b0c9928ac08d871b0c51a47d98fb253aa361c4c508a62b447e08a630e02042c56686bd121a2424178908b10f221ec43e8fad20ae1f9c3f78ef305b6092c0e486c3159609ac54e846b29e2536488287f91556225455b944f0daa52242838725073a19d44fc94df021e04345028021016a504a3fcc46b220a1314a7884530bde25fc7cc83250d2a03c4b5185072bf65654217861c8d87131422986bd121a242436194310ff22a7423594d929662aac464868d156d232621b919d289d1fe635e890d121255045028107020601b40788775004248cc55b46c388a6243448490dd15560ccca598a9d0eea2adc9b08433292e10248ce811d05751a36302840d016250022ffd08b0fee42ca135c49b2072159c13586e287df2944544827b1641016e468805b07de04ac17a95c704820c2a29dcec32ba90fbe5678a351212243456882e90df6042c1788fc5280a2b0456684530da2123c19f853b020e040c01b885901e242f40108ab7021e02c41f78fc302462aac202841925d2130cabc8aca8a772b445678a3505e2501456686d11f8a2b0408586fb120e242c570887921163f7c98887370a761b0c5658ab70be617fc3468aab0bce130c219925b22a6047c04c8e911eaa2de2346c09f231e2de202dc7f90d1a28ec51e82f1025a016c51c90591fc255b23fcc68d0ff11ac609889432c5d1a36098868d279e1ac446447f9825a1fe402d8a2515b21c04178918910f23c548598fe1158d289602d87f9144a28aa02dc12d05d21b4402d8107020658f401b8d1b08b2037415e90f52a3a44dc0d78b5d014e51f40fd4a2b825a0bc47e28fe115892896096940505d6418485f47f9825a2b7437f8a2515b61b4402d8103159258f43fc845901ba124c87a92191549289656e812d20ea21c43fe90b31fc22b22468c8d1144a28ac5298a87144e0bc40859405150a3efc9f380e3006e) (q (ReplayFast.packedGroup 6 0x37845dc8bad80ae01ea4e5c37f287124be1bf892e938338c406b813303ba380c0dc939f2cb1138e0648c8281af368c1ff80d71d52138c417c1fd0d8716d495f44e39c623a940ca8e9f0c6a145c01383a51d5658146e68537106e0d6c1ae8793105a3a5c6e185711ce600bc73882d71a510ffe71880eb0d850f967558e9f004e33a41ff83e481af035c10240ebad6604ca06bcea91c62368c28b8133004e0e945d48bad07923a5c019817d1d4a18cc0ca8dc306461e543cc845b0efa1d7440484e30b9e17242b887130b4a169c36f867f29763ab443388710d661f1c3fe82651d0e035c075417d9b4600cc7548e310a2e20bc6f0817d1b861e643ae96071d5626f60c9896f9fda2ee2417c05903664ec2099c133183e38c41af8027079e0602099cc1f1c6204cc0c0465184224b6c67441339c62307c099835f81963a7a099c1331d51064e1038e028267009c1e48e970a2a04cc60f8e31074a077470185a903263a943198f632b51064e09981dd1c06009c7188c1f03263aac7188133183e02fc5de8ce883270f2474b8515074a581c41b8f45042656a46f08ea50a9206b40ee8e03041657ba099cc1f1c62009c09981811c62368c0c983a5079e0f5474f8e9706be387a099cc1f1c62060401383a51c623aa46d18517183e00940c98dc30f321d740998e9f0c6a17242d085a9257a380a099c133183d0ec6b2c8e028267009c1d28e311d52368c28b80250326370c3cc875d2c0e3aac3cb87d107923a5cad48ea50a8604cc0fe93252d0904ce31186490b92168c7554027804e20bc0f5896f1d3e19441ad8da3004e04cc41781f1190600acaa0904b2c4a1d9c3c983b11d2e4d4c4d7cea50a2258ec9b743b18a3a0ec47a34651804e04cc41781f11906412cb4089cb1d2e26bc213835d0ca227024b7c1332096133c417802703b2380c9f28eab2bf23e7a417ce31137a04cc41780271c62412c26781df2c4120be718882f137925a63b387932b8120be6d18e310266009c82584cf269a320c417835b06fe3a94288938e905f412c013934d190638c4ad586451d561f2e05d8ce9294a357a099cc1f0f963a7c09980c7190504ce09981f1004d1f2e60f8133004e07c4a178c82876745dc7554133983e38c40998181818a320a099ce31004e412c4de95ff183d009e7548027190604cc74f83b3105e412c21689c1048a267a099c82f004e320c754904b099e0604b1a8ea50266368c0da803926d23a5c1da89690f960d6cb0847cb80f601642e3cde1062306347394133a096133c41781812c6a3a940138c831d5204cc1ad947d06f6584474b4133899e58d47528405089a188c3268eab2c7614dc2d181330a160194b2393712bb61e3c3cc84971d2e1d7440484d3007645a42e3857110263ab43eb867706ce0c44402456f86f21dfa0c0c0271906307cb118c1f0ade3a940c081a31ce50606754856f1d4a20bc82584cf2b923aac31281810f9625bc0e981a92cd91f2e41782450486259a2b7c181183e20bc0138c831d52412c0db86551f1254746f083791d2e0ed4ac889688303009c6418c1f105e3aa482581810ade54720c0c82f004e320c754835b0f96060474b4bb9842233a2497c649125d20be718882f137b2ee474f482f905e307c718802719063aa482584cf040a4da474b95f1261a1132417c027105d023602e8dd6804f009c754904b099e075c0f48e031b4601346c48035280a029c5bf808d06c23a7c7b589bd1d4a060c7829670937b3a7c825935306ee3a5c1fe83af082e26f27b5c42312d10d86b1e92a6809b07a46d181d71c06133c60f9631004a3a7cae9934f0f2e1d941b08ce9009a0894755864d089a0d6c035436183d2368c9a787991012145c0eb8e032626572474b8eab06c2087c2268de106b63e249c68ea4804f009c6c48ce9006a4a6471840279c62009c0ee803f1ed6380ab25ca2526fa2e925decbbd2cb12e965d28e309ed7592c0534027983e3aa47188da303264d3c3cc88090f2e1f4482584cf03fa022c053803d008234a474b80271d3e3dac755967b1d4a18ccaf496a7017e3784a4f8ce8acf759ecb42c0bf19d13dae60f8193269e1e6440487950f76145c10982191bc233a47b58ea52bd24e327b5c1931ed60a747398273059559c6a798ce8acdf0f8c9b05659840e37829a6d34d1c61592e0438a24a69b133c0f28e03041a3aac32292c914494c5e9a69316abff38c426780bf19d257fc755820d03ca380ab1ed6351d4a58ee0cc8e72a54f075c70185172c6a3a94953835b06f63a5c9f281491d561e64404938ca54f00d40eb8e03089a090ca07807b19d2016495356358caa0dfc22654b99c62077470194b914494ec601a93b0ac670ebc70f4ae588462b92a5cce3103ba380c1038de1293e2e9278ccf19097652e430c55d39b46574c60f538d8c4a4e321b0c6230caa19347528eab06c24e32b18cda3183e574c28b8c1f269e1e643ae8423085a075c2e2c5c50b9158be105820719d237840d5937cac4b108c0505623817233a23e5cc1f0f96368c60f835b2096133cb118e9f06f23a9494580b919d25724755862526e1588e0638c1eac43380cb108ce92bfe2e92b10c211041a37848958eaaac3f38c464180c91d3d57c61ad947d0a2a39443e880c91e8e02ec41c8e9f010233a4af88e02ac2339443e888390a2a412c2678f471cba) (ReplayFast.packedGroup 6 0x1caa5e9cc5318ee062c5e94f5f89563d7a7b1c4ab237914de25692028293075c0a48de11c060c0c29b414983ae07a4b36864b0c9a3aa46f08e031b463a9474f81830002052410e8e97262633a276fc3c31ef937feb8c8fe3098e13bc5fd84b52b0d376e2259455089936762928f5a95c710ac5714d8f9dbe363c736817f1b3936de7a58e5c99c701749744cbf99c636dc65a821b197d36de11382211b6d338e6718ddb043a37fa6c7cedf031a060c6c74f498a7214442b892e126dd3d1e81291e89e0b503c21b95f49dbf37746b981991ba13a1e384926127891b7633686dc9abb03046654be3847a269a594c77f178a1d623e6c6910de1138e3e684e293a708e44b349698472281a416c54b0c411f3606580c518f91d9e2a185250b35009e0138c1b01862f8a01fc03f008e0f7a2ccc12d13a5143e8ef83792081138e5e980c918450ce61ad844682930d74b1940eb8a2e4dcc9a740d786b60ce2013c0cb017e3392011c0d7004607ac07580d7175e368c01180eb01ae009c1d284e3183e143c70181f1190600ac2cc87670f263b7c0a485111d2e3a940dd837d1edd138e2718de10a1e380c2e3c21d0f9a33a2287c02303b2035a271cda300ca03ac01180d7004e153c32383970a1e4ddc0ba81b11d4a07642718e028a1f008c0758027079e404c641896919d1008e07580d70a1e3a9441680230b8d29d62e48f491ee9272e70182211d2520b64e5802701ae03ac754850f1d4a142c1d28023183e4e540da80391bc214e453a8e9f0c62074c70185a9043a1724674883700ae20b403d835b0ae529d69ca8de1036a2ca432683f72cee092417c8d5c8047009c06b80eb1d52143c75280011906544c53a8de101ae272c0118b2999d20874aa7402381ae03ac32680271d52143c75280011906008c4e583a5175659dc0e98e031eea1d9c7a295a904363a5c74983bd078a04843a084ba94eb009c06b80eb1d52143c75280011906272c0d4937d2c45272e2878ea501d6035c6d189cb2516060c78249cb804e035c0758ea90a1e3a940008c8300560e94b2387970ed216640508e03138301f430f45c7983e4e542e34001800207a46d1400183ae380c2d483a5137a307c9ca8de103064e546f0853903ae380c2d4850b043a33a402b92e907ee3a7c31885c9106620dc3cd8793105a370c0a38571000229d48ad49bd8a160e946b287970f321f443ae95a90b923a5c31883c91d3d143e07580d7004e192c2a1850f1bc226bc4de89c1178256444e549c1937a035c5d780ea937b009c06b80eb0a1e37844d78c830a86192c75489bd1b462f040e98e031382272e60f892f06fa0f6a4e0c027074a008c4e087671ee927061ad8f451ca2031c74b83791d3d26f601380d701d6143c6f089af1906150c3258ea9074a00acb2387970ed216640508e0300fe3c9c67483f7178a3a7c1ed80c726be307a4d7c1d71c0650040eb8e030f9b357c08f853784363a4a287c0eb0a86035c3258bab03624eb40ba80611d42415436c905a826714dc60f83a5079e0f5474f8e972bd218ac28787cd2b5103ae06b80eb03d604ca4b4c0b9183d1f2e2cc92ad26dd138e01383a51aca1e5c3b487d10b3256a474b83d5190504ce6d180eb1d56035c01383a503e207646418e030b321d9c3c982252cda33a47c489ae81d73aac75480d701d63a9409984e3183e1cfc0da8bab03a6380c1128b2919d1138e0998eab004e0e9472e88390ed2138a39fc1d32cd9138e06b8027074a074c70181e91906020401180a082673aac01383a51cba20e43b488370f26035c6d18d65183e04cc701822519d2166464184e32cd516660158f7489c706bc02b92e92a96503a099c6250b4604ca1e5c1d7190504ce6d180d7004e0e940eb8c832c764dd2075ceab01ae04cc01380d71d5603ac60f96631bc2138c0dd80571bae552c9d3807b235619547df824881d73aac0758c830b320f2c6f04599845608a41ffcce907cb467474943cbab8e035a075ceab01ae03ac099ce032cda3e247cf40eb83ae035e71883cb01d6035c09981df2c5e380a1e5cda31c620ffc752819507963a7c06b8027074a0f92075ce311d563f4c3e583cb1d3e035c7188027074a368c0758ea5032a0f960648c8307aa579474b40eb9c620f9467480eb0e7d0f967188eab22ee0f9409944e3845633a21e5c0d70b3204cc01383cf19060f1c74b83cb1c620e942718eab0c8a24bc752850f12d2380c0408f4706b644ac6f0821119d20fdc85f844a92d316643e5c1df01ad166606b8027078e3a5c718896909c63aac06b8027079e320c1e38e97005a04cc71883a50176028467480811fda380a271c0d7004e0f3c64187cb1c610f960d9960e81af38c44de8e9f09c638c406b81331d0e3aa475589bd0b3219847188ea50c6604cc06b802707ca45dc02b8eab00720e944e049bd9c62035c09989cb1d5644ac4de8de093973aa4013813301ae16644e58c831ec638c48bb803900b206ac03d4f63826638c4af8943093970e944e58e311d0f44ac6f08bbd840e077470149cb9d4a38c4755917700723aa47188059138306ac03d835b1b9a067c739459981ae04ec09980270a4a06e44e082010b32150c49785b507b60c549af8d470a0e1a44b7f45999382035c09981b90a4a009c5d589cb0cba0f6c1be929d0b31272e718813301ae06e401c837f1396)))) (q (q (ReplayFast.packedGroup 6 0x4dd49b883a506b65472012c04f00022dcc0008da31d52008c75585a3029204d47528625004904d602780011f12598c6748c1f009b075c2d2402583ae320c04f937480033aa45d5804f009a188c00080251c6218cc75281ad07e10096000804d0c46380c754804f046e06a40128eab26fa33a403593490442156a035c1a9049100960d48623175618941f88ea4800307f46d1804f000206bc60f8e031d5206c47528d650f2e1d9402686251d56153c3188e9f004a05ec3118bab0406527c67480ad04423a4c0358d5e800308dc754804f06c24d24101855b29123aac2a7813502ea3a940008a8c8293368c0a4804e86c301343118248809b380c0268361048238c41868307023e28921b0c3611c06013cb258e3086c30f940278361272a4df460f8ce903d2169605c8c8286c3380c02683611d550fc6292816982d24ee21f2c1fd1c0601341b08eab175e01347018ea91b460d84755804f272a091460f85a9142603ac1f8820286c308dc0c9d3490446156a0a4ce73032e06641b0404d9c06013c0a4804d035206ac7188c1f032608046748ba5293e0d7a026c1491d52380c2d4804f1b46080c0fe81b1035e090c7528c1f159626f402641499c06013c0a48e3107ca4df451243e58292538c71843619d4a4e7c60f414986c2013c1f2854f272a4df40ba817319d201847398c1f1756171c50381490b49171e60f864d01823a7a1f2c3e51c0516960d18ea487cb3aac6af8223044a3f1474943619d52380c2d4804f1b46080c0fe83610a9e4e540ba8c1f175e16921b0ce031d52368c0fe82030a2e16a402783e50b920e9473983610491169607583a515190fc61d2804c86c33aa40278a8d273a3a9432b819906c2013450243e59d5620dc3c9822519d23e241248ea50cae3c146b28c1e8763199ca1b4027804e0fc4605422985e22b420c0d701241105a62a4939d00c23a820a4c5251d4104d60d88f890c964eb49ce8061151a594482a861d1dfe3d6a027cde1009e38c40c0804f076238c2028cde1046e086c54a404f80a2090402740519bc2014471881350302080209ac0511bc21cfc0a48051037e013a028cea902923a942858de10a7204d4011804f02f608a464183e5036a368c73996470f1e1e543cc824304061e6c42885a50c4a18c47558e9f1fda33a40288169053a0a7c72f861f002e096c13182650cc619ac75686f71ce2246cb8b868a8b4b591c3cc875d0a163d2456586e1013e4dd42e785a51f750f966f08c1f07ca171caa743e58452320c0a48ea500463aa4027817b1b46591c3cc82030eba02e467492db1d56027c72e422982923a94754804f0452075ca0280012cd908a60f481c283274ebc7184149809e05247188193190608140dc80c5183d064e0a48de10e7e064c6f041499bc2013c0db81bb183e172c6418243040602e467480c71d3e0524755822907c9172e4d78de089cb172c27285ce8b8b0c9479e45718e8a565482743f19aba38a2188c707259d0c0e9a792e12ab905f61ad844c8293150c992406b823a01ac1ad844b089a0fc41f983cd1e31013e0a48ea91bc238c40278ea5031205f40c980390606320c100961f042233a47f68bad1d560d6ca3e8dcc860738c45de81939c6207f40c0c211042617fc674417d9c62062429c817d04263aac5de865082fb307c7548e310c6619241af404f829237840278e311d520c0c0c08c1f02fa064c50395d71771064e31a86291d3e24bc755417d8302307c7548e310606368c10281931d3e0dfcaa18b7f1d2e0e940be41938ece0d6c1be96331d2d06060278e3103262ef40c041939c6207f410980bf1d56032c6748543264a3a7a027ce311d52188c18886df0b8a3a9433086590a72142c0c482110ae233a4414879b009e3fb40c9404f9c62062429c8c1f0c92013c14e8b4b1c061bf60ee81808b8b38c42c685c5183e1bf441586518ca20802415ce310ecf503c5dc43119c620c4433086590ece20aca5c896f040120ae718896f03f91d9e31183111d4a198429c8e310312192460f81810e7f2ef47184649983e3aa42858e311b4635943cc8205017e202467485732cf257a2188ce310622171460f86fd042233a43248e9f0a86351c74b873f0ece22bc01c813b2bae0ddc3248e9f1d52150c6a38e97075e2eac50288ad13fe105c6ff8a4b07b6028c50093c12bf6123c3088ead20fe199c990473f9d52368c102963306b6503a37ece310cba0dfc1088ce9175a503c01c82048b8b084c755864906bd0c467188303830a39ca167c03928b10a8e376913b2ac5089e0348aa2829317146f08f6b0b8a089c36f83110292320c6f08ea91b46591c3ca87bb06063a4c73982a3059d171631182270dbe0c440a48c831bc23aa437e8da30e7e3a9429c850b0ae220ac405850b0046027c0e985c48dfb188c36f8f491d4a091432a858d140a3a7c21489fc844f378437e824906064d24749822719d2046c99d46fd9d52052464183110dfa368c7b78f750e7e00e46f08e731ce23cdc0e98e5f048a380c14f821d1abe27d4674811f05713dd66418c1f018e3a7c0e9864d2cd93dbe1228a088dfb188c01196470a2e1e64122875d140a282404f89ff26ea173c37e87131f76423c33a93c12d0627b2188cde10622595c7b5c23703a6380c6af82490436156a188d6571bc21cfc1888ea48e7f192c39f4c779ec6) (ReplayFast.packedGroup 6 0x14fc21f83f5025e2cfc5578919123a085404f812d12a259242cc92352742596c1248a671b1229b4504453f8dbe10fc1fa853f276e0c1229fc43f025e2cfc86082152c920f6429f8ad4887f04bc95b843f0df91f8e3428e8c8f8b13ac95243f5825e4adc1fa86fc8ebb03cc03a810487eb10fc09687c5025e4adc5f18fe107ea2cfc6a8875d22fa07bc6b183b51ad11f1609792b717c608546a88079049110fe096843e8ecb35342eacd49040e354221fc12f12a244d409794c102ee2cfcb248599217e085400c8057095636246eb80b71b0e053c1218d950baa07fa21cd2b7025d0fd659f812f256e267a097c43f025d04c637f8a78825f04c41fa8765025e2a0c99989eb0872279411e88c9105635d2098c3f50eca04bc26e84ad1fd63f8408b9333167e27145848a77120a3efc17580e30dfe0b840988a452d861a2481d8ae70f8a5a92250c7fb09425b921fac3f5087f133c429805a87eb1d9421f88c9025e2a0c4688d751162214c26e84ad1fd6129c7f08117080a4ccc9f389050b323efc02b82ff07ea0fdc9d3848f0d9e1b2c42689b51fa21bb43f186b691a3214c69087649193214c3b2812f1fc22a0c21a81309163214c3b2812f09ba12b47f58fe1022e4ccc59f89c3131e25f43448fdc90a70b843b24851857a06cc80a478d89263f323b2d0c10ec910e6b24840508721e344e7482b93d627942e18b3f2c9242fc21a84bd137627648be831d1d7607bc71c47658eca10fcb2489050b3242fc1fa84a7091e20a636882fc8ecb10fc4148b3f2c92111c1749649042a1d9488c478d871a10fc59f96490b3242fc22080a9097a26ec3c6917f13b226243f68f6509261a248c84829887e5924220878d05d11f465f58bda8f37195437b478d8b32446410a8057051a47149d34765851a0dfc37b46fda1820ba221fc6fd27e210fa098c1312376166221fc6fd0f1a1d94389843f0dfa04c408b82e1130a1acca764765887e1bf459f8765022e4ccc592895f160e258404f82e114aa03a4b658a91021657dc8754765a666279a21fc6fd26661e6c3598117087e1d923cdc2e10df91d9637e87650f1b133c170805a8ecb1bf4098811726660b8435992d88dfb2cfc37e90c1132a2abc5628ad9135259242cc80a90eca2ed45694765888210e45508abb063a4fbc4298a7c8dfb1bf48608765132a2b223b3c23914191d9656e867f135a2cfc559809f15c226b239fc0fd10b51bf68608995167e1bf439f809f0ebb2cfc2cc812d042a3624623473f8e7e2ac237ec9ab0dfa268a39fc9350dfb441c81546c38da20af205dccfd0176393a345c6bd1161198ea368cbb26123272328caaf1542349c5624649a2e2479453346479566462c5574645956643bc52e45ff8e020b6a070c0ef01c1173e2aa88648b9716f47a7455ba7da123a29fc12d1242249436f8623246a523c5058569047e430c53482492742305a1ecd107225907e61eb81f907b10b6637f8d04812f530c04b42af945e0b1452e40538d8219d43418679052e092c15782d900a614fcabf45278dbe4a82203c98713ce0b144cc43d59d2252ea15dc8d12dd109fe13f82ba87135054470812286c7170caa3435f88325762183c8450c810bde19588c8842b04b408341a1818603245e54193818e30d2099c22504562fe2028c051187a031c6764051818202e464540238046317c0608c32804702e40638cc0800304cc0288c1f0002064c67481a100463a7cad280c70712320c1ea93128047068475281330002307c0c98ce903b2380c01181f11906027c6af81eb023e368c7498d650f2e1f44ad48e97078e4b241118eaa8343307c099800103423a7c06382f68343307c0c98ce91f12378400081d91c06087c75583f70b95064e1838000826738c460f8001034203140658c831d3e357c9c8811f29363aaa028c133048a04cc11b8051000208540ec8e0306be4df40c98eaa86bf000409981d91c0633a4a79821500a200042d58b73080e272a183c0b905ef07c46414215848204ca106c35b0b3504ce0998eab0bfe0682099c1331c62307c000864506bd068660f813599d202fc71841339c62307c09a8ea503420144000821505ee3aac31681331d3e0d8c1068e0303be07946d19371190504ce0008051042a0bdc7558e31183e04d475281a1018a320c099967923a2149a17bc55b060d08567188ce92a2238c46748051000216ac2a78215041618642e78e92826b014417b8eab026a17fe71880011e623f4a09aceab026a33a217bce3100020c1c7c382f7168e2d2c70145cf9c060bdc5a345cb8a86191a028c5cb000207640288e028b97172c6f08e310002081c7988e028b9737843c68ce90002076495445a59d1e3a741118e008ab716ac2a7861905ee47e2293c3cf0899138e6cf8cad044a35e2203c54f1ed24eb21ffc40d08462ada1f8cd1915e22c142038b0a87cb2b7c5744361862e0c6494b41ad8012096a0c2c185031239b20a4c4e31816319c0638e28809f149cb0a40258bd62e4a000c04f000200940e98e31029206ac37e8c1e8293013c0008b73009e00940008eab029233a47ac84f52b9505260e98135843238c2012c001004a1b0c0128e311d56085c10c83fe804b368c0128001026a075c641804f035e307c96d9622826b090402781b11d4a3aa475586250b4606bc60f817b0002090c56581d71906)) (q (ReplayFast.packedGroup 6 0x47cab1807b028a376c5c241678006059c5058a6915aa0584176823b04922e0c7d1416780060d2c3668f9d07e6124424393b90492059c4c5896713a64384853416791721b340b38491090e04141bb964e88ff042c24884870992113c7ce938327a2203c408809902623eb4800895901c616f41d6810506fe4d7c1bb83db091e31d45c2416782161b3424884870dfe13242278f9d2ade4e0c9e8880f1022204c04c87bd02623eb43eb900112b2038c2de83ad020a4fd4032935f1fea038c2aa867508ba0a5c1b58d9d152e3d8c3a6400386961b347ce83f30992113c024826502f6053c9ab8ddf08fe0bac2748923123e29a44d58ad5021610b411e8dc727064f44558880f1022206c04d809d0f7a3eb43bb81cd0226038c0728105020647749048065023e2a8c19d80d3015a02c43a78003157a1e3c3db8761072e52ac9bd82d10f8e35c46c9870302ce2c02274c2eb029e05ec24886cd0092099424385550b2655bc4ac84e90376041414686f089d316f49c18815108e1bfc24884e9111222344d38be31fea18fc2e085bf0cf617dc402878f0f6e54941688d7c89d34e0c40787bd02161ec49e8447f9bbe4fac3668f9d07e611fc49089ab15aa042c216823d2706204440d8fad0eee044c071810524120194ae6447f8d9a4d5c9f58f9d07e6124424385550afa164cab79383102220547d6884709d229ec23f44e99116269c5f191ce890f1bcc33a8ff488ff042c37f8ddf029e1244b6f956f27064f44407881101321ef47d6900101c648244ac85bd03fe4fd49698451827e499479143f3825e0fa65608365a65a268a1a5c049025e2b3456c8ad313520b54562834b14ce28240b08ad3047609245c3959e8697299c176814f01b10b560978acd01ee2ed49428aaf102221a480642a1aa0a08d2128c2ed02161bfc40788110f7a3f5cb1581cd1fe21c641288f54844f050409d829684471a9443240d99dce225c408404ba0b63272024c12f05c2012c0248ace80a71e7c4304049825e269408586ff121a242402982fb193a41fc36c8fa504fe092c140827d02ca04e454e85ad158219fca5d8b792bfa219c438886d0132027c3de87eb0fb61ff43f38aab05ba117c0e4822104460c6c8d08ab71e2601245029035080a3d0cad24049a13a0084039804880a704bc4d28a630d820bb4029936b140a08e416388df1582069454e94e701b22aac5da8aca834b0b1c8fb856d00d221743ce81a481b3042c37f812f29ce2aac86e809f0f062de43d78675055a425423f84a92162208455b4053825e298c17686c1134a042c37f89071216053c44b885700a62b0433f8495225a52ec5bc95fd0dc6038c07380e510ce21c404d825123ba1ef454e81cd0aca15743ad915c80a704bc4d28a6305da053c44b87d510ae03dc8ee8a9d00a62b2cad28bb50ace4844555405381ee04bc37f89a500a6130c2f3900d0e2e19d455b951916f1014e55580d9013e1fe4b62404b80960b844d5805314d20b8464e86d905f609fc0b28aa30852042c4928fa5050204e45638dc7156209f449084992246203c4088813102a1ef47d687e70fae211c089811501320a842f3824f1416089c91542a195aa46c4a36424f85f61b6484e8fa504ae161412181c703fe4fd403986f91e464b6c8dc41658db24774ab0905b02ea12c42a791b880a7012c17082ed0d8226ac085891f1246126489196c9101e20444098ab10f5e1ef47d687e70fae0734089811501c600a404c809b02ca2b1c072805314160b1c88f90e7284a19e4341855f22b9014e22780e305da1ef40e687d70fce1ebc360891f12461264264814f23ba2a8c214824f05422b547d3856708ba0d94241805285431ef42f3824303fe072416a82a1090e41449ae424f8d82509437486e7000614342ae86791049059624c84c329ce4034551867508523e9c4af8ad5157a179caab413985f659cc36c84532d8a416ca6a80fb82da0bec7d282570db2114c5d993d92b6e377c8dc8f5307e64bc2025c6df05c2012c37f849910323eec40788130cea3b0c3d787eb0fce114c84a96c5095212ac25684c3133e0f844d380fb13160beca6a93d92d4256ba07dc99f053a1b0417680d912ce0b1c0b091f7055a2674241882107d2268206cc0f7029e3c048ee82431b2a4d4c9b6404b821612641708819223a448440788110cea1ef47d68fd70096036417594171f5a042c22996c516924c04094892f27b253547a995ae8097132440c880f062620447d690010216045401487bd223a19f433b86750dfe14fc890849904ca0a74360816505d604e4b1582db049e03b42d480810ef220143a7853502ce0d2c02580fb08a105960859417053a13241898fad2002042c08a80290f7a1bfc5a49301260a0bb40e681392c560b6c12780ed01021df43aa84e902ca03ec1a58b71100111460bc8b7710010c4e189845102611c5e07b812f09863e64806846d153a19d418d849b08260d0438b810510e201943ed836692bf130c7cc846d15460c6c1a09554925f262c530884b01ee403452e48d1a1ba403455548c98852108c54b48b1882e10a455d91c31541214e0549575157510e607b8438909b3f64550482ba9ce2a723fdc4d113191bf688881168a7f3c2440c443989865212097c439025e1bf221fc3ab14b6159c53343f5816228c2097c12f07ea4064146911887eb) (q (ReplayFast.packedGroup 6 0x20e22d829d1206448a033c10b0992505c04b844f1dce44847fa84d5101e2044409891b122e2a8433d868708ba039407381311f5a3f5c3eb884b08520454aa391ef0b92020c8f3883306ce019c3a7422782160b84024800309ce13a42b2941701ee2a3ca8f8f9d2de21a94082822723ba0cb49499561095212ac35d831506f6406c72d91cb0b0a11d408586ff099204bc17e93b51e46114405485bb0be61ccc43c887d10fe3eb47eb87dd0f4e205c08a954709ae0eb49bf8a5d05de59a22c2d141125d15962c684911dce121c40786bb24d513a608584e9151e5bc43bf8b150a7f5b2452e44e982161324a0b8097089e3b9c7fa84d5101e2044409867b0d0e038c22e8fe502623eb47eb87d7020a43bc08a954723de019446a8a5b01060eb421491e706cd139e085935504fa505a20ac9a91de646021f9c417154d0ea673c962d02fe36921b9c1732051093e0bb824e851b1814a66931080930a34097804906d70b84567428d800604bc024828d06970b84568428d809204bc14682e115950b562569084851b0b84024828d025e3f7c17888791fae0d8c16a8acd1556292441542d5825e0a5e56093fd15990a36097800305c209fc0248fdf05e20bf443c89a5112e08f40f38e3484ff3ec487686d1051a0a044288104849f59ccaea404980060b840248add05c201243c08ad482732b4cab78e528093093c024813905c209fc5698819101e3f949258ad285173ec41409640849f04e4127804904ff3ec433a82811f423fd4b20886708f20bac92f424f85c2012488d89a905aa499c5624049800601241708ad6809304e40249355049e4d5408b827da31e3f2a127c1390da2000c8928ac88093000c170804882730b8409c41f98256444445d81168273000c09c816703f20eac877887f2712205c7738ac283f3059c37f81f922ea262c8f286c710f221fc9ac8fd7102e267495a899f29ce268c216938283f31bfc264810b03f2236446a938914c2113c2488bb5250a10b47fa880f12b24f4433a8fe50f8e16fc04d86f10d761ccc2fc85f50fbe200a0fcc26501db43bc43c8fd72a8e0bbc08590570bfe16a443f88171f5a27cc45a86ff099240f4454811502263b9c23a8415010200a407687dd0ef61d8a0b3c9ad02162b5c9c48ac9176a4a14216849115662044409895927a23fd47d687d70b7a026433a81130dee038c22e8555020a01949af836b07b60dfc552413982720b84533814589321bfc57f91210cea24ba09cc2e1000604e4569882315ad04e6001804921de21fc40b842d09a64e0c24c8ac505aa26a2024cadb135a12641f08ab30216126437f8aff2242505c261852680070b84024812f000604e45668909121a449a09cc003028a2c3c02489a90216247436c941504fe32748df828104fa04e40b28ac515425b247738429155e203c9e882970bce1ef404c824f1411051600181450d9a1bc414686cd1fd2568c9f58105224e004c005807a828b01244d4804914ce2b6400182ed04fe05141458a0902c208e40fc816703da07bc1a58aaf013e42dc4258c4318aa2aec24b811f10990d2e48e8919052e2a8421e91c3020a292c1ed8abb28ea14b41b88417209e2dd214bc239103a10a4034881b0eee034c60688528517042c37f824323ba2a8424b881d1096203c4088aaf0f7a3eb42f382db2492045213fc10b01ee2b146e380d911622aba0a2ca6705da042c0a28a0904fe079c14b824b2c561f043e18773102e1e2c40e90dd15422abc8e181051576019420b8c0c84ff282411c8a6702c2059c0fcd3a10209059e53382ed1a8236fc08f8cb301622aec7ec957515422abc24b884a828b053c8ee82971542092c57a881c81b3038c07b9001158a3eb49df40858922113c176810b0dfe13248918ff5101e204440982510d0e1ef40988fad1fae139c36482db010a43ec38c875313f5025e248939a8007000c64e8a47000646fc14082fb0db209fc64e8049025e47744ab8aa1159a2b6448e8ad328da26a424b842702720f8486f8cbb0cc6042ca0b8959155e0fdc9e885bd01323d7a001c34b0d9a04bc0018a6305da025c502824901b21bcc146828b020a4e846b740d984924dac565823d0d9a4ee46df8b6f1a824a7408f8cb301622adc8a28f72812f377c0a7812f15964fac484823d134a042c56786ff0d9a03640a286f30cea0a341408bb51fe22de4081920925a62aac4338099023e047401087bd0736025a0a2c12f15962b3c2c995a5025e242436693570afa40442aa823d112e210c31f85f323d103666ef86cd26ae4fac09780d90de60a3444b810523ba48243b780652b4a573206cc6cd0aaa15f42c990112b4a1d3444b85f3108618fa001c34b0d9a3e741f984910006059c06c8a0b14d226ac56a8161021608ec124842d27062044409881b1f5a1f5c3bb811301c6041403293a1181a2dbc55e848f228a0cfc89f8aa281b33e741f98491090e15549dc824901b2262c4b389a713a60584773842d1b822dbc409848f06e61f5c19f954d1339036612482eb0922113c274847f028a0a2406c4145880a092424393b909923e74082935f06ee123c25384af03f2448c22c845704c6042c407881102623eb408a814507522df452e44e98216124424386ff05d604bcab7938327a2203c40880990f7a3eb416d900112b2072407185bd03fe041408181571b3a) (ReplayFast.packedGroup 6 0xdcb32827d279e1b44acd8865217a240c03681bb1e56089c9748dd703f5240e01b93a72ac6015c4eb44e983f255bc04b84d309a3203c7f290ef09d229a20b3c1f902ce2b72213c4d1084e15aca8b4897927e236a3d5c2fd11651a4e00f831526ca03e214fd661205107e6095829f05f2049c78b8109095a234c99b947303f20a9447581170a76040ca5880e326023eb4408881912062572128c55f04a10b8e9958d54853f04ac14f82e3021604ac3d5869320e62062349c889053e225c483812b0d262c9452b8a9324320bb437f903b29fa2bca3d5c701021604ac17887ab20e1241e09593e70aea50d46a482451aa2084c1038d6b1666353244bc27d0256357a349c10b164a295c5498a210dfe1cf2123c2470b1e5aec233c12b24323efc9ef93dd0b1e47f47fe91c528e21b2c16b852f239607cc28386b70cb216cc233860b24d90a7e09589072d6e1a4c9f3807300da019409588891f7e242c80195cf25ea225c1d58d5b1aaa0a7c6a4490b82564f82483c693025648649f380731f7e038c095933b0212049c96b811312063eb440884d7103a2bac499893111c11f6e22881fc8d2704ac9a488890d2604ac9f393a100ca225c1d590e50fb51a4e095888911a24f9c0328fbf01c61a4c9a48897075643944f89275143d225e0959285085a08f440d890724a91a4e09588d127ce3efc01b80e322221a4c44b811709223b9c7e3881b0cea1ddc3e6890b075653d450e9251143d242e09d93e700ca3efc01b812b085a08f406980a91802048c11384b300de2164367890717821bda483c0a91a82329410e8b331a95240e7d7928491b3189471f48d1a756275ca4348bba9223d5c0218d1491730504279813b0a0a1abc14948b189ee350c3e6469388ae1b2c34995629153520c25d4897a08643c49fc869f0d9607ac3e6488d8d9e4552349c6930d9659d2444c12b052d21ce0798102852f0bd409392d7052e0c2cb55949d04823d62436cbed1aa20314623486988a62f1a430c60f0c1644ba429c24b24f921468448644909b41f49dd87368c8f0bc4323441b95b20ede9258adc87232b547ef8adc868b1dfc91b4343a3f60c7420d893d06860d1407283b70cf21a0c1c8425784ae252a415c27d09da05642f092be904b39c4739415582aa0a6a3e4c42326710d2e37f834b2311135624c827d223a13543e488038cea038c12582948f93042c93d86ff0e321f2416e45ab8a0e4044ad785b50b5607f2400c6750ff3038c14d47db9436208c50f4289847a0a22205c40b2da10aee31182ba8e2f124c86a431986321c5a3e7c12f1d491b263d686c88cff19fc7f147cd84fa4d1a3e1c27d27fd1f0613e90a287e304bc739436186c24bc21f2c3e507e11ede13e805a8a1f143c3bf47b184fa48523d4c27d29191e7e13e8aa88f3b1b2c3e645dd84fa17723c5c12f25751e0613e9046853309f414c429584fa0a5214dc27d05350a4e13e8292852309f414842e984fa0ba2339c7090ce51df613e965e8ef704bc7ff477984fa50ca24ec4cb093902be2068f06805300a4057476184ca28423adc4532d451d561328b548e6709f486c47178666516a364c33329651b1613e90648cff1eb44a2467d88b22c4a33bc7ad16050a061408d248007000c92b46018006476a2fac00327ad16fe3ab8d968b5b0bcc58d434788560d1a2d3c3b50f9d12160978e3088eb4f74913441584fa1354a138ff4875b09f42f794511f910dae11e925886d310bc8a9434b90f23eb482b8fd705b71bec13e810b2c563e84aa382db049619d42de81c910e50b9e84b82e485c317ec8a7429784fa570a145c9e913aa232c4cb4289816253fa13fc58d21d109f6173800280ab08cc3d483ec80930e5cb4a4003825e000c024836a80070154024800305c22b7202ac05500920b848468ad880ab015402482e1135629a404ec10b263e5b242488ab1151e2b1a02ac4c9009222dc9aa828b1246247c4d58ac705d61c04085844f1dce1eac08a8dc7101e204c08990fb01361ef47f287c701c603940e682db0e6e1cd49888763020a089410f848509021d44032805480930274001812f00920d2a04ec12f00920b844d282e1009202740978acd0d7a042c178908b052e416443c80f70cea3eb44684227acca42d204ec2e10092000c097827f05fa298c4d2809d03ce2c5204ec2f1162a04bc144814f020a28149b593a12141020e257936280930b840018083135a042c0248adb0dfe027407b96c91f7649cc559409d95b64484564404981060b8400189ad021601245648a8f2d922aca024c00305c2020c02489ad013a29ac493892b0c4602160858dc7092213547fa80e50cf6021204ec10b124e24ac26486d126aa2b2422784911b8e121c2aa858f0b1a2834552881d085201a4407881110264f440988fad0fae026c04e811312b2443c1b480e50b4e0d148f1408385c2020c001841505c2020c0018227131645d4454903d0852108c248899d133e539c4d14227a6aa09f44d1408382160b840248623044e11d4a0b8083075a126424b8aa12d92539c55743ada2463fd440786751fca43bc4974083821611d4a0b83ad29ce020c24c8585ad922aba23ac10b0dfe132422784911dce44847fa880f1022246c48b867b0d0e3f940988fad1fae212c08a954723de17247aa809b10661b143008394875b019c04184991b41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c1d2809f0772370c22680a718950b2e18786e50dc61b0435f88d514b60b2c18f902e86d71ea4076432d850a452409c428581da018424c81f92ade134c4088fd702720a141968ad51fe20d4e33a87a8865b07e43d486751fe22a8c69e8a68850b1b64a3690df197612c47a9848e81db01840fc827d01d9052e17d86d928da3e9415f937d025212b408785f30e0e09f431f8639046e16f4396828525c504e603086df03f2052c09c8ad6829707e403086df093255bc26988130fce09f4076814b28421ea433a86e31f4e10fc4118aa48297133c0fc8061093209f436f956f09a603b40bd88111e2a3eb44078fe504ca042c14e8779029e1ea433a911d0722510c354830521f6519c18d814b089a0cb4496964311e1052e6d58e830a3a1e440a5432da0fe09f47e485ef259a131c89984b5220a0f5c05180a50db605b45ce844b00420e2408f835300da018a076c6df0b3a3a94a6e9507153d018608581f9099e018448c891d15a64a1421688111f5a3f5c076832d1472094c47590012d922b140718aaf08a640342618f990cea11b47f8833115b252a42f7869521be299c98e824d1cc6399c732844b0c4a48ec734432d83f20184569842d01b20cb407681f900c2247448c91dd06d20dac2458a6715a6282411f8249290e2bb21b5c1f900c2246448e80ed065a0da48ee81f900c2299c5698a09047e4a1440787a1085a092417681611eda0dac2178abb0162599a1b5c4cf2c3a11221b4c2fb0db251b415f95610d450cb60fc806115a610b406c81f900c209f4076810b065a11bc3838ac515a64a144088f151f5a133cb648115155e0264947955e865b07e40308ad3250a20447eb8fad101e1ef40858ad90dfe1c647f8927b0b7a19d404c82950f5209249fa40ed83f201845699285101e3f947ef8ada80c3042c0fc80ed0d9a0da4030832d01c624fc089944f1f5a204426b9285015b105c55c406186d202b403086cd021607e493f92412d3e252c1248a37144627b411e8aec865b0da405680610d9a042c0fc84cf05d25b241b594171f32513c9798a2f1562297455686ff049a4a14216880f102239643de8fad04ba4c7416e811509de51a47c0832d03920264a20436b83f202b4366836905d212444758a37147610b47fa86751f0227b411f82491702389cadf8e2886d302b4366810b03f255bc26b88111f5a0da4837836a86d307e405682530d9a47ac93f85f3012e55bc26b8815108e204478a8fad0216044c1b4941706364894074845f098e28dc33a823d0c750dae0fc956f02165b241b3c1f905d2135c40987d710223f5c082806506d63cb419f847f0cea3fc45518ab1092e0d9c18d8ca088ff40343aa8a2e86d7135c4088fad021607e408988130fae025ca0b80e9147628b47fa848708ba450a056c6cd02163e742cf80ac82e319042d185a6815b02b403093cb0d9a042c7ce94172ac247740fc817106d62b5448783ab122602121b5c1f9049209f4216847f14d2282c11f910a815b1b347ce810b0b3e02b20b3c4c9047a0d1c1b5863f0b4617342fb8833072a201438187dc815b07e4ab786cd1f3a025c26988111fae4f2c030810500ca059c33a8ff114d207e4ab7809709a620447eb8ff115aa2a8c491891f10361ddc78a8fad101e1ef4085893f282e045407280e7089e519c18f961901361324176823d039a034c05880ad0ea220dc3b185cd0fba4fcc381855882cf041414d86f3037224ca030d3eb0d9a0bec7d2959b193a059c12987570e9a4f6403084e9228a1a8c9fb948a8d474774ae8810489d30bec7d281670eae4f6436682530e9a07e4085956f1ea6135c7788811103e3eb4837914682cf3274366810b1f3a059c2cf816482cf07e4085956f09ae204440d8fad1fae1ddc837810500ca0bec12b959b27d623f48a386750d463fc456a823d01a602a40588cdf24762af2076c10b03f2059c076893112b22574854959301c613a4089495d821624fca0b849101d225124acd56f09ae20447d6895720ce42a24abc10b012e25144a5c8eb282d251651e931f144524c6076810b0da224c44a280e3127e114c34e93651e521bca4a2c0ed2152042c0fc893f282e03a47738a3721f228f2498c1f92ade135c4088fad20ce07e436880ed21520414ac68368925f3f7c51e4369aade135c4088fad0216133c49f8115282e026407496c9226628ba076c1f9099e0ba40008bab06d2357c07e8e7326522da451b8a3d147603b451143698da243b489d81f92ade135c40788111fca3f5c497416786d2059a428c10b03f213a4428887f102e3b9c844823490a3042c42844e98f063eb47f2881121ae19121b4c46f126213a408583690b3f038c49f4377828204ec14943698d3e04143bc82952ab622341b4837706fe123c90386cb1f0e5c2c2cf43698d3e0a54aad888d0ef207e417e846f0de61b2c131801f276a042ca0b8ee7101e20447f28fad022a5b2404c86451dda131c1b441679262042c0b39389282e1244773931f101e43dc1d54931926213a2471c8e3040924fe0898fd5282d24c63ae827d099e3ec4876953500022eac15144e983f255bc26b88111f5a24c4274869f2002038c14d814f1267041414d8295007201ec008826308ae1b2c42c44e99262059c9c484e8926307e4ab784d7101e3f944088fd721e624be7d886751fe20e42483c1070206) (ReplayFast.packedGroup 6 0x4941278126871307e41b5ce5315490da62149570861f23c42148ec081b30184187810301b20d0e9f5912681b307e4550842901b10c3e1d2823503f2025c187834311b64c7c496434383f21eaa199caa115b65404533430f80c207e483f830f072e48cc219810301e60c7c196c02111c24bba18fd3cf12390c3e0bb827d0596040c08386d1120e03cc4818f85051e01b415e8227035e0234afa81fa85972a8456d8abb277610a4058910085430ba436f941f16cd05c61508e53159103b67e08aa48157004c27d959d11860d647e08f2d0d9a24a2030c10b03f2018436f8499015603b451b8911122a5b2440c88eb25662ab44088813060a2b5419984c31f5a1f9c229811301c640347cc90cd08da19d454f831b243653ac1d58a0724120414032840f15723c8420440ed80c2126408581f901da05c4165842d09a620444098fad1fae1f9c1879075063e5b248008a5d1562038c867921a863f41bc7cc430f80c212640fc80ed059610b426988130fce20447d681710156042c51186c12a7e27b403c830f145e4754938430f9186042c7cc832520120ccc46e80e301e219d451d81110dc617bc99342cb81da02ac03086df060a07e40b888eb250a204c3f38499144654fc4f6807910223eb453742858f5e12743e3839305da50948ae417181da018424c842d09a620447d6873b00c2126436f8171060a10b426988130fce20447eb8fad02160a14165907520de07e4b6489ff1562433ca6f42cb850a018424c81f90156212c517428580c2126436f80ed02e20c1421684d31022077e7d690671f3105c607680ab00c2042c0fc845b250a10b4475880f102a211c0b885f3226227b42cf91dc82e33f94a36892e827328c413d8a5e81db018424c81f92ade134c4088fad20ce018436f80ed060a04e40ef8567093207e4ab784d310261f5c3f384cf2422113414284c502e10a161748e9e81db018409c81df0ace12640fc956f09a6204c3eb87e710223c543f08fad0156042c85988c51182288c87d86c1207203b4157809f06861c5a076c0610272077c05581f9093255bc26988111e2a42cc51186c11f4e1a0c89088c1118a113c2b38815108e3eb408583a501da04520efc061093207e4ab784d310261f9c4088fd71e2a3eb405586df145a296c83a90b324362a8c182867514e2400209cc061093207e4ab784d310261f5c3f388111fae3c547d680ab0dbe042c09c907521660c140ef856720ce48440b884c5022a027c55841df80c21b7c24c81f92ade134c4088f15015604e485983051fae41d440d87771f5a042c55196c920022a5c071900d219a041434a806511de23c472981df154a2a6491d946c827328b440a8847101e3f947ef823d027228f20b8c103020a484439f414b9022204c78a87e72166542a09cd52328d902ae03084990dbe042c0fc827d015604e440c880f10223f947d68f1502962b542378305050a038c0b883ab10462b5c38382cb23ba281a165cad51032204c3f388110fc2244c487849921ce447c286855f0cea19e422e955f155a027c77283bb071e1cba142d2711f8e04442308aad0cea02648f94171922a24441b4924b15ad052e0fc813900c2126436f91211fea212c293830509862ab209cc10b027211bc2cf814b0156477403086df027211bc18281f9020a019440c881110363c543bb81710aaa15a44fa8823141a0b2c383842d04fa557c33a94670636218c50081df847a02c4069417183f2018405591dd0296206440987e7102a211c40d877710223c5408280650dbe04e423783050e260d6c13e81df0e0e05c433a955f050a0b2e16589fe850b206440d877710261f9c24c953f047e1f2452e4171885a1264a3386e30d8227d4898823f02e203520efc81910261f9c4088fad0dbe0c1413e849928421b8c33a90010e4e11746a78e96829702ac8ee806103f21de4216814b0ad222b41b481679ca628320a5c1f900c21b7c055907f0eba55843bc842d10322054423881b0eee204c3f3810500ca477409c84990296059c142802103be19d437186bd15660b2e11e87c883bf09f414d872703be07dc2de8f13057618e2142c8ad11f208fc3e4416784fa3f242f784b10e161c9ca6c94cf1f1e0c544318176827302ac13e84cf027201e4000413981560d6c03084990dbe042c0fc813901c603dc182912d14164a14216823f0ad220d48b98815108e05c489841398156018424c86df021607e409c8167060a3e6421684d310261f9c142953f0a7d0a1650583e113fd059e0fc9121141639545344139815601840fc8819101e20443de8fe51f5a3f5c09c824909a904e63bc892506d20e42055c0ab01c6018424c81f92ade29ca076c09b02cd02ae03084990dbe042c0fc84cf099204e4ab784d3101e20444098fad1e2a1f9c0768779050a11bc3838305089e0b2c4878913153e245487d814f0f520a4433a959928ce039418d8a51063e131c89980990146029418783ab0f86556c360810d0dc6491484384bb0aba329c55c838b01561f74381849c861f0bec36c907f28b90b2e03086df050a11bc182844f02721c1c076817b093207e4ab784d310261f9c4088f150fc2203c13e82650216133c264832d06d619d4acc946701ce053c14887c32ab6005c004810d05961f1c1c584bb098e5682165c30f0e061c1416585570ace158447688052486)) (q (ReplayFast.packedGroup 6 0x3ea1b0c6df0d6a14840a99470859b409c7db813907ea17cc35c40ed80ce3fdc0fc8097103220447d6880f059a01840858361085203b49599001022a038c04c836b098a1794236831b071e555c42d8104871f038c729830f157d0dae7f283b681db0d8421481f9012e019c0764367821628ecb64911d24e628ba1b0c1f9012e20644078fe524962a92166c09700ce07e41998a33059a44848a48a3a866720644088f15021642cca0b42cd83f2025c03380d9085203b67298a3c81b32a6c4758a2c812f019c030810b03f2025c06c80ed123a2a8451c8a67066620741268253101e2044b6487bd1f5a2abc80085e701c60b3480690cd2a66452c17594490ae103b60fc806100ce025c06c80ed22ae1b349f585810c1a1844a9b8fef0cfa403a076c0ed092e207440788111fca3eb480080e32152251408596c90c8a403433a8ff514d23f0456e40ed94b603b451640d9812e018408581f9063e0364550881d10225b247d68aaf0bce045480084c30132038caab846d15760c6c187d1f1081d036603086d1243a0c3c7dc80d8861f042c03396c908522074b1f836681b30a7422d81f9154a213c551409780ce018408581f9012e03644ab9123101e1e844a581459472288cad1915713da17cc30882ed07ea59a206cc10b282e07e4033810b11d628e406c80fbad9228ba06cc1f900ce23ac51684290da2025c89188130fae01841d280d923fa1bd47d889ed0aaa19d4034910f1f9e5ac451840d980ce042c2cf836680cf07e40338141027623bc24b881d10223c543bc86c501ee2402033c10b03f2019c237830f01b25b2455840d983f2019c23780f702ce0b3440c88130fce0c3c06c80fb0932212c88e8145152e19d48fb87a913fd0c3e03380d901f607e423780f702ce0b3424c827d00c210e4261900d08da19d434c9537103244744098aa314d21f9c36086e323ee155450585e7029e090c4df865a81f7114c36c93db193a03ec82d40d981ee0c3c33a96c5201a0362187c1f908de03dc0b382cd1032203c7f2911d08350b365508ad9092e1bfc4258aff24e62aba0b3c0f70d4a5bc454780d98efe0a6a033c1f9012e019c06c8167059a212c0fc8061012e448c40987e7152e29740b891f70e0e395c4ff42cd82ce036403381f9012e45244258171846a4484558416783f203640b880d903f2025c89188130fae042c166927101c6108c1b5893d106219d43d48166859b07e403380d9152e23fc55940d980ce07e4030810b01b20d0c5628dc7155d036603381f9012e042c06c9123101e3f94127d6c90c890366085941703f2025c891881110361ddc78a806701b22a84557865123f619d407187a9141208e48c640d983f2025c42590f303f2139c558406783f2025c13e806102160e9411a912310261f9c033953901b2093c36f9121154629a421491f71416179c0a782431162081404c928301c61ccca38424f81b2018413e95390c4607e42f382cd0c2210cc6fb824e859b07e4030862302ee449c127ca67122e246c0428ad881b3018413e95392246204c3eb83a503f203648908925154610a4ab282fb04ae09f40a78243173a20ac2d540d9a37e092c17d8257193a0184587912310223f5c40787bd089e188c08581f90992245c48d8aa115b210a437f95e315fe19ec09891ef082a0b742de8f550716053c0ac81c90a6a56e49cc406783f2025c89188111e2a0e9411a827d00c2019c2f3824f066644841c484290596131c06c927924ba555c21987590e16026402082fd257e0d8411b96c681b307e4891880f00c2204440987d71e2a1fac3de80d8859729a44118adc81b30e24214810b01b1093e0fc8067074a08d403086230cee093c53589271256021456e424f83f2025c268912280cf07e404b912310223c544078fe5074a08d403080670dbe448412783970866106c2f1927919b60c6c3ac92010ff21182127c1f906d2018489086df2246204c3eb88111e2a203c7f287eb0f7a042c20d85e301b3394c13e8aa5157e0d0485780b123ea28348d0849f029e090c36281fd040a092c0e4809905be085c45e406783f2025c06c9123101e3f943f583a5046a018418f824f072e10cc03382eb023e496c1fe85f30c1612349c3914f15b5019e03081f9012e448c2f38433072e0c7c14e880f0f7a0e941328623059610a41878adb05e2019c73a8eb10e260b34272880b0f71019e56d80972246203c7f2806708350c3e9b1907f04fa1b4415f937702ea377c0a782430fb50b2e0858aa1154a59043808852849f01840fc82cb1092139c56e8aa30eea2af206cc3a5046a07e404b827d00c20364127830f2a724484551842903f2018413e9539074a08d48908a690dbe134c40888131e2a1f9c2f391f71416053c1218d950d8a4afc2fa84fd26890cb67cd922d024d0c3e12780d903f20c3c19682fd024e4b5c43988e087132a944118a5a865b07e412780d9074a08d404b827d06d2134c4078fe503f2448436f82fd08363e6c0928127203a02dc33a80572a1a3f1a127c061065a0beca1f8611049d0cb683f80d9074a08d40fc809700c20c3c08180e301e644b41c48397246610cc196438983f20184187907f06d2093c1c7838905d601a483e8a0d1a0e2b721c7c1f9061e0da4269880f10363f943bb907f0dbe01840fc91210836093c1758d0720fa28346068abe849f) (q (ReplayFast.packedGroup 6 0x3f7a06cc2f1262103360798154815721a41aa8f2081370b9c43b4097a4822d648e240678b1a4a1c03a806f004202cc1cf918480c301a4606404b81624122014c10b03f2019c014809b00962064b64881103be23d2025c04b013600a424c806700c2042c0fc809d1032203c4098fe50fce025c2f280ab019a56d433a96c92cba28ba066c10b049d02ae04d806703f200a40258061013a025c40c88130fce20447d6849902164524b648a2f1566400407191dd204602ac4ff409782165b24b058096815719d4a25409d86323232025c09b00ce03dc7cc91dd08de00a4030810b03f2012cb64881910261f9c24c8623156223cc47b8a5d13fe0944873404b80ce026c07b91dd08a6027436c804a813b00a440c880f1fca026c03380f71f32126436f81f91096036204dc029093207e404d81410276240440c83331022230c78a86c4813700a408581f90136027419980fa813b027404d802900ce0d6c030810b03f20e9421e82a1046a1c4c2f18819066625744078811144642b48e187bd1f5a3c5433a8139022a0bb40e69467082e169c765409d813600a40fc82a122922064199880f112628f204dc0290932019c1ad806103f2099404d809d1032204c40d87e70eee179406680ab0e0e56b49e985dd1cae12a433a8697104254dc0bb8fb70d76413c37386e32b72155432c823703ae074c072809f0f9222fc62681a321a1039652e911f13fd02ae0148819101e3f94033806103f2214432280e323ba027ca10881910361ddc40987e7101e3f9424c80e51046283411c80ab21ce1f2455f8555230d03360fc8029103220447d68f15013a026c13e849900ce018408583a5046a033404c811101c64774a9c94211032204c3f3880f1fca03944118a0d2a721eb421e8499223e19d405591c92abe2afc193970281cb422c53540cd887a179485c8f5f06364704aaf409d813600a424c86df00ce018408581f920fe1d748a48819101e204440d8fe51f5a3c543bb809d01b2027c211908901c64774082956100ca4ce406680a91d823c8c175907d0ecd03663238ab2813b0e9421e87ad046a027400795612a7a57ea04ec7ad0bca4ecc21e87ad10d6336a04dc09d013502ae20b823901625a2204dc029103220447d688130fce203c24c806700c2042c0fc84c92d9224fca0b811502e2038c07280e7089e448404d91dd059629a448f89231416470c36082c7223e439c55e86790d06157c142409d805220644078fe50dbe019c08581f9127e505c0719121083602160b28c9c8053019c08581f90052021448c959d013a230c7e096c9125223d493f88dd1241027607b8778810b00a40338061021607e4042809d098a1b24a78858508d61314229858d21521a744468693205a440a04ec09d010a00a40338061021607e4b6480970156114c44680d927d641ea06cc89701b229747e08ab281b310f4261832520120c643489586813b00a40338061021607e404e86c924ee161204ec02900ce042c0fc96c9013a02ae56c88dd155d027608581f92d92019c014845329b20c7c03086d1289e454433a8691013a2ac42e98a4a813b042cb6488dd1fe22a9c8c18870812f28ec46e8a2e810b00a40338061021607e423780f71f3202142c682230d4a0d0c14a824b2d922acc55888b514b9021608585848053019c03081f900522464480858d2b3a124498f91ed125100a60fc8029010a2574030810b127e505c0748ee72a620512042c02900ce01840fc827d010a09fc48e8ac514ce124498f8adb2a721c1c55795ad1cae4f4c2548a09246208e485b8aba810b00a4030862303f2025c1a1891712362b1456c808514cd025e0fc8097158a2b6c4658a66812f07e404b8a69013a2b7204bc06100ce1634311810b03f2132437f96c9127e505c07180e501ce113c2488ee71fea121c4078811102619d4343867b0d761ef41898fad1fae0a5493d871923de092c04d85c905ba159441b81370ea629aa014c06700c207e40149277147223ac562402983f20c7c03380610c4641fc3ae8029012e0d0c8a48ad8812f019c0fc831f00c2188c83f875d0052042c26480970f822b1456d844f1dce1c044078fe50f8e0e2c56d870105e2453cb4b884c812f07e40338061021613245638add089e3b9c380880f05e23f943e3873726220e2c2f99695157900a608584c90dfe5b2449f941701c60394073844f09223b9cab08ff5101e204401086750d0e19ec3de87eb02620c4c7d68fd700fa0a5408a871923de092c2e482dd106620e409b874f100a0e5401483490c06105c1f6406780c2042c0fc8067012e04ec09f88c311de23ac40e96c91202204440988f51f5a1f5c26185e7022a0264aab81ff015623ec1218919215e22aa04bc06700c2042c0fc8097093203b440c881110263eb43f380d90296094c16684c50bca3ceca5b87250cea1a54b6481132a6e038c7db846d0d761b5c18a86e70dc642041578555073216ec0ea8658859b206440987e710223eb424c810b2d92044c0718367256629a455892732435052e06c81f9012e20644088fad10261f9c4078fe501da1264033806102160e244a292b320025b2408a82cb01c6191404c84c50bca408c23695570cea0c6c90d830f14bd03660fc80971032203c3f580ed00ce0184085895701b20ccc2148a332242052c51d8243059a1b5c3698361215a) (ReplayFast.packedGroup 6 0x114ca4b830f08de13142f285ef012a0ad40b694d9253a5484ab98447176102562f7830f098a114c04a81e502aa4014a6c94b482ab02542f7830f098a114c38d8ee329b23b74a9040958bde07ec04a85ef098a114c811900529b2055204ac30f098a1c6c2299497012a1b6c27d84f929b2123c25d952106ae024c841430f898a0c3a18cc2751ad90c5637d83e6862718742dd430f81ea535a186c2071bb108ee11d89548617037415e430988b2095487a42ff8e1a53ea17cc6cf0ffd0bd6262942885cf498481b42e189624a7488242dd88563902073c12b01cd0b362fd82f11c650b2e88292fe856b3d5c985945920090a566c494a6851f10bc44a40e7a58e039a123d28903a1065e572819684830ad482d419795c62bc420f8b0482cb253c7ef413985e61a32092cd27100247ea08bd4d10fa202fc0628c3e8213376460281971aed039e084812501cd04260b2810901ce090417a92d4821304240738295022e0a3c0148a4f150e256c59187bf048e04e2147c1170212039c12088a51332261c1268fbf048e038c14789e2822f0a5408480e703f2279c4c384070596045c35987e28597228c452899913d643bc095810710fa077c90c810300e61fbc4dc80f10eea008491989cc855f313c0e8410982ca0422155c6311c550a9694d900305510a5e4a486f484b701c4a3041df80da041a0b2c12f2c6e039a09bc98313122614524897a8213039c0928109005204dc0738165052e016a0b2c02905f2016a09bc109026e039c0a7934105d6077c071816483bf2d7c681824b0cea0a4a0b2c291053619d412595fc826f04240fc8f95021207e4a3982f9021200a40738241267604ac256810d2432049c12d94a10a76045c35982a501d21a2409b912d150904de13d8d8505da3982084c0e702120496120890a8213042445b80e702ca0424120858f2d76049444d8466824b039c0b28109052a090409582472ca647f418588a711221aec1758497055d042614a8109113622644f08981024a5b2c4c9412593ba0b140ef41098256042417a829501ce3fac09390612ce6486429d8117024a1bec08180e32b124ac44c2412593122cbc4dd4109852a039c0958137021248641759181132e54044db4109826e4864165812502120aaa165c98512ee220c4bd849905de0abe21492de85570aaca06899685571a0488a8fa1058a21c4889898c85430a6c06e829282cb2224073829502ca264c4ed89e110ee21f43f786fb1132226c0958fbf27ce594c071807300da26cc3ba89c92466008407780f1130259f408b4165852a039c0b2899b07563f7c43f9653102e1fea0b2c2ed02ca27948f2887f102e594c40e89b482cb10b411e82ed048204ac7df93e72ca6038c01b806d054209f40a791112cca045c2489383101e20447f28f151fbe118407688a71eca059411342a19f7e400c15586fb0d8e4d64150897a85572624150c24d1c310a7e14f83551e450a7e20184b702510a5e9a094e0852b0be4073824125a90a3e11e89c681cf04ac073428b82fe2fda142cdad1d0a065c61341718bf6408485d91ae82630b1c0b0887705e62154835887a81370bcc2fd809a81cf04c49a48295116e039c9a48131055609f47df88d301c605c401489f7143249d44f7417184fa3efc80180e311a625cc4b2897512c61b1c176916f049a234443c89c71b9e415c50740e78262039c358813101ce1374253948709c23f8488c82150b3200dc5d696c306fe4bac37b828f1a6d039e09888b702e2357c01487b71abe09f409890191a7247b407382ff033905c614289df133208e40b8827d130e0b0c176962882e32664a3d89e3085a0c340b889eb10ee21fc40b9383022e44444689351130d0a16098828504fa3efc9f388d105160bfc14f428b806e09f499d92d7024e3e6c19684ad016a1bac45d82ed07510a1611c817111a20c2417582852252264a142c13127ce3efc01b947b29ea266c1d582e1085a17ec43e887f084e211c40b898d22da18fc9c19617131e155408b83250dee03c43ad86ea82e3234c098c297026204bc155413182e24d24098828b0052285c9a4830b05d60be41428a18851725b44b989652126258c888830b022e0bac17c8975048b418ca814171851600a40b88a87150a091417582f91512016c9fe86fc848b239447388b282e30a2c0148171163e042c37f82ed02c21cf4526827d29a60be459090ef10f23eb482b8fd705b6091400093a11bc105c6163828b02e20bac11c96291ce505c616386c100525a6499d92d7024e0abc08b88df02e2058415042af895a444429d825b1b962332145c28b132626644cb8499110a221c459810305d60be407192b9133651147299503131e10b42148117075602744c6428b855e2774176816105960be44f490ef10f61ecc14591111b16261416182a68597227c45088b2855f0b1c0b088d11bb10a86b4c8dd2852b04bc18642858696016a13fc6c11101097e6708cbd02fe32c2128c4b1220a153424741a584720692127c7b307d506b60d692e483f300a402d41df85de1ed423d929082e30bb45434165ac264aaa0aac0450689052e2fd89da828b0f1c4df41398bf62c7209bc99b1312424c4f44131942a00a44b8411584be4a6a089d20d06c504467c2881f020a03fe0088b9681f75bac3a640ed828204ec36240e7a9220b3c07f40e58fee)))) (q (q (ReplayFast.packedGroup 6 0x26820f7c1ef0bca0f9a1d4c0c3017a2f420c9c0c10c05032e61b80cb03250db613e931c83df07bc1f3426f8eae09ba0fac66f291507be0fa81ef0a7209f409780e70e421c7c2f782791b1a1d5ca4590030daa123c1d496e7247245141b683950c8d0ea629c872104f209f46c6948b09ee400c36a86f10eae03741d480f9006e48fc207914513223edc0fc8be2881f52f40e38a07081e282211ac02d01ce146422e87d30ed6028411a8ac08cef35ec6d88651843e35da323c3b71d05191621184250b0102b6056863b885a106455b463981e2008229cc27d025e14e4316c0e714690d26296958d2b660d2229cc0e70a7115ce01489788a7300a413e89788a17142c29c818f0ae5180e6ac8c37017231aa196c5151ef50c7e1ab85f682ab0cb40aa8633063d11ee27a839908f517de2818f2c8beb00a456745f188b25194aef45e38d961b3c22f841f0e591776379886523a5175e07385d3934e00a42c08b3f0b02039c4d3805b134e2ab404f8911025a446427085992d5213944b4824918e516aeb4384d88b3f04bc5fd86a727c51616014858181ce2b2a2b8c40d0d1a12047e14565a27a0082170c5030de5003600682e085eb003417a42cb801a0b2a2b0c00d1e150a7e006829e84a3003412840ab801a02aa2afc00d2c251576006931480cf00340334559801a2182228c00d08a1089e00682268aaf003445942f7801a0bda2a2c00d1d0d14fe00685708a77003498d4535801a484a293c00d2a3514760068f768a1b00347f74025801a0092283c00d225d141600695828a07003480d4501801a401a27fc00d0ebd13e60068f7889e30034a2344e9801a43fa273c00d21c51396006923489ab00347bf44d1801a4532264c00d299d127e0069654893b0034abd4487801a508a23fc00d23c111ee00691b2811f00340474473801a4bea233c00d248d1186006923a88bf00348824455801a3fe2223c00d1f6510fe006904e887300347914427801a175a20fc00d1dd9106e00685068043003401044158332060c6284285850a10540cc819b183110568658d9a88233b8413c440f93fa280caa289fe88130b0c1648a66854b0994152440784ca016a1fac0e716b90fb6a978a9d156e104456543eb832e34b21f3c0e705d10eee7708d8c8773360c71282671c3109be1dc8b63173e09bc5c443b987722d845b543b984ce09d45c843b79b5609d476743ab84ea327c61780c71d9d0ea66c18e2504ea393a18ccd5b063234fa145c7570a01042608493d503160a2a1cfcb6509750e561cf8395081a105c582439f883210942168af6872b2c2c2118af886d71b34414414b81ce052c1b54393ab7a11ca1c7cdef043e3b62160c6d9027a050417d82c086d70e2407388c3025a3f84097813b003a002c0a080f906d6345a1c4c0e712110dae28284f31f561ada1b3c0e7146d04e63638138862f13ac983417789564b72027c00d027e499200dcf85291619c43964015801a1c9c02784c10a890036073831706d6039c006890d0932005447c884b111d00360bb80e7001a006c00a80a709e213fc2f8892511f224548da888e802b005449d836686d7039c1c7436786ce0dac073892486d7039c1b580151b3224720bbd1d702ed0dae1c4812f0a060054278836706d50e26073838887234c5c4a6438f802a24721b5c6af1d5902ee05d8c9e86cf039c18bc36b2182243200ac0e70029007e1299342802b00541c7831702ee13fc278888f124a0e2409794e92d7e23e448a85f1190100561c78fab121a1c4c9e7800d003e006c00a93eb00521bac1b388a6871f04b40958389921a0dae014888e86cf232c49c4317a7d605dc9e7800d09fe0c5c00d84f9014e039c1b3861920ba2434014836a86cf0c5c22a848f0d76039c9e79033121a00a41b3436b801a007c00d8015114e227449b86ea86cf003400f801b002a1eb465188a71122229437582f30852125ca1e43618932342a1a5d0012c56200c7f84155846e055418f434986e2123a198ca3505922812187c4c50d4e20fc1988532861724240a5c029111504de20c8413153d025604a845329b1025618784530db6123c1ab809500f604dc23784f7069504de36d84530615025604a846f09ee2e7436d816d057a0d241a581b504860bac2299497193a522c85481f90c3a112c09b8d2d029636c474582731a65052e7c58aeb02950d2ea45810486931b6c0b682bd09ee11bca459118868b1b6c27b8b9a8603233c7268ed50c6e3b3204ac4530aa2025436d82bf09ee11bc15e948b02060c04262846d08a6525c18794d9253a123ca90854d2b2e3edc08f81f917c65b3c8528dc8812b1b6c27b846f08a60254811948b0617154415e4095812a114c36d929d091e153432c809509ea4afc22994d90db6123c1ab8551253a1a7404a80e7292e13ec27c84f708de131415a8b9d057a07141a281dd061657d41a48be32cb6522c17584530db6123c1ab94d901ce13ec27c830f098a11b4a9083c32c26037c25d8707208200a45658ad114922a72185c4472c260f24185846c8693114c36d848f0a9a4a741968349199e38fc1128df08693039c22994d9292e2bac8d48aca868b114c2a886db057a025427b84f508de0804199d15903a10cb61968e3b1c86189c722432d865a18c43158e48865b236471e431f9a4618bc31a8ed082ab18b431b8ec8812b) (ReplayFast.packedGroup 6 0x148413e86b5264613dc33380db068a06f496280792da619f21a2c7b9048e1df41f381f50e4614e47c2871d04fa09bc0f683b91dc604bc07382b92646036c29086b50cce039c1a243aba646036c76e96d325d50d1676e8be32da61644adb426f84fa052c3dc82470efa14e41f381f51f0a1c8c38e8ee303da04bc07382b904de5c049ce83aa84df03d494e8679151a1ac47c7424784fa1ee40fa85391f0a04bc07382b904de07541dc824706890eae3dc81f51f0a1484073827d0d6a199c15e819d12cd091e137824703aa1ee41f381f50e3a1c8c0f7827d029606f401b95cf0f5a0eac0368020875709f401b95cf0e3a1c8c06d88a8848f14e43dc83e703ea3e140ea83b9025e09f407382b90e3a1c8c0f7814b068a0c8c1d58d1b048d0eae22987ad01e90c8e0bd812f04fa14e407387b903ea3e1415c800f00225c040b58f7108b60b14191434581ce274a137c1f50a421ee40f7827d03fe09bc2a481b11f1e166cb1c93a30caa00441a88f71070509be097827d0a72039c1f387b903ea3e1415c871303de09bc1a287bd05921a8a1a2cd9b1d1237f463d8517010216a43d08e7b1e3a0b5c1be83a502121f2a15cc1f900521a8c8df8a630d264cba137c1ef03fe090c0bd87b907ce07d439180e704de366c7448dfd18f6145c3e583a51e3a5062137c1bb1f0a148413e814b0a720b147178345057a0ae40838eef0cce13e408f811d28261ad478d960d01e907d61f387b903de039c29c827d025e3634137900301ba07d4a4584ef09ee13f433887252156131494f97011a36296407c80370f0e07e40e881ff020e58e4a4e8109023e146c3de8243295216547b3914507561c3c3078da88f7b04bc35c47878f7214e46c6827d291619c486f90028c731ae49b580290f0d146e7468d9b1bfa31eca0c851b0f9503d607a8638864707bc6cd8e7b06460e9476e94188f7314e413c87b7881e36ec290827d1ea219ac12e86b50eae1c8c13e814b012a11b4082837726a51eb677187ac8f6b44ec08247ad812607fa3d5c14b01b604740ef855e84df14e413e826e858b26a4162898a8f4300b428a83b51e991e4609786a28f0f05844c543678e1a0d9a3bcca8115b21e1c8208779158d1e1e5408ad904a626ac09787870ef253042188435158e2b545588aa31e1a12f404f8567145631fa3c3ca8104a628ec55e8995158e1accab68a8115b226ac85987f50fd61014097827b174e29a49ec91b902320cfc2f98f4115611de624a8a3b0d0a1e1c4d54291852257ac1b3476b8122021c0ff476782aa175a049c0931e6902563538695012a106a28cc5191c9639343138e408d4309e429c44a1813e20f494a831d09410b2e96785ef1ec50056260812f27ba005434782ca86af1a940a586910d4217dc1ab841a8ec73be488b8431208248023afc13b027e07f209bc137157210ac54c475babd60a4438644738cd211cc3a9c0950d690ffe1ff8aaa882b325420a8c4c822b1cbc08a870c854b1c34a3b82a48ea30d5c031474f8882561239fc2c70d0d0a4e149870c8813102450482c513e91ae635c8a048e7b23249e1436986d2582239dc18d03462fba39bc8af0de916d609790988b5f16d432c43af888a1972138c5af16722cf41d78b3a80e309c4038873b1ead01c6138845323be122403881b7036a0e1c21e843b03ce0002038c73708a609c48ef813b175607cc0f78071165a0712038c4af08b2129c1bd80710abe0f7239bc2710356011c082873b2b9d169e11e8ad48a5714ac4b442718e7609c2295c23f141509c639b85a7115e14ac0ed8b7b2dea54a41ad82708a57169c457845708a6122c295852f2de514ae2d380390e7a01e4295473d8962129c39680e70b4e22bc229848b0dde1cf22d3d529020909c60f780e70a72115c22c82e904c21c4c39f874f04e216a42d3427196622d041388b368e9f2d5c5e18271171d1cfe5db8b5304e22e2a39ed56d17911cee13e8baa8e6f07cc5d5473398be315c64246e19b3636cc3708dac8e5f0aa415080dd25361c3238fc0f708d90aa614d82a90e191c6e6638cc30c56330238bcc910dc23262387c405072a3bf40cb470d81ce1c32327c6550c9e0812386c70d0ae715cc51a470d8e1a475c518470da27202c48198a2f12f228b49f787ed0fc229f45298995146513a627a84fd09d11c162f282432dad0be68f5901905f2184c22342f7aa76114ca2794970daa0bdc24e93c88d630c9480494a308d61a541cc841a8c0704f4358447b8e1e180a1bbc4ed08f50b861bb82e0868b09f41a245e984ca2c9a030c41300c1068620281a0875303041d4430f8bd20c3a076c0ed029511ce0a584728e0719c45a8437786ee052a37ec77902951b760a0866b08350dce0bd837285ff0bfc5d9460fa0a6175a274c4e908be1caa293c05b13590c9e3078ef5228a421c19385270db9064e05281928dd7090c0a7806d29011b9e45c814a8d63577c35846af8196308c35783a917c1064e0a882048197064c06546bf8bde0f6a35cc02912cd1ac6043805d00411abe0d08d5918451a8e4d48029159906866ac81a08d331a7c14d4693858a1a1e531802913151a0e383897e8cf705ec12446798a4234d2323d491059e0412171c2e31ab5180e78d91e88a33146431786351db1146676586291d9911763388710881f151c29c4315935a26ac4cf89a5062a)) (q (ReplayFast.packedGroup 6 0x2640f38039005a03f413e81db28b207bc29c8edb041234c2016c20b03ce09f4457803903de076c7ab815d0a12016c6a88d691ace358c2d48633005a0ed453a405b8416079c01c827d03b6057402d84eb2746175202dc1db0132079c073853904fa03f402d82828417075413e803903b6516470a81e7013214e46a680fd1a1e082613b828283b702640f381d50a720a0c1048b7b1bea353407e8d0f04ee09a470a8df90cd636ec0ed820b019238220edc0fd008601e410d8f3903b651aa10dc04319423ce2105c27d26d20dec1e283bd0eb212ec021871d25f908260f381ab0412372410e8cd7043638d408f8d508413081c0d581d50416082465e811f1a91090601c827d28b2090407e82a3005a0ed47a585c8854714e475f82771a550a0e0ea827d1c4a37f40f781ff00720a0c0ae84eb040e4e8c6ec428383560c320f0c5392df231020edc4c510b5075615181e106e60b0c02181db03aa07d46b7939305050a8e0f0837303b6075491f41e18086076c0fa82a30586076c0f081d505064b6c0df854f286a045a151c0430586076c0f781e103aa14e40fa81bf0506071c599958f01fa3814151437381ce1ef2161c0e703b60b0c0ea8373037e04bc1cfcd6f0d710b0e16192db04fa052c30f800f000e09ba1b9c04303b607d2198c5810052269a161c3e70e0e46e43a286d70086076c0f781d501ce07d41b9865904e251c4503428383de075432c85d704e309c476a8ed30c52391a138d5dd1c9618943198e4c80b7016c021805b074209c412086470a8e0a0c236872307cd0a0e2968f51229207e2120c05b04e214e4120940304f109c629c879105860b2413842418742016c29c812f01c60a0c6c682c308a60cc4504831901fa0904084433185921ae2161c539025e1e44164833120ee280a141c05b0a7204bc7ab83e72dce0a0c15c405b9ce6016c1d082c3073e191c75682771a522d1475288251412068c60f80fd1abd0e7e02d8e7307420b0c6d18273073e34a2161cbab0e1a0d9c4f68a390ad23a942ce94d91f1e165c7c893311d5a148c754956d1476170ca4c8a2e80b700a45d58e7300b62a043668a35140a0b0c5318fb10c8e0eea1cfcda3175639cc014805b07421b641cf8ead04ea27b41ddd05b2cad0e862048a2313da0b1c51c439f97561b647c290f486db17bc393435989ee13bc22f955e802b04bc876926100290c4e2d7820085df4f74223426d8d420aa20cbc967058e262a088c5391f0a3402021c27d0086065c136836d0da243b4335948b0eae1ed408842a383fe196430f92db2b7509c60748a0284db09c417782a30aea065c021827d07ce039c34e81050c8e5c040ba86c304da04244b342ef8546065c13e814b2a4e0f9a151c0e7008609240218271020a065ca48812f247e1ae2138c197008614e413e82cf01ce151c0cb827d0086052c07e80372b9e155c151836b0de909b629c812f00521a1c56890d31581099e8ba80290d0e0bbc5684261895a25020cbc0431f6209f429c86f10dee1b2c0cb8b450775065e29c827d020a22bc12e826c808714e402181970dee04140dc8278832f0f9c021819703de01cc03c920927ba09f40a58723088e1c7434d868f04c24b4c010810f0742073c2dd840f0a021cda130c27d04ba098414086d1073a19f20cbc1050087065c02183e6832f139c29c827d1f621bc437b86cb036e0eea021c4e704fa04bc34e87230e425c040f68267096e036c7b880f907be010c01b90c704e247f437a81972c020c4a0cbc7230e42099c25b84e70d3a07b413e80db1ee20f7cb8080f9008600dc13891fd218e04bc0cb43139846139c0d8810703aa046c08e8733017233ba138d3dd0da21bb49de426789ce1c8c38e81ed0e424f7413e814b088e099c1cc83df008a3472133c4e70e461a7438e81ed04fa5c0439093dd0296111c33a80e30a7204bc78e90c70b1206dc2c786ed01ce09c41ac844307ca0c4c2dc839f08f659145c68267173109c61ce84bb2c0209c45558935032e458a189d0c709ce4f741ac85b903aa0c4a2dcc4af091d1626391869d0e3a4f7413e814b088e43b437a91ed091612ec1ce80e705fa4bac09444e7a7ba09f40a585b909160f9c39d84e70dda1a7422381c7008603e406d83771dd61c3a273c3e704fa4f740a586f70b12117c27384ad03de1c92273c27d0dee164c0a585b90d964f741f3858909ce117c91c8d1b08fe471439d848b04fa052c09786b1089a19e239dc3e70b721b2c13e86d11dc24f7429c807900e61c3c37b81b91b191c3e366848b04fa052c09786ed0d3a1c8c223872101f2036c78d83770cb211343b345b987ce490437882d727ba09f40a59365088e346c2dc93230efa036c358c3771db916e6378871d0e424f7413e814b088e1c8c92082d726ca1ac403987372b9e03e40ff80db0b7212ea358d2410de20b5c390872323fa04bcb00956b0cf3065c9734667a4a6334a307c6950d4e106a155c60f0c6a0aaa307ce990c6638a2141c2832a55166e0ef80f48b2b074430f92ae8a93457c41b451b97ea066439d40ad815a18ec2c043b9811a07021a2c539025e268c4d28fa913150c8e00892e92be509be8b082fb0871091e30e8ecc83eb09bc3dc83e703ea091c0f6877d0e461c74771827d02960d1407a832300da06f21a2c26f0f72091c3be83e703ea1c8c38e8ee303da) (q (ReplayFast.packedGroup 6 0x7f407395f325ae4ba41b582fd228a0af4a1d810682f300b433f41358d461cfc35c408d85da1a1a02bc02d1c610136016808d00ae33a460f813502f23aac0168225009a380a0bcc02d0b8d04d6016808d183e015c09a408d82f202340168bab1bc24e849d186d90aa6123a0bcc02d00ae05e40ff81ed0456084471641ed805a339c1098cca82f300b40af805719d205e43268e9f017a320c0eb92a8810f00b40f6405780ae021c016815f2cad07d6016820a83db506c6d14087805a0234103808d010d015e046823500ae021a075c4b52371021e0168de128da4eaa02bc02d046a07d40f987310c46075402b81ed0caa368c7558c1f1d4a168c9a780eb0f1e1e641d288071012021cb37850a83db08d40fa862303aa00b46d18eab1d3e168c10f96930796380a043c5a30435015e0168da3005a015c11a808d0c4607540438f051d56080c64185a31bae4dd421b909100762eb2043c02d00ae057c11a808d0e62188c0ea81ed1d3a168c29e8087040631f46eb964707c61e3c403860683db08d412081f4810f021cafa81ed281d0906016862303aa3aac2d196931906075cb364235805a07d404681d50c22192c326937d1b463a9474f8de10606307c105d5f500ae375c10141f5805a20bc016876b03fa07442d0902523720754046820503ea3d1c311823525d200141058bbf0549082e132820b074a4bda11ad53b24dd086e29e8606841300b46f04207a6fa37820ffc02d105d07d60168da282f300b45ca408d805a090c417802d03ea090c0fe808b03fe02340bc8cdf03a213d4a384179abea0ee2046c02d048607f40fa875f011607fc0e885a109fa121c8dc857902f2188c10383a5022a00b40bd81d504ca02341058d9e840f00b476e82a882f300b412196d703e607d43af81ff0c46081c2bc8591090e05e4a9c83ae82f300b40fe808b01ce46e40ea820902f202341b48e9c82f351dc0e8408d805a07542d181fd02f60994046820b074a2a3447181790bbd02360168d7f043232b4afa808d2839082e28b93732a4908260169543088a368c75587451d2e0e942d194c7006609941694207848619620ffc243005a07d40ff81fd011618440e885b729de57820ffc02d048607f4ae584f5204a184405a91b902f20ecc71841f5805a090c10241f3805a2caa0f7c02b22c907b6aa592c483cf1954b2641e186b60b5a0edc5210db907560168ea883373f1c4b54195805a2eaa0c8c02d1d3d04be0168726825700b494d8292822300b46af410d805a307a021c51b0085022612181c6810336446e981831ced010e5fa804317fa2fca021c19b1b0100e67b0952c806b526407c402d805a04ac13e812f006a07e44d2827d025e00d40fc80430d4626b4779907c806b0ba40f7812f04fa3fdc0218539006a00a4351868704f62b04ada931d057100d613e8ff7008607bc01a95b5263a04bc0218539058a4cbc34340358a720b1409783450d4500c640f8546805b041c01880fd007214e418c802d006203f401a8087011100d6073802d006203f413e814b0aae00e402181f503da00d40978edd010204343d5802100b20e7a040c02d006203f413e814b00861df4091805701ea1acc38e83aa80b7037417140318a7200e413c81ef005a07b40ea80311bfa2e846cd8e251d1216a41f3871d00b606540888e84806307bc01c8539006236bc1398d308063039c04082e90072343401681ed16da07546bd853904f2151c6dd81ef006a1c4c391871d05021eb405383a516320f0c6968da70062145419688371e8a0c841ae8dad0223010c3db4081807214e413c802d03da07541398d131a1e2d6c0c885a907ce1c7402dc5170a7200e42a3827903de00b40f680350e261c8c14087ad014e0e941e185cd0cca152201cc1f3005b00b40ea827d18ca02040f3803918e6081c62e81ab28b2327c02d81e0810300b463d8539189a09cc620805b81fa311a016c02d0a72016c2a380fd05c5016e04081d5013207bc01681ff01ce016c13e811101fa010c1f387230e3a207c140801703b603fc104846d2512092485c93c907450826040827d07ce4c74088812f0cd603f43ab881f03b603fca6c87230e3a0a040f7805b005a02640a585390a5a0dec36e8d2d0ac216cc1ce86570729076e13e808107ce207c004931d0eae1c8c08880fd1b76075404c81ef005a07fc0a5824300f2076c8ff916906ee02520edc1ef0a7204bc899960107d50446040802d02210206016853904f203f418c405b805a02640ea80e703de07fc0dd805b0c96092202dc1d5013207bc01681ff0376020402b805b00760df403d405b83aa02640f7802d03fe076c32a862301023e241048e111af6384c6dc8e070b46016caed420983de026464483db2ad207bc097820b071e16a4104420b9d7a087c6f2420981ce14542e488371e8a3944406835b0852116c97641db83aa02640f7802d03fe05fe0dd815d81ce0922040c1d5013207bc01681ff2cc605740408e13045636e20aec1d5199233ec10f8cbc8103075404c81ef005a07fc07381bb0492195405e82251d99016e0bf8dfc805b082c040827d03b63d5c01c94590132079c457812f005a03f402d804302ba0a0c10482a308e218cc1da8e4f046a344a104c5391dae09dc697415d8416016c2d4802d010200e413e81db02ba14247ab809903ce039c120828280b7) (ReplayFast.packedGroup 6 0x2a62124c24900ad0d0e1a1801e8a1b039c0f986b887730ee4082449f81ce092411e861d1c7d121607385f51355066e073819a8663039c19842e981ce0ba4a438639057104563e6811487ff09a424280c50219007e1ff814b0d9a1c3400f91570c1a18247f491ed0de2163c321850d0de2076c33e849f0a8e4c8c102449f968a1cdc08243ff82961b3424f86f487e7039c1ff842307e51606073899f00522aaa2b0c0ef02090fb607383ec8ab304ec09f8010882310446c642d7871a26c2143c7c50ea203d213bc28704ee063416b455383aa0944312808086b31544ab9402d805a0d622a7c02d18ed0aae01682aa862700b41894549805a1d7a08ac02d02291516016875a852300b414842cb805a0b2a29ec02d1b1d14e6016864e832700b40c94027805a009a274c02d09d1146e01692cc8a2f00b484f4515805a178a285c02d2af114260168bd28a0f00b4a5b401b805a006a27dc02d25a10bd601682f489df00b49554145805a0512273c02d0ab1138e016882489ab00b42d24185805a06120a4c02d0291121e0168cbe88f700b42a24471805a37ea22dc02d09c50c460168310888700b45a54427805a3362207c02d162d10260168b1087d700b43b043e7805a141a1f2c02d1a210f7e0168b68879700b4a2943c3805a33fa1ddc02d118d08060168200877300b43aa43b3805a2fc21d7c02d09a90eae0168e9a874700b499e4205805a08121cfc02d2a710e760169494872b00b45fd438f805a4afa1b9c02d24c107ee01681fa86db00b46294369805a35ca1aec02d1bb90d160168728865b00b474b4327805a3a52191c02d0e590c86016872a863f00b46724319805a3a72187c02d19cd0c360168e6e860700b46cf4203805a080a0fec02d03f90ba60168b8085cf00b45d142e3805a2ea216bc02d18390b4e0168e2a858700b473642b9805a36f215bc02d1c510aa60168c7c854b00b460d42a3805a32d2149c02d1ba10a1e0168bfe850700b46564281805a337213ec02d1c3509de0168c1484e700b46654269805a320a128c02d1d4909060168eac846b00b46744221805a39ca10dc02d1c62498c6414213805a131c22f820b0d2e1ca2105c02d08be109c84f42078d46159c0cdca9d005226720a6c029156d021e01681fb079e07f2017cc9d0f85004e27584f70ea5004601685ef002600440fe80e7074a1c4c043801d118e34a40ea8da30282559c017867f0335021e01684c70bde1cac0098011074a380c0168713019e1c9c1018d2903aa368c28b9567005e20dc3c982211b86053467482652bd6338c98e8de12dee021c9308472819f00b47494013805a17bc18880132066080c39387631df20044b86920101ce174c1d2802d03fa18740738713003a0204067866503aa559c0cdc8370f2619ec6e140cf805a36bc3128dad05ce1942009c02d0bde07f40cd82030022004c06780a523ba081ca1d8000840f00b400880e7062217bc0fe819b05fa1bf41018013019e1c9c96684c70e56041403681bb0abe43b48b5847320aa07b6016966c833700b42f781fd0022004c0ae80cf805a1bf433f4013805a131c2f7872b0e160c44009882d0c4213ac27d8250802700b4073831105fa17bc10180130792004405283a50e2600740408225043e00b40fe82030336033c33b86031961033e33280ce833737bc3018cf8819f00b407385172ace20dc3c98dc3029a05ecaf5824905621954103825e810300b4755401d805a380a009c02d098e17bc39587090e160c440fe80e702ee2fec0c8863b0bae090c32b93a52cd9004601685ef04060044009801d005a052c2af80a501f21a74067955e803b00b407380130bde080c0fe8011033615cc05280f9061e052cae7801d2a72090c3648d3500921a8c35c82c9010211cc7f14081811a521c17e8080803b00b400985ef040600440cd814b0abe00740368000803b00b400e419b814a265407c4013a182004a0b7d05f0609004e024802d050e1aac2f78203014a004433a816f2c4e07f4121953901c6028c04c80e7002605e40f68029033600b40b780e70bde080c05180a501c6004433a86ab002605e435484c70e564b34105812319c657d4084420b81fa0034142420799c657d402141ed8d462b4456089a5156e1af424a8605236e1b120b7c02d002217bc0fe820300921aac33a80e3014a028c073816f0027004c48480291f8e50220b7c02d098e17bc073872b0e1612c42af84c9049201b40b7929d0385033e38580f9061e0c7c22f401d8bde039c00e4049805a0db200ec24903f9004601685ef0406004400e87630e4d007600e812d0021007601685ef0646080a008c02d062200b406d80dd08b200742f781fd0406039c263837703da033c121801100924ed417e90f50e5e03bc07882b70daa1ad429080430d71012601684c701ce17bc10180db03fa007422c83770cfe033a008c0db08b2007400880fd01fe57cc21e92e9064e0122067c02d01ba007400880e3046e0264124872b0e4e1be425a8675040e57cc96b80a925d20bac17e800100ca06bc15e848d0d761b6c30c860f09920fec0fc8405019e1db47f2873513c23f1c4ec4001805a0002103c02d01fa00020f6c02d01b6007422c85ef01ba0ddc0fe80e70ce607b407e850501de09240fc897908fe17a40e18551088d07b601680dd08b200442f78203014a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ea328c1eb07b5193e22c848e8c9310b4056855d0c7519161a6819a8b2b16540e795ca885b191422d842d08e1191e02e81288c870be4108463b815a3bfc2f4414d8d5e5c1410040e781ce0532046c0e7011918e6073873c84cf039c133457381ce15ca09ac0e7026908a607382288c67039c3bc462981ce18e2162c0e70589065e0738196826f039c09b452b81ce14aa2d3c0e70b4d186607389208c1b039c89b460781ce1a1a301c0e712f117d60738adc862b039c18a45f181ce1a4a293c0e70a4d0fa607383e8815b039c05645e981ce56921b5c0e706d5178e0738ad48bbf039c32445d581ce2af22e9c0e72c310aee07382ba8b9b039c9b545c981ce3bca2e3c0e725d9170607395b08b77039ca1045b781ce23ea2d7c0e7140916a6073888a8b43039c535458781ce29a22bac0e711ad13c60738ab289df039c55344a581ce28ba243c0e714b911c60738aac88b7039c555445581ce2682226c0e71569110e0738a30884f039c55c440181ce2afa1f6c0e714bd0f560738ab68787039c56043b981ce2b3a1d0c0e7158d0e760738ab086d3039c4d2436581ce262a1a3c0e7133d0cb607389aa8643039c4d6431d81ce269a18cc0e714450c4e073892884db039c56841c1837209b42c781b91e6615120c3c18703821432186c0f1098603d42af8f4e86071d0427f42d1821a031c0c842cf88d21ada084c4e3042101c622980710eb103fe08485e52c4e0b44097870d059e03fc93b830281ff17940979627059e03fa185c4c109d20742084c2d10bca04bc34e96270aea143408294912e0205d408440ff8bca04bc34e962701fe20ec2f2812f2c4e00c4386430386064c742a343039a8a03f41e142d1ac4e052c2f2858f0a0a090c18942c18aaa163caa6850c852b039c185428381ce26b40148ad0850311544324257895212d4190424d8db24512115c079033508667ec801c8423039c0f986a283ff3be40cd4147803a413425590de827b0e5c035d21703350136272850c803b07cc073801d0a1a051c0cd8687009a01ac09e856d058e10a4735406b81ce0134014888b068601aa026c0e700d62424026834302790136073831d090a1bfc0cd849b028e1a1c00e850d0ada439c42b8fd70e3216f416383d515821b04682867503fe01ac84a96c509861dfc02641ff81ce051c18e8485003a1434035819b0ae6007c1d0813d0ada1a042c340cf852a13ba00ec06b048600740678235023e044200ec14700ae110c10c8211003a02045a3820883cf053c0e340cf81ce051c04680ce828f01ac7fb81470db20bec53f414785820bec12b8b9d0db242748df82550b5e090c0a784f103f904f607386a2821f543c887406b81ce0c74242833103ce08ac11b8281027a051c0ff85bd0b86160412682fb19be3274035810e849b039c115828106620c74242813d03fe56942e18581046e051c0f3819108960e5c2db8ddb295609342aa91ec849b039c140813d0ae61a1c126822b0662569411b81470d9a079c0cd83470b7206442db842720064c741dc428182ba08aa0ffc0e70ae6079c18e8485033607fc11542758a7a09be9ca828484570cc4103c23d00ad07fe073823703aa1bfc198842b07da26940ec81eb02161c6443788470c7a17cc66f847108b61a1c04682752c3504f607381e7063a121437f83310336569411e8147027a1c64433886f0fd6211c43a863d0c8216e42f985551e220cb20a3c0e70662081c00080570376094209ec14f0b7a1b7c366814703fe00040dd86f4821f1b3409484b3021e187c1018487014a04f47ae826e828f0c7424283310b8616040a785c104ca05ec0f38cdf06320e5ca2a94ab06060a0c0a387950f760b44140822b05250a0e141822b06d10c0e1868303028e1e543dd82d08633039cad283310b72112c18c432d894a10020f3c331047a079c124c0e70491079e073819b063a121437f832d073a16f419895a5047a0fb448481e70d9a0d9479885a90b4211340c845a9816602d46ef80210b5217c426a43ed9e1220721cec1d501ce0cc4196823d2b4a0c7424285c30b020d941f6890903ce0e742d0c0e7134a042c2b9825323722904343808d0242586c434868915810fb6073831d090a0cc42e185812b4a00a444581e7073a15cc129924f1482268c090886883cf039c19882070002064412881e700ad0e7605980b50d9a2a3c9ab8ddf067600842d485f102ee1d321b2c0e7065a0fdcad28190865b0fb42d0431d81ce0cb486087070336437c18e927f098a1e042dd857309f6039c34383310d4609342b38e64863b0cb4860831d0622160218ec0e72b4a066c1d2839d089a3adc976831d06c916ee383837329950cb6860839f075e0e740cd85bb00520cb44d1839f063a16021d7c7070f02052c1d745bb81ce0e7c48483af073a4bb419645b981ce05344d041a581ce143431c81a48b6f1b340ca94e4863317f418c45af88a2001c2ca45a9823e59942ae45a3961a007a2c4c14f04050bf607382fc8337039c2d18aa50336133c4ce88ef0b522a8c37d8407145a04b485f9665223213442cc84bf01e60bac54b855d0b1116a6860819a8b4b187404045a381ce066c2d190c11545168e073819b15022a844ce90c314b60bb408583d91536446407b8a2d0d02586a044c58f029e02222c4c5710b11168622581908b2f0bac482458981ce) (ReplayFast.packedGroup 6 0x5c414180e9042204c428681670463188c0dfc0790001059e0b8828301d2084417981639492066a074c02902e2188c174828310ee17ec179887d0ee61e9c42380e90b5e290c314809b046202a40e4815d0b5a16e40b1863b1dfe08ec0cd41638c4616042168a2722da18fc31e93390336025c2aa85bd00ca47440a481fc81d305c4174828310ee21f442387a70ee621e478a82f301d2058c0df8581033607e40b383e9252a200469341bf8052101c0a7862c82c70ba41ac817105d20a0c43b82f310f221f43b987a7108e03a47eb86230bd217ec11e863d0b7a40842aa829502c606fc10181c9046608c4054815f038601cc03682fd087106fe14181d700223ed404b416383fa0724118815f037d03a62c982830bf6188c11e82890b0210b40b1916d267216e404b80651fb657b418d8149234e038c854869907d203a42b94289847a0a0c014862315f60f5405680b121360a2406885bd039202641018359829e07e2174c01d0d9a490411e862302ba0ba2172c16105ca599c2f9954b07a90c66311800082e305c4860860682e3025c18c821106b20e742438425076a066c00e85670b4216ec0b843b58c0e121c04f83ee873b0d6499a860686b3025c18c82110c0e0fb423e942d06b2066a18cc0970c0e2a040148407073a0c621d0c43b03350e765408575223204b42e0966501e615741f6942d167e121a1accef9090d0cb66438c2119d50ca622f841f06450aae15581d4856b18d43138e2285230aec2eb414983320524082420f8dae123a0a4c20f046e0a448ef846f008e14c49a582b500e204ec0a4835905e905260cc8f1d025e07dc10782370ade0522107cf1d008e14c49a5813b041e00341a2420f9e3a011c298934b0276083c28a86f2841f083c0f5812e841f083c1084291820e066601d81990a62477c3bf934b08de01e415a4199a6a600ec1948f1d0a5a45a49a5833d00f20dec2868291065a1794820842d033236aa148d0a9042211bc286847309f641042a28291085a15a4763432d820611bc0a5845300de28ac0ce88a904050ca69a9812f0bb217ac2f296ed2d02408c03c837b01fa14341948f3f042210b437081999d06066476343298d3a0b82169c4af00e20f5a14ec08b0421067608d811d0871051e1a3842306d1035620c842509dd007e366801f0686568c37a8b0f027606742864097890a0cb416985e3012e0e7406a81630ba9035606a8f0301aa0b4c14e81470c3241541948efb095212bc25b850122890ca60a382d320aa035421a834d012e0a7430c83291aa6114c25e8f3f02361404247432981520b4c06a834d0bc60a740a385f50b2615ec286937d0136161c19493fb094e3a82194c29d023e5bda04bc0d505a60a740a38619097e10ec26f83a12a963bfc82a811b0a02025c22c855d0652218c7c391168743035421d84bf05a6178c14e81470bea17542fc8419047a02c430e849f2bb233b42c9825b108202dc97485cb0c79035606a81470bea0b4c87b85e281ab0b4c2f1823d028e17d42fd819b08560e842ea832d0eda210431e85bd076a03540328214876b026404f8d6107390e860cd82d30bc6051c2fa87750fde21f47ef42d3853a051c2fa832d23ae1754819839d081a027c05894630fda1fcc3f0877714fa0c6c16989950ba50b4e834874e853b0cb414e83b9028e0b4c2eb9033073a475c2ea840d013e17d41d0831b088a53121d0c32d028e17d414e83b905a6175c8eb85d520660e741d083b5081a4f1c071908908121e0a1dac29d0772051c16985d720660e748eb85d5071a10342fa82110d7a128a1d0c29d0772051c16985d720660e748eb85d50bea084435e83a1076a066c22084a08947128c8cb44a189b212b45a782eb0d1911163f284098fd6518a1dac32d053a0ee40a382d30bae40cc1ce91d70baa103404f878d2afa12821aec50d01c60d4a169c1470bea0cb431185a7053a0ee410882d30baa2cfc1ce8425013e0d741f7819a86bb10942cb92a285a75a3c23e81ff07390a76014832c828f121408cc29d0b0e051c2f1801d05a60e7408c835d1dfe175420c944c86bb0074169839d053a161c3a38119097e186431981470bc61b6417d859502360d742ea841905ce4f3426a435d8db20bec2ca824d2a9602cc05a845908ae184c28e802102ba1e7a169c32d053a161c0a385e3003a10940b185d5049a10d4173429d803a04b489a829d003a04b490c850d0a5623440ae8aec806f59940838103006e1572075c0eb0039067e21a819a81d71844075882083131b64a368cbb21be046c25584b1049a4f320c2cc6d1c860ed471b40ff8312067c0c282d2812f123c8a290c88117142407f835d063e1a7c27484c7012e1024a57850d01164b1491f409789d2131c284835d063e1a7c0a5858f0e0a19842738097088913a618f869f02961a6c27485048a1303fc18f869f0e1a1a740eb81e9002234ec991803086bb0c7c34f814b0ba2141218fc5e5025d0b46121814f071d0ac60e38c130a1905ce0b982b102550b0e24c849513a10a96152831f018202e415442b98912115c233838685270e140cd427788be42aa0d1c43d0335063e128810d031e08220c5c5090442062c32a82d0831709dc0d1818b06b909f62b68210830b06141ae419f833e063415c4189858609f40c482928acb57cc2b2466589620aba0fdc20528fe)) (q (ReplayFast.packedGroup 6 0xa40b083c28033019c1f181f3016202b404280e7015e0bac0988019023e00a414186050e02453c2b8887910fa160478a8fd70fde46842f3819b02ce025c93b8211013a52ec1e141678116131c19186c9042219d41e1849520c6118a098c0b1046902be0578085016207cc014822919d502be0f980850506059c0988605005202ba0b3c1f3010a0f8c1418605005202c47cd8229016e453c43e87ef2342585c0cd413187c6021408d81311e5e191c9be938125d208040d4820282630f8c08d81f3010a0a0c302802900ce006405680b1026218842d982290e02453c2b8887910fa16047eb87ef2342066c64683c3057e122c368837702c30844a5d809682631b6c15f40e781ce0f8c04285b10c42153441696ea81cf02140f980e70262047c38a82828263021405881f319f6181414140e7810a07cc01482830c0a02be1148eb4810b019c7fb80ad00ce07cc14a85a30422452404b801d0052437c25894d9010a0bfc071912d078502b603383e30cc607cc05783310bfa08f41f180ad01620a0c1af88410c7a16f43b680d101321874014822903f21c04146923d039216240ae40af83e60f8c03383310bfa25442d2409b8b26066a00ac01521e6052a033c1f300cd01ce220819a80cf00a43038067015e09b4179809b10fa1e9c03985ad0a1901ce0338607015e09b4179809b10fa1fbc03981390eea16040cd843d00f216441c38f1f04860712057c3890c0e01cc1a1801d042202bc04e843d01ce0f0c304827b0e1a04c403c85910572096c97a933e826301cc1c4834304220074057809d07860e7c04b86070d8204c2057c0af00ce02c41f1858107e64b0453287ec815f019c058801d0c0e01cc2f980e70b02027c0b080790b2228a43c187890fd61fa4057416180e6181c0738581013e019c05883e30b9a059cb4d816082cf14342e680730c0e039c2c0809f00ce0f8c05883890686084404b827f0786114ca43816185464bdc1b640e787120d0c10886c1003a0e7c04e80970786039c098c8810a19039e2c882432aa5026e30296c080e7026c198809b0bae007404d85d71502019c05884cb07c604b4b2490c1217e241477c85991fc2101404b84a705d611c497b830502161bfc5a6838d013e113ca05836d03c61fb410f92c080cf026c039819b00ce109c07384352c91039e04d858500cf01cc0cd813102de039c30393190a1a05841a68437052a0a0c36382f30472059c2c08171013e08442c6838700ce4e8469d8c5c82cf552c0b385f30e7105c636f9319052a0a0c014953b0b0205c42f281850aee127422b91451bc604ba0c2d3c903324a1a0b8c09f0a1a0b1c36f823905e6058404b85df080e3fcc43d870d07861f9c3d9845301ee0a9c4139487049646b462e8dc90cea07a414c416f826201cc0cd816f086e0d348e18fd910424c64257850d290e181c0b085812c06027c1b6416f81ce04c60399139033501ce04d8073026205bc2eb91d7080105be1ad801c826301cc1ad801d050501ce09880e70e620bf404d87310bae00a40398097080e1c3430382f301361cc42eb816f0c5258b20b7c60723ca21e47eb90571f5a090c16d407381361cc42eb82950c0e0d6c0458211034a05e404d87310bae179414a860705e600a42c08639013e3acc039857906e6321c09782f52bce171c757407382de0a54121860700e6090c7e0870d019f053c067407382520a7c25b800500e60544a55818682df17941fb83b3025104c604d87310bae40cc8eb84ef013e0d6c09685c125ee3f84226917d188903b637c86fb0f16025a074c40d28c5029ea7c9031012e19d43bd409b814e026c86080968137026c31180a701d22a044ca830481d3026c11e80a7099e05c4203816f025a17040c288770bf621f4423916d223224d407b84a48137029c076819b1df203b40cd80a701d2084454084cf02e204b42e092190152061404d850c81db03a4108816f0926029c2678a81080e08f40b8812d0b82061443b85fb10f221f40988f15108e45b4076803709490616189852709e200dca16840082df2cfc0534131815210ac11e86c710ee1bec04d887d0a8214344238443020e18f40a785bd03e903a61ec80a782620074053816701d20844014817105da05bc118850c82df0b943d287e7049d059e05480b11dfe16e2053c581014e299442140a7846617f42dc813101d200a414a8623085a08f4053801d0422188c0b383f50c8215a40df850c82cf114c1a6820f08d60bd2053c581013e08f4311842d046617cc098801d0bfa16e41a687f101d208440148171078609ec31680a702ce0fd2053c6410aaa15a42868ee91bbe4774a9680a71e3a1c5c63c41678c4a16f401483c30b02027c11e8623085a17cc098801d0bfa16e41a687f102e203a410886c102de059c03c8199258a05740c2416f805208441e1827b0c5a125400e834d052a05bc12b840282df0074383834d0fe202a405a816f0e9a123c08f845924d215720b7c01d04221b0431186d7047619d47c7958102dd08ee06887710fce54fc286814f1bbe0a8401041678c4a16f41a683850636059c91742338c4610b4098801d01d2084401481710c4608cc2aa85690a1a08ec14483cb025e13141e1827b0c5a01e46ef86a9067a4742144c62307ea075211dc5bd239908ce098801d0052188c31f81bf1485059e33a812e8263) (q (ReplayFast.packedGroup 6 0x31c40ae81af0376316c6498631043a325c0ec8c6280a310140148019004606842128051187a032466a815d036a05ec0dd8caf19e618c42888cf70f96076438d40518052189c67c80290c5618bc202842b00460684212805102ba335a028c17b00a2334404f81b9199a387c6554051805206bc0ec81bb0e36087c65b40238052101406380c1019601440ae86270c5630ec61c81d90362008c10f8c30834300a414a86270c56068405e83a917ae2f540ae81d903620a3c10e8bcc834300a4315862703422f845f38be502ba07640d8828f043e2f7214acbd9017a2fa2147cbcf017a2f7a146c42907a90a260268170850310ac0c8427f878e035a138c2710cb200a213dc01906d109de00c87ca84db00641a3426b8032180a12dc661005103ce079802882ab055432d802881cf039c014424f8c8a058c80b419982de06640b8424d874213620fcc39703f1092e2cf82f4848b016403d423ba06600a211ac03b008a0402075c5550136163c214881d275200a2040c0eb010108ce42c848f00f604c2113c02901ce089a044c089005108c62f38028845f14b40c3422d80ce123a114c3430051089e0b1864502dd088e1218028842f19140b8421382ae11b2105c1712822059a0fcc64507f907d60d58d5683db17bc13b41e38ab2084a009c013244d07362ac820a8397131c2a741bf894e0b4a0d4c5ef19b5066e2f7851680f70d6c03d418b86b6112a0c4c35b0669061e1ad833a830b0d6c19b417986b616720b8c387033505be1c0819a82cf0e0c0cd4165885e066a0b1c437033505861bc819a82bf0dec0cd4157864a066a09bc375033504c61b8819a82170dbc0cd40f38b22066a073c58d033503962bf819a81ab15dc0cd40d18656066a058c32f033502be2c1819a815b162c0cd409f86fa066a03bc37f033501be037819a80eb01d40cd406786a2066a026c34f033500de0a5841a8053006418e4025804a0f2a00ec5610041006600c80370b6e01dc0148067218604b4268840122220bac226804d003a109a026cea31f5608441228096803b01dc0338019006e16dc01490c3080204b400e84ef0c4603540b282bb1fbe025c43e84c121e6211c26c82112262013200ec037005200640339033084e027c056819b003a10041788fdf10fa211c09b8a492042173c10840ad9df200a204fc0291df219d400c8037013e11340149033084e066c00e849308020394014910708c5027e00c8037005240cc213807700ce114c356809f012e5564352821111ba066ca548082813f43cc8a486ab0422100480482f102c501e6126801c806f019c0148077006e01e2042c489295901e6096907f0206444409180f30aba566c86086e6806f00a48eb807700ce12cc03c819b003a04b40819111020e53a407180f300ca0214368959b006e216411340858bae0844182940704d613c2041c56704a101e625b84ad12864fea03bc02900ce430c0fc40298052019c00c83d5052a01dc04180eb0db2007417d88fd0662513c1a6874b04220f0c30980850ae642cc3428f1510ae537c28693d900f2115c8c9846725f1021636c82fb0e961854309801d1e1e132420f8261010a04a2041c077052a006401483d505061334041808b04221af40fc810b0e02422c43c887b1e2a1f5c04f846f0786113c3ee838b230a066c0bc845b252a349c418835c813f0a0c03b80830116084435e802900ce00641ea81f9211621e478a90570e0208a4014810b052a41fc23780850aba0f0c0cd81570f624314125867505be349c0e480110b01020e0fc8331047a0a0c2fd8077005208a47ef887d108e020c0cd85e9149218f410885bd240d020e0418283066200a47ef88791f5a00641ea8eff1452116a041c283066200a403b80671fbe21f44238229052a00641ea8083010b41fc3ae855c8107019c0cd85e91492408410885550d3e219203bc067003200a41ea808300ee02041418211012e0cc42fd919510fa211c37d8879010a08f48b691990b02066c147954b064a3e1c4314081803a06244a8407781060cc400c802907aa019c3688077013a0a0c2fd819529ca020204ec6d1003a0bec1a69145085e5bac8c992c9237101de03b802900ce1b44041833100320f5404f823d2c3901de01480670da2020c14a801907aa027404f834d228a2a2c22c82e700ee192204fc5e9032102760ae8083812e006401483d500ce03ac203870d0452020c7d690571fae0d2a041c029012e00641ea806701d6101c386809d04521b4404182830df60a543ea87a310f21cd48a78479090217cc056809f0b02496c05480b5015e08dc05881c91e62075c1178243178a5abc0af850d2b1a062a058c0670da25b3418485e70abe5abc5948202815f0e5c9b1925b015e5b3405a817503d902be92d8f310cb9027e1d2819b0c720b0404f82230552171c9028326815b1b440cd840505821bd204ec097003200a41ea806701d60a0c37d8211013a1014219845b013e5b6c3b7887923124654116821701a1027600c802907aa019c0758211012e0a0c37d84cd0c46027443c90571fae08a40858ff12a8e17fc0e6819105c61f7428981cb074e1f7ca2b409d8df603ac0564083812e00a400c83d500ce03ac203870d05061bec14a82f7013a21e40418211015b08a48c44083886e54ec368858d0502020c8a2409d812e1bec93b80859fae) (ReplayFast.packedGroup 6 0x363491386cf20b614f2009c03d09ee13d40a580dd1dc200d401083570025025627b84eb001a1adc0088a59025500fe00897090e1a13dc275800d2aee00fc04a86b714b2363204ad0332df6055c041c01b032100feabb96fb20661c34006803f02ae006c696403faaee1c3427b84eb005b1adc13c40118cae5c241ed957704061c3427b800d0022005627b84eb0a8e0b3c6c64011a2b2187a006c5ef001a004412b81a88023003400880150bde05a4b844015801a131c2f7814b002a00b44bf83290e163d7c0bb853102d20e3a00ac01120661c3400684c70bde052c00a803f0d7e06a48a9852d03c20e6436e860f045e011c00d8d08807f005400890330116131c283800d0bde05a4108803f02aa020c30581e4810717bc0068169007e05540528015098e0044283814b0c1e08bc93c8620807f052c29081da8037104c14640158022052c00a80af03b5005600884c7001a00540b4850a802b00440069302802300342f7801b007e05540248015010600441888f96802b17bc006801b007e05542a68029002a084411e8ea70f8a055c0b740838bde003400d803f02aa052c04184c7005a1a0c82a83288107052c29781da807f006c00a82110052003426385ef02d206a48a98399018200fc3e2861b075500fe35f8c9b02ad006e006803f003605a40db81a900220e641cd81d0803700a400685ef0036150c28c401b8032180c01f8095005208f406f83e502a600342f781bf03260054263814b03da117c041928901f2036c70b9087058a186c00d40df807e02540a98015005200340a580df085603940f680831e71037e014823d001a0ada04ac5ef005208f4006820505ba028c26385ef0746148401f814b01ca076a041c4c70bde183c2e291a2807f00542f7815d081e524c01f80a303a100fe00685ef0d7e3d5c102401b9c420ad473f8e1c802b005400685ef0296066c097870b02ee1a6c22381e10a0606ca00ac00d0bde052c854819b025e1c2c7af81770d36111c0528503030e06ca006c019001a012433a86030036143401f801503ba072a01fd033007e022c1648210809b05741024015802a013400c801b0a1a180c10882c9005208fc0248675001a10142f794c910ba211c89885f3012a10c40b281e702f2020a04ac19b0e1212c4024800d0bde02542348f6303ae015a026c01500920034263869d1a36013200ac0150032151c301403fa066068c219808b01be084437287d910be444c1ea401b807e17bc00d8243040a028c263800d009b146c332819a8037006401f86030092003400a84c70bde146c0cd84b10a8e006c0f08f6301460aba00dc01b03361c242588049001a052c0b2809502ae1a9c02682f48037012434d80150ce6006a0f3c4c70bde062c0f0924c807f00340ee82cb0032180c00a803f25a60faa01fc0490a5e11a401f41cd83460572006c5ef025e004400694af03973d5c165400d802214bc006814b03ce004400a86730a5e006e9ee81cc801b17bc09780190bde131c0d884530036004400a814b0a5e1a54a2c869d0c06072c05183c903d211b407a806d0bde052c0cd81cd001a154414382710a96017a0e5c5ef0a36072c96581e107d5006e00884c70036055c10996e7292214bc34a81cd009b08ac02680e50525079e3e281db88be066a01fc19b02961c2c38482ef0d69006e00884c70bde066c09782570e1214bc01f81cd0d6a4f74a2c4015898e17bc0a58049002a066c00d881f0e16002410981db00223ce4177945883b701240cd870b0eae131c27d80150346059433585ef0296025436883e703670134b754095862217bc12b851b098e1ad43e28521072a4424792808383ae09c200ac049002a131c2f7814b033612c4385801b263a0254236808301163ce40d940838052062ca4b844703b6020c10840958336012440f8009263a1c2c0a5852d012a061a0f2c01908aa1a2c19040df8ad615b414e8028802b17bc097903300520e8426385ef0296005447486a70036207c9e380df077a27e4108800d010500561d080150a5a061c004881e802b131c2f781e51e7213ec0e58015295d079626381b307321c2c14541b38cd60ccc00841b1a61645e410140c980ea03220d0c22b03cd05a60eb81e9002104ce8eb8028819715740fc40c980de0082063c62302b9030e04d86f2818312a425a832280a308ac08240238052008c063815d03e2075c02880c303620c3c3138cc5043e32e2028c0290046031c0eb81f102ba030402880c90196189c31582251c15032e6148631184903260d881331812087460140c7805208f401180c7018201446088627181e07941128c06818f00a411e82728187008c01480c30c5e189c3158cd103e233c2061c023005233cc31b863119aa07c467b40518046030c02880c71c9a00a40ae81af03e2075c06486311bd6087470640c99bda087470740c782fe030c72640518186008c20280290c4e18ac02881e5018e07c406481b31b6903260f280c8818f07940ae80c7019308946f940c783ca4e7c6da405180a205740aa939f0ccd014602881550366199a028c1af0376075c6f4821d1c15008e014842b084a008c0d08051018602f406386270c560324648817f18dd0326064815d18da2cd428f81691b8903260bd80c918da027c0dc8c691c3e3122064c1af03b206ec62c821d18c1031e05e80c30052)))) (q (q (ReplayFast.packedGroup 6 0x3d5c038813b0486068c1008187004e00dc100809704d60844340803900da008c25d921f002900e60ce84bb0e06487c965804f017500de02880110792019c00c886c804f094c25d8093004603d40108a3f25a5008e036886d0027046c08b40118006008c00e8011012e004c13540118046000c7ab80110456026c061848d02e100460018f5700a200e400880230a62011c09d818709864034186806d03be00dc27e805303d2023c2c7957300ba009a047c281005100de00185310f3a00da01cc02300a2000c1358531003a04ec2ed80390a061bc201cc013012d008e2988047000600747ab80710276008c0fb81eb0156061c0c0958b045619a43578105011e00e2055c0510046176c2f3853100063d5c04f869127ba00da04fc06700060074298921f0762489c04f8000804701440018531003a00440118f930d66487c1d88105013f014402380710276123c055855a8047000c02880111eae011c298813b0046061c0f084c30d224824029803703d2157c08281b925a616fc0aa402380063d5c0288011008e007403881570456026c0c0958b26f2085c3348107020a03e468d80db1dbe008cab981550d5e08048fc938115fa3c9a011c0032aee186c05b80230549019e0018f5700ce01be115821480cf014425f806709b1014e008805307b9019e0288531008e061c001801d00ce3d5c1358431079201bc2348691241211d490583f107be09743688f2c80df12fc80684dd01fa53dc1ff406780a240cc0148003003a025c135853100e2084434080670ace027c0378ed6813f00a410885670a62007491390fd0f9d01be94e90fc80cf07fc0284053873200da028c0530a1e000c7ab8531008e035c0288f1d00ce1bdc108406780063d5c298804701ae014478e84e280a7000c7ab8531008e035c11580530422026cb5686f680a7000c00e809704d64acc13d401d801a052200dc16300510066298804700063d5c11580d7030e130c03681b500e204ec2ab856502060484078859b0abe013c2ae839b0402006c25d85e7078e094c14882468007000c8ef8f01000601c49a9814f031a1432001c01d000603f408840038276011c06a801d01ee01bc04f815f02ae019c298814f00e2000c0fb81e90abe05541198019020606742804019808e01c411986bb0a1a01940a1821100321984014823f0ad2014c83f81408007007407b809f02be03542988047029e01c409d80030bce0f7429b83990736032407082590466106c2a58656800704ec02380d5003a03dc037813102be055c03380650a62053c03881430466000c0818503033a176c1cc8f5f0975000e35d850d005208fc10880190ad2014c09a86db0daa4f640f1815d00060e941598255019618740b64053834e014c37440f781aa14c40238187212a19d40a78067003a14342988047030e2a3c108856d093601c403d88590d761b8c42f8817103a09ea033c531008e053c81980290a1a019c0c3856b151e05e43e7406781aa093200ec0d5003a0404023853101ee061c126401d8002011c2f3853102760074780818703463d7c0f480670cc211ec0854067808e14c4033865c821712e402385e701aa14c4038813b0b620c0c22e94790e22038484a866d030e068c116855f1ebd00762f38071003a042c32e814d04023b7c083811d270a0eea0a6c1dd25b61aba085c0470a62019a00ec14f008e179c298813b03a60074aca853f0a6a042c32b806780ce068a085c53100e204ec94e8f8d0336106a00ec0d5008e179c0f485310c9a192c1ee839b003a019e7808186803b04ec0b88067003903562988047029e01c425583c507a2130c2868187032605340e9819701aa192c0b8848d20b6063a06ac53100e204ecaca86570a7e042c06a841b091e066e27c866f05fa0eea0cbc14f09861434038935f031b07d41048251031a08820a6c3c507a60f442618193245205320c9c029029e143411f824880e701cc01440bf99c202fc60c4177860200a20a3c26d028e10348eb80ae82db00a406e8e330522191482282cd09e1006600c82c2828f00640a3414b80320b120a0c019032d04ae00c860c81cb006418a40df803236da06ec0190b91031600c85a88143006405040af8032115204ac01906c9020e00c89a2807b00641904035828204fc1dd402d8486054c102401584d204340628e4e802313ac0068015244e1b3c016857d2b660044014848f0a9a0eaa00ac0110052020c1558019002a0f6c0528603010600b40f480350032180c6c6803d04f1020e00c84f7005a052c27a847f01ca0044014800d0c06025c108868108563b3a00ac019005a004401484f709ea00340a5801501ca11fc0418603012e0844340842b076e3a02041c0150a8600b40088029036e146200ac019005a004401484f509d6003400a8603012e020c0aa81b505c20a2421582110ace1a047624083803200440148603001a025c2a586ef04221a040c88ed70c623b6a01fc64f0041005600c800d005a180c01a8279002a011401ec14b01ba03e4186806d038500d627b816d082100b60088029005a00d42a182aa806b004428c8028805b00440ae401384221a041204011a0665bec008808301a90046b84870d09ee13ac0068011007e07a4009802d09ee13ac00684c30725004eb84801103d200fc04a84c307ae0e6c0f4870d001a090c286801308a6) (ReplayFast.packedGroup 6 0xe602d8d008053088c0a7808700020f3c2a483cd014a028c014803900da00840ce8459055d00e600080a5079e088c2a480a3079a001438f814f001a071c044860101de008401c814f00a213f4a3a804c8053088c00083cf0a92009c05280a3044600a4afa80b700ba5072014c56500da32a2006c00d029e00040b483ac802b00540144071828e00a2034c0ed0051019e311817c80c7188c04e40598c46112202ac24f0051014e045802880a30b44014404f875e00a2026c115005101261608028808f07040144045843200a2021c31f00510106311817e80731bac01440378bca00a201ac62326cd00ce31184e480635b34014402fa33600a2016c6230781009e2198028803f195401440198c9600a2009c58f0051002632b80288003006400080090bda13b400981532b96080a009c029001217b427684eb0a1a0134292852f04a215ac2b4816504221bbc36686170aa5000600280090bda469416a80270406000425f9221055d000600485ed004e081400c801302fe0002009c0090bda009c1028019000a05740bd8f63002605941158317005e53bc1494013800a009c00485ed0a660b2c102801905aa05740bd80291ec60e940c5839710d2004c78886f508061b3482a401384221acc2b382651b5a325467a8eb926f600cc0094019801217b42798405086640cc0d1802d0a1a01a400f8019068609f2013c0270012054c286815b0a5e149401881a3006a045c12280fe806b1e6c08440318012054c0ae800902a61434014823f02b209ac2f68525000a469416a80310252045c07e813707ca51bc0d64031805208fc86d4027801200142f682d50245002608880270012081c0144009800a0b2c04b80270052002459f840502ba09ec14180371fce569c108860701d643b2017c005074a0a440c5861d1d7a387c6d8402780122cfc219801f84f602bc02582828013002408f80350a7613fc1fb899125b60eec33195df04c5002659f80090aaa007c01381a323da08442b6850d0486086a013c18b004e057410d40278456000200fc55502ca10cc014856723da0842004c0090866009c00f8250804f00242198b3f0001007e0bf821a80132cfc00280090346179c7b182510caa3ef408b801f004e0832004c029031608f40178e47001208ac0ae402f80ee0002013c1b903760812009c07f00250066057827b021e4d6a00ac5e70029000e0018650802f015c1288637032100561ed80030409003e6d58de703063b1a005c65f02ed001e2fe80ae800b001c002815f0429001e003850d001600641218005001d002e002800b02c6003e0af80008017000c002815f02c20f1c22486530561001e001800502be05841424005800e000c00b800b000a00540c380190a46003c0004005800600140a28041002e001c0008539001f090c142850c800b0104002800b002e001c001817d1686062427585e1005a009a005c01700160114082400b802e001c00180150032002c0be936101ae00c4326824306aa13ac279852d016a0a7c0b980628017005400c80170222001c00183c9078a080c09f83a508a600bc007819d055e01f4000864d04861954286800900d2002a007c00f055e187c25c811d0e920374196402f88a6024408d82ae802f00ec0018007022203f4017852d01ae00548e38203045e119400c8043002e062a017c279053609aa00bc0fd0dfa00ec0ae806d035e0674229900d10d20abc01c866916a2005c01782528087000c01d80150032090c32a850d00f6016429e4027804e1432018c0d709d641b400a80030032090c286807b004f05d402140198006051401340158a5209fa005cbdb17ee30ac616802b01bd002664a8cf50172309a003c003000e051401380150006001c0a2852901ae062400480451f065454018826a800f002c0148015080a0c6c11b80070b7a14a42f780d7031201148548f83042219d400c40398a5a08bc06b86ab0019001e00380150b6a08dc0058029080a0c6c01c800d08624a0414882112332159c422920f0cea012201cc015072a035a01bc5fb0079001e02280150b6a08dc0058029080a0c6c003800d08624a04108856702ba0a448cc884506a6483a003c0030082080c0039397000601041018007002a13040c4845307660aba005c015098240cc2f2839501ae0624003800b061606c200ac003002a00a481991d70072009c2f080d7000a001c020803b006d00e600a80292066000c12186550a1a01a401c803b050900e606b81850a5a12f47f0810d01fa402a01bc0b7022d009e10281fd00824c3a00ec875015d00662b38477060d00563118097000600540a2826d0b86075429480d7008207ea00ac097002a10c413685c303aa14a411a80d6802b08dc311800306720f1c1e48203039202bc1a08405025617f402a80dd150211f41084013a55a0282008c26d285a02ba001c00300a2004400a8013003a019c00c8106803b3d5c1de83c507920f1c2988047003a01c401381e108d2026c14b4027827648240828023036a094c3348b510401008e0ce84ba8027000c7ab801500a200441e283c9078e14c402380710276008c12181a30b1e08040c382e1201a073c157859b01fa004a011c003002a019c37b88af00010056001801d012e09ac108868104820054001801d013e1aca00ac003003a014400883bd078a0f241e38531008e)) (q (ReplayFast.packedGroup 6 0x1b141354043802609ec008803d012e00bc3668f2d010612440214031802612c4383809727d200ba015c01304f6006c008803d0fda1fac7eb880f27065714041821124fe00aa013c01304f6435c40787eb0062009c057403180b6004a013c01304f6435c4088fd7002200f40628645004e0be4015c02b012d00a61158062804f004c13d801b0422571440987e710223c540178097012a00c428686c10052052c135846f029e049404140118026013413d804b015e0044322801b009203143988027012a099c363836125be08442488083098a1a749b28f2d01a21452013c013009a09ec02580af0022191400d80271ca621fc10888170da2013e796938301050046026827b00222072026c12d1f560126027812d0026013c38084e11fc2020c024886710e201343fe80af033e347c08140498026012404b404f84f6004c027809680c705c40028292805f09ec1088499008500b6294802d005e01aa008c80f1fca009a004d3f30011000600480010021001e0038008803b007400440618002019c004405f814e002202ec06300110166004800100b1016e16b800880af00040cc40558002082a029c0c7001101461c88008809f044c004404d88160022024c3630011011e8868008808b40fc00440358012000401a404387c20022019c009000200ca020cfa7001100eea9f8008807355240044037a8560022016c02d001100c672a8008805f0024000938a80574ad40044029a0720022013cfdf0011008e2e18008803f1074004401b8842002200cc4250011005e31e8008802b159c0044013800209b2007c63f0011003611e800880171d3425a806a801300041368009007a003c057800b02720252005c00104da003c057838d001a002c004803d025618148cf876d23b209ec0348073232e018435e850d00620842007c001001a002c00d826d026609ecb6a88130fae20447eb880f1fca125c004803d21de422c729809509020844024805310ca59fc04b400d800201c2005c001001200f4136800b015e04ac302919f101e003413d80e528be014c24c8210801b00041368009007a03a43f7887d00d20362005c001001200f4136813304f6002cb6a8497101e20444098fe51fae1f5c0068053012e407c04a908b09020124b3f8864801b04cc13d8009001a00f2005c13304f6002401e800b001b394c108400b826609ec322802f001a134c4078fe5001200f4029800b012e407c04a400d8c8a04cc13d80c5093212441088083044e03442fb400b8002191402980e7044e085c368886500763cb491183488013000413680c504520844005813300120464057800d0f0a1fb478a94db132a020a006c00b00e65922005c001018a08a4108807104da09ec24c84d310261f9c00580950d82003c0278043010619d4aa8928d127a0d9c0068002801f025c000800b012a0314114821104f61264136807109a6204c3f3950906ce206c3bb880f0fd6003c0d2878522f602bc04180451e0202a403280d3046e033a007c001001602540628229042209ec24c807109a6204c3f3950906ce003c00d804500aa02d425792f5001a000c3148dd4801f00040058095018a08a4108827b093209b403884d310261f9ca8483670d82203c3f587af025602bc8b38483001a000c314808d0559003611180f30341002e000826d00e20314114821104f61264269880f0fd60bec36c8081025602bc96091670be60cfc07d4009806e16d2001c1410421000600080190016005400482230006004c286800d04de000400c800b002a000c009800f082a02f412f400d801608c400c8001002a000c10192db0013002c000823100260022005c0130002003400b80c70015005e0008ef7063205ec006822b085600640098001074a002c83c8c8f1d8e000c0ec85631b5609dc704400d8002005c0068001002e004c7638019191e0e9400180c71b5605ec015851103de09dc3cb8e090ed2270405040178026000400b842b003e08ac06340218a9a083a00cc00100260064010823104b5008611e80570033000477b8019044614340f881e90026000413a80088033000414080c704560c62009c0190026007e0008319032212fc215824c803300640dd820700250066009850d047e010402b401384760004009801904f6007c2148417027a02ba009c02100261432010c23b01e6007c214827a803f00040c8400d847a3902000c00d0a1a0004009c23900ad000600081e9001a1434052801300420914011801f0a79008e00680c6804300340e64013800207a4006850d018e007c142400d801a04b400083cd09ba00360888013001a03f418c4013801a000404c8405020a019413d84d710361ddc4a3400d804200a40008223004e00341e680a5000a00e40e381bd2dde004c0118aef298e401201cc00103ba054c05283cf044615240518021005200341e680052dde00e40098297038a00041e7854901460414002949901ea1a440b58f5d268a0dac1dd4039adde09ac01c8023200a03d41d8946b1eba017c15e814b017e3892011c26b012e08443408022807309ac04b82110d0211b4011c6b3048100860008029079e088c2a4800d077e0f3405280a3000a01b40108459007203f4011846d25a6094c02387030ce207f4ac585dd021100e600080a3079e029401482230a9201b4010826b007207740d582230ec9) (q (ReplayFast.packedGroup 5 0x3a000c0130006004401e80010046452404b40018026004401e8003001a000400f86d9025a09ec030800921ae00e417d8555101e084443287eb11fa00d400e8bbb00f10006008803d00061b640028097000e002c2d5819f0001002e32280050002025a003c013000a025c13d90d7102220547eb8847002600bc13d8011007a000c36c80c505f6001c03c864500ba005400540078006001c7fd8864802b003c8c94005802200f48a4800380260254008803d002e2a0410886c1018a000c24d801500be020c25e8019012e006c16c84db000a52fa00dc12d002d006625e84530496008401240038026005c008803d0006025c2da91a90b7a067c01b80ae8007004c00b8011007a2a043898023000219140cf8019001a000c73e8e1d005a014c0b781bb02cd000e0378002802f004c008803d04f6006c01380170052025c01786cd009e004c13d8811102a211c7eb8011007a00bc36680071ff61bca003c0130aaa001c02240298026009c13d801b012a00c4019821109321b04ae288130fce00ec286803f0cea1b8c0208028807f004c04a827b004e00c401982110932006cae288130fce00ec2868011007a1c1c00b8323098a020caa8826b019a1ea407191fb0456016402a4033802200f43669687079500c60098017015e16f401b40298aaa00a200bc01304f6006c01f85f300860844ae28815108e00c42de800d002d00c600980c5012a004401e803f0c261854021821104f6126401780970036571440987e7008e00cc01882610251011e33a84c9243609aa019c01304f6006c02182112b8a204c3f38011007a00bc04b8707012a00fc30a8613018a1d0c02380832aa209ac2648345094e00ca023cf3b05e9010e008803d004e06549f4403f8062004401e8027010a4fa400980270062100c008803d095203140178025012d00ce013848e8063009c13d8011007a0314018800f801a02d405985f307ee00cc00786cd27d200fc22b807508c202c40b3400f8026006c108802f2b8a025c40a8057108e155400740338026207424b881500a2211c04b80470c8500c6008803d001a009c13d8095006201841fd84af27d2004c108802f0d8200e404b80410b7a19d406040318026025413d8011007a009c018804323d6084424c801b2b8a204c3f3803b0a1a1b0405a80b3018a012436986d7083e00cc11580290aaa02b473586e3087e17c433a8953020a09ac06680ef08a100ce00986d30dae107c8f582110932006cae288130fce00ec286811f025e095c33a83fb243600cc13540498026025413d84990036571440987e7007614344088f15004e0314247803f08a6556c0a880832aa2) (ReplayFast.packedGroup 1 0x2607cc13d80010006004401e80c505f650fc093802b0be602a496180af07f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35592 : (runProg 6 (evenMask 217) (s35592,get4 s35592 0) p35592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  intro h8 h16 h23 h29 h30 h32 h46 h64 h72 h76 h78 h79 h86 h87 h92 h93 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have good : Claims4 f s35592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1145 86),(R Z5375 u32 32),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R Z2047 u111 111),Z6801,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2804,(R Z7599 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1340,Z5697,Z1340,Z1340⟩,⟨(R u43 Z2222 43),(R Z7005 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2959,(R Z7757 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z4566 u32 32),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1654,Z5826,Z1654,Z1654⟩,⟨(R u113 Z2517 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z992,(R Z5122 u78 78),Z992,Z992⟩,⟨(R Z1884 u108 108),(R Z6458 u30 30),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2665,Z7429,Z2665,Z2665⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1162 23),Z5416,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2063,(R (R Z6862 u64 64) u128 128),Z2063,Z2063⟩,⟨(R Z2839 u87 87),(R Z7648 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4180 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1363,(R Z5758 u32 32),Z1363,Z1363⟩,⟨(R u45 Z2310 45),(R Z7054 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2986,(R Z7787 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z764 79),(R Z4582 u32 32),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1754,Z5867,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z7251 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3202⟩,⟨⟨Z1008,(R (R Z5150 u32 32) u78 78),Z1008,Z1008⟩,⟨(R u109 Z1936 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z7459 u30 30),Z2681,Z2681⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1238 86),Z5626,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2092,(R (R Z6916 u64 64) u128 128),Z2092,Z2092⟩,⟨(R Z2866 u64 64),(R (R Z7677 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4429 u32 32),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1412 u75 75),(R Z5774 u32 32),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2358 109),Z7101,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u43 Z3009 43),Z7833,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z6094,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2600,(R Z7308 u16 16),Z2600,Z2600⟩,Z3252⟩,⟨⟨Z1038,(R Z5168 u78 78),Z1038,Z1038⟩,⟨Z1975,(R (R Z6686 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2745,Z7506,Z2745,Z2745⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1305 u93 93),(R Z5666 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2177 u46 46),Z6966,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R Z2892 u128 128),Z7710,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z455 u75 75),Z4490,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u86 Z1556 86),Z5790,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R Z7136 u64 64) u92 92) u128 128),(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,Z3067⟩,⟨⟨(R u23 Z941 23),Z4724,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1853,Z6306,Z1853,Z1853⟩,⟨Z2639,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2639,Z2639⟩,Z3343⟩,⟨⟨(R u86 Z1129 86),(R Z5186 u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1995,Z6736,Z1995,Z1995⟩,⟨(R u86 Z2773 86),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1150 23),(R Z5379 u32 32),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2051,Z6815,Z2051,Z2051⟩,⟨Z2815,(R (R Z7622 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4149 u32 32) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1350,Z5701,Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2965,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z618,(R Z4570 u32 32),Z618,Z618⟩,⟨(R (R Z1674 u92 92) u128 128),Z5837,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2522,Z7196,Z2522,Z2522⟩,(R u109 Z3137 109)⟩,⟨⟨Z996,(R Z5126 u78 78),Z996,Z996⟩,⟨(R Z1889 u108 108),(R Z6494 u92 92),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2669,Z7438,Z2669,Z2669⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1166 23),Z5594,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2067 8),Z6878,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2844,(R Z7654 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z300,Z4268,Z300,Z300⟩,⟨Z1382,(R Z5762 u32 32),Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R Z4586 u32 32),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1016,(R (R Z5154 u32 32) u78 78),Z1016,Z1016⟩,⟨Z1947,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1947,Z1947⟩,⟨(R u49 Z2688 49),Z7476,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3543⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R (R Z1252 u72 72) u87 87),Z5642,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2099 u72 72),Z6934,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2872,Z7682,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z369 8),Z4440,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1428,(R Z5778 u32 32),Z1428,Z1428⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u43 Z3019 43),Z7837,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z906 u22 22),Z4675,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1802 43),(R Z6134 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2605 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z1042,(R Z5173 u78 78),Z1042,Z1042⟩,⟨Z1982,(R (R Z6710 u64 64) u128 128),Z1982,Z1982⟩,⟨(R Z2757 u22 22),(R (R Z7511 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3874,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1310,(R Z5670 u32 32),Z1310,Z1310⟩,⟨Z2201,Z6975,Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z478,Z4498,Z478,Z478⟩,⟨(R (R Z1568 u78 78) u93 93),Z5797,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3077 u64 64)⟩,⟨⟨Z960,(R Z5080 u78 78),Z960,Z960⟩,⟨Z1862,Z6338,Z1862,Z1862⟩,⟨Z2646,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3378⟩,⟨⟨(R u86 Z1133 86),(R Z5191 u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2018,Z6745,Z2018,Z2018⟩,⟨Z2777,Z7557,Z2777,Z2777⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1154 23),Z5407,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2055,Z6826,Z2055,Z2055⟩,⟨Z2821,(R (R Z7629 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),Z5705,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2243 43),Z7027,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R Z7772 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4574 u32 32),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5855,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7229 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1000,(R Z5132 u78 78),Z1000,Z1000⟩,⟨(R u45 Z1899 45),Z6526,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R Z7445 u92 92),Z2673,Z2673⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1170 23),(R Z5610 u32 32),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2077,Z6887,Z2077,Z2077⟩,⟨Z2852,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4290,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1397,(R Z5766 u32 32),Z1397,Z1397⟩,⟨(R u109 Z2323 109),(R (R Z7081 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z7804,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z822 76),Z4606,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1774,Z6034,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3211⟩,⟨⟨Z1022,(R Z5159 u78 78),Z1022,Z1022⟩,⟨Z1956,(R (R Z6626 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),Z5646,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6949 u92 92),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2879,(R (R Z7688 u30 30) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4458,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5782 u32 32),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R (R Z2456 u46 46) u64 64),Z7113,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u107 Z3035 107),Z7843,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u86 Z921 86),Z4684,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u107 Z1819 107),Z6174,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3321⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5178 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1986,Z6719,Z1986,Z1986⟩,⟨Z2762,(R (R Z7522 u30 30) u92 92),Z2762,Z2762⟩,Z3639⟩⟩,⟨⟨⟨Z177,Z3878,Z177,Z177⟩,⟨Z1317,Z5681,Z1317,Z1317⟩,⟨(R Z2205 u108 108),Z6979,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2937 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4556 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5807,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2509 113),Z7163,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z983 u87 87),(R Z5085 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1867,Z6369,Z1867,Z1867⟩,⟨Z2650,(R Z7401 u92 92),Z2650,Z2650⟩,Z3394⟩,⟨⟨(R u86 Z1137 86),Z5348,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2025,Z6781,Z2025,Z2025⟩,⟨Z2781,Z7572,Z2781,Z2781⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1158 23),Z5411,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u8 Z2059 8),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2835 u87 87),(R (R Z7642 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z247,(R Z4170 u78 78),Z247,Z247⟩,⟨Z1358,(R Z5754 u32 32),Z1358,Z1358⟩,⟨(R u43 Z2248 43),Z7032,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2982,(R Z7782 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z4578 u32 32),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5861,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7242,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z1004,(R Z5136 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1924 109),(R Z6546 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R Z7451 u92 92),Z2677,Z2677⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5614 u32 32),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R (R Z7672 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z354 8),Z4302,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5770 u32 32),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2327 109),Z7091,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2998,(R (R Z7826 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z6074,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1031,(R Z5163 u78 78),Z1031,Z1031⟩,⟨(R Z1967 u46 46),(R (R Z6650 u64 64) u128 128),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2726 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1290,Z5652,Z1290,Z1290⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6954,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7699 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4475 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5786 u32 32),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z7119 u30 30),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨(R u107 Z3044 107),(R (R Z7850 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u86 Z927 86),Z4692,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1833,Z6222,Z1833,Z1833⟩,⟨Z2634,(R (R Z7357 u16 16) u92 92),Z2634,Z2634⟩,Z3326⟩,⟨⟨(R u86 Z1125 86),(R Z5182 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1991,Z6728,Z1991,Z1991⟩,⟨(R u86 Z2769 86),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3656⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3882,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1327,Z5689,Z1327,Z1327⟩,⟨(R u43 Z2213 43),(R Z6997 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),(R Z4560 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u79 Z1608 79),Z5819,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2513 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3105⟩,⟨⟨(R Z988 u87 87),(R (R Z5117 u32 32) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(R (R Z6398 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2661,(R Z7414 u30 30),Z2661,Z2661⟩,Z3412⟩,⟨⟨(R u86 Z1141 86),Z5359,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2041,Z6793,Z2041,Z2041⟩,⟨Z2795,(R (R Z7587 u64 64) u128 128),Z2795,Z2795⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1146 86),(R Z5376 u32 32),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z2048 u111 111),Z6803,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u23 Z2806 23),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4140 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z5698,Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R Z4567 u32 32),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z7191,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z993,(R Z5123 u78 78),Z993,Z993⟩,⟨(R Z1885 u108 108),Z6462,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2666,(R (R Z7433 u64 64) u128 128),Z2666,Z2666⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1163 23),(R Z5588 u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u8 Z2064 8),(R (R Z6873 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2840,(R Z7649 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u86 Z283 86),(R Z4182 u78 78),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1365,(R Z5759 u32 32),Z1365,Z1365⟩,⟨(R u45 Z2311 45),(R Z7055 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2987,(R Z7788 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R Z4583 u32 32),(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1756,Z5868,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7255 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3203⟩,⟨⟨Z1009,(R (R Z5151 u32 32) u78 78),Z1009,Z1009⟩,⟨Z1939,(R Z6578 u30 30),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1240 86),Z5630,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2096,(R Z6918 u16 16),Z2096,Z2096⟩,⟨Z2867,Z7678,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z363 8),(R Z4430 u32 32),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1415,(R Z5775 u32 32),Z1415,Z1415⟩,⟨(R u109 Z2360 109),Z7102,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u43 Z3011 43),Z7834,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z883,Z4672,Z883,Z883⟩,⟨(R u43 Z1792 43),Z6102,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3255⟩,⟨⟨(R Z1039 u92 92),(R Z5170 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1976,Z6694,Z1976,Z1976⟩,⟨Z2748,Z7507,Z2748,Z2748⟩,Z3595⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3866,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1306 u93 93),(R Z5667 u32 32),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2178 u46 46),Z6968,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2893,(R (R Z7722 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨Z1558,Z5791,Z1558,Z1558⟩,⟨(R u49 Z2490 49),(R Z7137 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3073 u64 64)⟩,⟨⟨Z945,(R Z5075 u78 78),Z945,Z945⟩,⟨Z1856,(R Z6310 u92 92),Z1856,Z1856⟩,⟨Z2640,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2640,Z2640⟩,Z3347⟩,⟨⟨(R u86 Z1130 86),(R Z5188 u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1996,(R Z6739 u30 30),Z1996,Z1996⟩,⟨Z2774,(R (R Z7545 u64 64) u128 128),Z2774,Z2774⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1151 23),(R Z5380 u32 32),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2052,(R Z6820 u30 30),Z2052,Z2052⟩,⟨Z2816,Z7623,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4150 u32 32) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1351,Z5702,Z1351,Z1351⟩,⟨(R u107 Z2233 107),Z7024,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2968,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4571 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5843,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z7200,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u109 Z3139 109)⟩,⟨⟨Z997,(R (R Z5128 u32 32) u78 78),Z997,Z997⟩,⟨Z1890,Z6506,Z1890,Z1890⟩,⟨Z2670,Z7442,Z2670,Z2670⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1167 23),Z5597,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u8 Z2068 8),(R (R Z6880 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2846,(R Z7655 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z304 8),(R Z4274 u32 32),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1383,(R Z5763 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z7070,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R Z4587 u32 32),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1771,(R Z5990 u92 92),Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1018,(R (R Z5155 u32 32) u78 78),Z1018,Z1018⟩,⟨Z1949,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3560⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z1254,Z5643,Z1254,Z1254⟩,⟨(R Z2100 u72 72),Z6940,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,(R (R Z7684 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z372 8),Z4444,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5779 u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7109 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u107 Z3028 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z907,Z4676,Z907,Z907⟩,⟨(R u43 Z1804 43),Z6138,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2612 113),(R Z7320 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z5174 u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1983,Z6713,Z1983,Z1983⟩,⟨(R Z2758 u22 22),(R Z7512 u92 92),(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1311,(R Z5671 u32 32),Z1311,Z1311⟩,⟨(R Z2202 u108 108),Z6976,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4500,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1572,Z5798,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3078 u64 64)⟩,⟨⟨Z970,(R Z5082 u78 78),Z970,Z970⟩,⟨Z1863,Z6342,Z1863,Z1863⟩,⟨Z2647,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3380⟩,⟨⟨(R u86 Z1134 86),(R Z5192 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2020,(R (R Z6747 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u86 Z2778 86),Z7558,(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1155 23),Z5408,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u8 Z2056 8),(R (R Z6828 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2827,(R (R Z7631 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),Z5706,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2244 43),Z7028,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z4575 u32 32),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5856,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3158⟩,⟨⟨Z1001,(R Z5133 u78 78),Z1001,Z1001⟩,⟨(R u45 Z1904 45),(R (R Z6530 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2674,(R Z7446 u92 92),Z2674,Z2674⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1172 23),(R Z5611 u32 32),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2078,Z6888,Z2078,Z2078⟩,⟨Z2853,Z7664,Z2853,Z2853⟩⟩,⟨⟨(R u79 Z341 79),Z4292,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,(R Z5767 u32 32),Z1399,Z1399⟩,⟨(R u109 Z2324 109),Z7083,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,(R (R Z7807 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z6037 u16 16),Z1775,Z1775⟩,⟨Z2574,(R (R Z7291 u64 64) u128 128),Z2574,Z2574⟩,(R Z3232 u64 64)⟩,⟨⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨Z1959,Z6630,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1278,Z5649,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6950 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,(R Z7691 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4460,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5783 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z7114,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u107 Z3037 107),(R (R Z7845 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u86 Z922 86),Z4686,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u107 Z1827 107),Z6206,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3322⟩,⟨⟨(R u86 Z1122 86),(R Z5179 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1987,(R Z6722 u30 30),Z1987,Z1987⟩,⟨Z2763,(R Z7523 u92 92),Z2763,Z2763⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3879,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1321,Z5683,Z1321,Z1321⟩,⟨Z2206,(R (R Z6981 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2942,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z499 76),(R Z4557 u32 32),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u23 Z1590 23),Z5815,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2510 113),Z7164,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z984 u87 87),(R Z5086 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1869,Z6370,Z1869,Z1869⟩,⟨Z2651,(R Z7402 u30 30),Z2651,Z2651⟩,Z3395⟩,⟨⟨(R u86 Z1138 86),Z5349,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2028,(R Z6783 u92 92),Z2028,Z2028⟩,⟨Z2787,Z7573,Z2787,Z2787⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1159 23),Z5412,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2060,(R Z6850 u30 30),Z2060,Z2060⟩,⟨(R Z2836 u87 87),(R (R Z7643 u30 30) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4172 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1359 u92 92),(R Z5755 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,(R Z7783 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z752 79),(R Z4579 u32 32),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1731,Z5862,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z7246,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3189⟩,⟨⟨Z1005,(R Z5137 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1925 109),(R Z6550 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1208 23),(R Z5615 u32 32),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2086,Z6897,Z2086,Z2086⟩,⟨Z2863,Z7673,Z2863,Z2863⟩⟩,⟨⟨(R u8 Z356 8),Z4304,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5771 u32 32),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7092,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z2999,(R (R Z7829 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z6078,Z1781,Z1781⟩,⟨(R u49 Z2586 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3237⟩,⟨⟨Z1034,(R Z5164 u78 78),Z1034,Z1034⟩,⟨(R Z1969 u46 46),Z6658,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2731,(R Z7502 u92 92),Z2731,Z2731⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u93 93),(R Z5663 u32 32),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2155,Z6956,Z2155,Z2155⟩,⟨Z2889,(R Z7702 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z437 65),(R Z4476 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5787 u32 32),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7125,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨(R u107 Z3045 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u86 Z928 86),Z4704,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1837,(R (R Z6230 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2635,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2635,Z2635⟩,Z3327⟩,⟨⟨(R u86 Z1126 86),(R Z5183 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1992,(R (R Z6730 u64 64) u128 128),Z1992,Z1992⟩,⟨(R u86 Z2770 86),(R Z7531 u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z3658⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3883,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1330 u30 30),Z5693,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2214 43),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2952,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z532 43),(R Z4562 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u79 Z1617 79),Z5823,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2514 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u45 Z3108 45)⟩,⟨⟨Z989,(R Z5118 u78 78),Z989,Z989⟩,⟨Z1876,(R (R Z6446 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2662,(R (R Z7422 u64 64) u128 128),Z2662,Z2662⟩,Z3415⟩,⟨⟨(R u86 Z1142 86),Z5360,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R Z2043 u111 111),Z6794,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u23 Z2796 23),(R (R Z7588 u30 30) u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1147 86),(R Z5377 u32 32),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2049,(R (R Z6805 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u23 Z2807 23),(R (R Z7611 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4142 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1342,Z5699,Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z7010,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2962,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z4568 u32 32),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z1672 u92 92),Z5828,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2519 113),(R Z7192 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z994,(R Z5124 u78 78),Z994,Z994⟩,⟨(R Z1887 u108 108),Z6470,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2667,(R Z7434 u92 92),Z2667,Z2667⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1164 23),Z5590,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2065 8),Z6875,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2841,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u86 Z292 86),(R Z4184 u78 78),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1371,(R Z5760 u32 32),Z1371,Z1371⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7056 u16 16),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z2988,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R Z4584 u32 32),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,⟨Z1768,Z5872,Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1014,(R (R Z5152 u32 32) u78 78),Z1014,Z1014⟩,⟨Z1943,(R Z6590 u30 30),Z1943,Z1943⟩,⟨(R u49 Z2686 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1242 86),Z5631,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R Z2097 u72 72),(R Z6925 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,Z7679,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z365 8),(R Z4431 u32 32),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1417,(R Z5776 u32 32),Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z7103,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u43 Z3016 43),Z7835,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z904 u22 22),Z4673,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1793 43),Z6110,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),(R Z7315 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z1040 u92 92),(R Z5171 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1980,(R (R Z6698 u64 64) u128 128),Z1980,Z1980⟩,⟨Z2755,Z7508,Z2755,Z2755⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1307,(R Z5668 u32 32),Z1307,Z1307⟩,⟨Z2198,(R (R Z6970 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u49 Z2902 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4494,Z466,Z466⟩,⟨(R u86 Z1560 86),Z5792,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u49 Z2491 49),(R Z7139 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u23 Z953 23),(R Z5076 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1858,Z6326,Z1858,Z1858⟩,⟨Z2642,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2642,Z2642⟩,Z3357⟩,⟨⟨(R u86 Z1131 86),(R Z5189 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2006,Z6743,Z2006,Z2006⟩,⟨(R u86 Z2775 86),(R (R Z7551 u64 64) u128 128),(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1152 23),(R Z5381 u32 32),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u8 Z2053 8),Z6824,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,Z7624,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4151 u32 32) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z5703,Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z7025,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2970,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4572 u32 32),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5853,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u109 Z3143 109)⟩,⟨⟨Z998,(R Z5129 u78 78),Z998,Z998⟩,⟨(R u45 Z1892 45),Z6510,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R (R Z7443 u64 64) u128 128),Z2671,Z2671⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1168 23),(R Z5608 u32 32),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u8 Z2069 8),(R (R Z6882 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2847,(R Z7657 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4276 u32 32),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1385,(R Z5764 u32 32),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z7073 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2992,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R Z4588 u32 32),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1772,Z6010,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3209⟩,⟨⟨Z1019,(R (R Z5156 u32 32) u78 78),Z1019,Z1019⟩,⟨Z1953,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z5644,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2101 u72 72),(R (R Z6945 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2876,(R (R Z7686 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4450,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5780 u32 32),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7111,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u107 Z3031 107),(R (R Z7841 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z908 u22 22),Z4678,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1815 107),Z6158,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z5176 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1984,Z6717,Z1984,Z1984⟩,⟨(R Z2759 u22 22),(R Z7513 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3876,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1315,Z5675,Z1315,Z1315⟩,⟨(R Z2203 u108 108),Z6977,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u113 Z2930 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4553 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5802,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2507 113),Z7160,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3080⟩,⟨⟨Z971,(R Z5083 u78 78),Z971,Z971⟩,⟨Z1864,(R (R Z6346 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2648,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3392⟩,⟨⟨(R u86 Z1135 86),(R Z5342 u32 32),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2021,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2021,Z2021⟩,⟨(R u86 Z2779 86),Z7561,(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1156 23),Z5409,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2057,(R (R Z6839 u30 30) u92 92),Z2057,Z2057⟩,⟨Z2830,(R (R Z7632 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z239 65),(R Z4166 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),Z5707,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2245 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7776 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z4576 u32 32),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5857,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7238 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z1002,(R Z5134 u78 78),Z1002,Z1002⟩,⟨Z1913,(R (R Z6534 u30 30) u92 92),Z1913,Z1913⟩,⟨Z2675,(R Z7447 u92 92),Z2675,Z2675⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1173 23),(R Z5612 u32 32),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2080,Z6889,Z2080,Z2080⟩,⟨Z2856,(R (R Z7666 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u79 Z344 79),Z4294,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R Z5768 u32 32),Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R Z7086 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,(R (R Z7816 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4626,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z6054,Z1778,Z1778⟩,⟨Z2575,(R (R Z7292 u64 64) u128 128),Z2575,Z2575⟩,(R Z3234 u64 64)⟩,⟨⟨Z1027,(R Z5161 u78 78),Z1027,Z1027⟩,⟨Z1962,Z6638,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z7489,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3579⟩⟩,⟨⟨⟨Z113,Z3858,Z113,Z113⟩,⟨Z1283,Z5650,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6951,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,(R Z7695 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4473 u32 32),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5784 u32 32),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7115,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u107 Z3041 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z923,Z4688,Z923,Z923⟩,⟨(R u107 Z1828 107),Z6214,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3323⟩,⟨⟨(R u86 Z1123 86),(R Z5180 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1988,Z6726,Z1988,Z1988⟩,⟨(R u86 Z2764 86),(R Z7525 u92 92),(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z3653⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3880,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1322,Z5685,Z1322,Z1322⟩,⟨(R u43 Z2210 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7742 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z500 76),(R Z4558 u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u79 Z1604 79),Z5817,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2511 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z985 u87 87),(R Z5087 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1870,Z6378,Z1870,Z1870⟩,⟨Z2659,Z7406,Z2659,Z2659⟩,Z3397⟩,⟨⟨(R u86 Z1139 86),(R Z5353 u32 32),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2029,Z6788,Z2029,Z2029⟩,⟨Z2792,(R (R Z7577 u64 64) u128 128),Z2792,Z2792⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1160 23),Z5413,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2061,(R Z6851 u30 30),Z2061,Z2061⟩,⟨(R Z2837 u87 87),(R Z7646 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4176 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1360,(R Z5756 u32 32),Z1360,Z1360⟩,⟨(R u45 Z2307 45),(R (R Z7035 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2984,(R Z7784 u30 30),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z753 79),(R Z4580 u32 32),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1742,Z5864,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3191⟩,⟨⟨Z1006,(R (R Z5148 u32 32) u78 78),Z1006,Z1006⟩,⟨(R u109 Z1930 109),(R Z6554 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,(R Z7456 u30 30),Z2679,Z2679⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5616 u32 32),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2087,Z6898,Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z7674,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z357 8),Z4422,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5772 u32 32),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3005 43),(R (R Z7831 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4660,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z6086,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7302 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3248⟩,⟨⟨(R Z1036 u92 92),(R Z5165 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1970,(R (R Z6670 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2734,(R Z7503 u30 30),Z2734,Z2734⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1302 u93 93),(R Z5664 u32 32),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,(R (R Z6958 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2890 u128 128),(R Z7703 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5788 u32 32),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R Z7128 u30 30) u92 92),(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,Z3047⟩,⟨⟨Z933,Z4710,Z933,Z933⟩,⟨Z1849,(R Z6238 u16 16),Z1849,Z1849⟩,⟨Z2636,(R (R Z7368 u16 16) u30 30),Z2636,Z2636⟩,Z3328⟩,⟨⟨(R u86 Z1127 86),(R Z5184 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1993,Z6734,Z1993,Z1993⟩,⟨Z2771,(R Z7534 u30 30),Z2771,Z2771⟩,Z3661⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1338,Z5694,Z1338,Z1338⟩,⟨(R u43 Z2216 43),(R Z7003 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,(R Z7755 u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u76 Z602 76),(R Z4564 u32 32),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5824,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u45 Z3113 45)⟩,⟨⟨Z990,(R Z5119 u78 78),Z990,Z990⟩,⟨Z1879,Z6450,Z1879,Z1879⟩,⟨Z2663,(R Z7424 u92 92),Z2663,Z2663⟩,Z3417⟩,⟨⟨(R u86 Z1143 86),(R Z5373 u32 32),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R Z2044 u111 111),(R Z6796 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u23 Z2797 23),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1149 23),(R Z5378 u32 32),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2050,Z6806,Z2050,Z2050⟩,⟨Z2808,(R (R Z7617 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z221 65),(R Z4144 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5700,Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R Z7763 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z4569 u32 32),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5835,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7193 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 Z3134 109)⟩,⟨⟨Z995,(R Z5125 u78 78),Z995,Z995⟩,⟨(R Z1888 u108 108),(R (R Z6490 u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2668,(R Z7435 u30 30),Z2668,Z2668⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1165 23),Z5593,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2066,(R (R Z6877 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2843,(R Z7653 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4188 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1381,(R Z5761 u32 32),Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z7065 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R Z7791 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z4585 u32 32),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨Z1769,Z5958,Z1769,Z1769⟩,⟨(R u113 Z2553 113),(R Z7263 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1015,(R (R Z5153 u32 32) u78 78),Z1015,Z1015⟩,⟨Z1946,(R Z6594 u30 30),Z1946,Z1946⟩,⟨(R u49 Z2687 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,Z5638,Z1245,Z1245⟩,⟨(R Z2098 u72 72),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,(R (R Z7681 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z366 8),(R Z4432 u32 32),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1422,(R Z5777 u32 32),Z1422,Z1422⟩,⟨(R u109 Z2363 109),Z7104,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u43 Z3018 43),(R (R Z7836 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z905 u22 22),Z4674,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1801 43),Z6114,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z7317 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z1041 u92 92),(R Z5172 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1981,(R (R Z6706 u64 64) u128 128),Z1981,Z1981⟩,⟨(R Z2756 u22 22),Z7509,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3873,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1309,(R Z5669 u32 32),Z1309,Z1309⟩,⟨Z2200,(R Z6973 u30 30),Z2200,Z2200⟩,⟨(R u113 Z2921 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,Z4496,Z477,Z477⟩,⟨(R u86 Z1563 86),Z5795,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u49 Z2495 49),(R Z7142 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u23 Z954 23),(R (R Z5078 u32 32) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1859,Z6330,Z1859,Z1859⟩,⟨Z2645,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3375⟩,⟨⟨(R u86 Z1132 86),(R Z5190 u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2017,Z6744,Z2017,Z2017⟩,⟨(R u86 Z2776 86),(R (R Z7556 u64 64) u128 128),(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1153 23),Z5403,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2054,Z6825,Z2054,Z2054⟩,⟨Z2819,Z7627,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4152 u32 32) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1353,Z5704,Z1353,Z1353⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),(R (R Z7026 u64 64) u128 128),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111)⟩,⟨Z2973,(R Z7770 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4573 u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5854,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u109 Z3145 109)⟩,⟨⟨Z999,(R Z5130 u78 78),Z999,Z999⟩,⟨(R u45 Z1898 45),Z6518,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2672,(R (R Z7444 u30 30) u92 92),Z2672,Z2672⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1169 23),(R Z5609 u32 32),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2076,(R (R Z6883 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2850,(R Z7658 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z307 8),Z4288,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1386,(R Z5765 u32 32),Z1386,Z1386⟩,⟨(R u109 Z2322 109),Z7079,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R (R Z7802 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u79 Z813 79),Z4589,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1773,Z6018,Z1773,Z1773⟩,⟨(R u113 Z2557 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1021,(R Z5157 u78 78),Z1021,Z1021⟩,⟨Z1955,Z6618,Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),Z5645,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6947,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R (R Z7687 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z376 8),Z4452,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z5781 u32 32),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨Z2435,Z7112,Z2435,Z2435⟩,⟨(R u107 Z3033 107),(R (R Z7842 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u86 Z920 86),Z4680,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u107 Z1818 107),(R (R Z6166 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7340 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3317⟩,⟨⟨(R u86 Z1078 86),(R Z5177 u78 78),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1985,Z6718,Z1985,Z1985⟩,⟨(R Z2760 u22 22),(R (R Z7521 u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3877,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1316,Z5676,Z1316,Z1316⟩,⟨(R Z2204 u108 108),Z6978,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4554 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1585 29),Z5806,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2508 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z972,(R Z5084 u78 78),Z972,Z972⟩,⟨Z1866,Z6354,Z1866,Z1866⟩,⟨Z2649,Z7399,Z2649,Z2649⟩,Z3393⟩,⟨⟨(R u86 Z1136 86),Z5347,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2022,Z6779,Z2022,Z2022⟩,⟨(R u86 Z2780 86),(R (R Z7563 u64 64) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1157 23),Z5410,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u8 Z2058 8),(R Z6843 u92 92),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2834,(R Z7634 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z244,(R Z4168 u78 78),Z244,Z244⟩,⟨(R Z1357 u92 92),(R Z5753 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2247 43),Z7031,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4577 u32 32),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5859,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7239 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z1003,(R Z5135 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1918 109),(R Z6542 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,(R Z7448 u92 92),Z2676,Z2676⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R Z5613 u32 32),Z1201,Z1201⟩,⟨Z2081,Z6895,Z2081,Z2081⟩,⟨Z2859,Z7668,Z2859,Z2859⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4296,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1404,(R Z5769 u32 32),Z1404,Z1404⟩,⟨(R u109 Z2326 109),Z7090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,(R (R Z7822 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4628,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z6058,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z7293 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1028,(R Z5162 u78 78),Z1028,Z1028⟩,⟨(R Z1965 u46 46),Z6646,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2725 113),(R Z7492 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1284,Z5651,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6953,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2887 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4474 u32 32),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5785 u32 32),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7117 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u107 Z3042 107),(R (R Z7848 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u86 Z926 86),Z4690,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u107 Z1830 107),Z6218,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2633,Z2633⟩,Z3325⟩,⟨⟨(R u86 Z1124 86),(R Z5181 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1990,Z6727,Z1990,Z1990⟩,⟨Z2768,(R Z7526 u92 92),Z2768,Z2768⟩,Z3654⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1323,Z5686,Z1323,Z1323⟩,⟨(R u43 Z2212 43),(R (R Z6992 u30 30) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2947,(R Z7743 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u76 Z501 76),(R Z4559 u32 32),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1605,Z5818,Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z7167,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z986,(R Z5115 u78 78),Z986,Z986⟩,⟨Z1873,(R (R Z6397 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2660,(R (R Z7410 u64 64) u128 128),Z2660,Z2660⟩,Z3399⟩,⟨⟨(R u86 Z1140 86),Z5358,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2032,(R (R Z6792 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u23 Z2794 23),(R Z7579 u30 30),(R u23 Z2794 23),(R u23 Z2794 23)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1161 23),Z5414,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2062 8),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2838 u87 87),(R Z7647 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4178 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1362,(R Z5757 u32 32),Z1362,Z1362⟩,⟨(R u45 Z2309 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2985,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u79 Z758 79),(R Z4581 u32 32),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1745,Z5866,Z1745,Z1745⟩,⟨(R u113 Z2549 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3193⟩,⟨⟨Z1007,(R (R Z5149 u32 32) u78 78),Z1007,Z1007⟩,⟨(R u109 Z1931 109),(R Z6562 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,(R Z7458 u30 30),Z2680,Z2680⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1220 8),Z5620,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2089,(R (R Z6900 u64 64) u128 128),Z2089,Z2089⟩,⟨(R Z2865 u64 64),Z7675,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z359 8),Z4424,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5773 u32 32),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2357 109),(R Z7098 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u43 Z3007 43),(R (R Z7832 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4664,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z6089,Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3250⟩,⟨⟨(R Z1037 u92 92),(R Z5166 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1973,Z6678,Z1973,Z1973⟩,⟨Z2736,Z7504,Z2736,Z2736⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z5665 u32 32),Z1304,Z1304⟩,⟨(R Z2176 u46 46),Z6965,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2891 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4488,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1492 29),Z5789,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7134 u92 92),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3052⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨Z1850,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1850,Z1850⟩,⟨Z2637,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2637,Z2637⟩,Z3337⟩,⟨⟨(R u86 Z1128 86),(R Z5185 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1994,Z6735,Z1994,Z1994⟩,⟨Z2772,(R Z7536 u30 30),Z2772,Z2772⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1339,Z5695,Z1339,Z1339⟩,⟨(R u43 Z2218 43),(R Z7004 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2958,(R Z7756 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z4565 u32 32),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z1653,Z5825,Z1653,Z1653⟩,⟨(R u113 Z2516 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z991,(R Z5121 u78 78),Z991,Z991⟩,⟨Z1882,(R Z6454 u92 92),Z1882,Z1882⟩,⟨Z2664,(R Z7425 u30 30),Z2664,Z2664⟩,Z3418⟩,⟨⟨(R u86 Z1144 86),(R Z5374 u32 32),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R Z2046 u111 111),(R Z6797 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u23 Z2802 23),(R Z7597 u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35592 ok35592)
