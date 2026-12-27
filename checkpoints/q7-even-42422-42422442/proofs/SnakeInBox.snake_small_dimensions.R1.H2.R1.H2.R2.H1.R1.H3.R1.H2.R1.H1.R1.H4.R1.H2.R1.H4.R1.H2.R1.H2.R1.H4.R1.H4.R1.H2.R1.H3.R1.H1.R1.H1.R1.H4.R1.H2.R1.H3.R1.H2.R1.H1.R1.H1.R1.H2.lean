import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 122606553661476) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 129753378816036) (lf 13490512007) (lf 13490512007)) (lf 15906726059)) (node (node (lf 13624270987) (lf 7527136352371890192400) (lf 13624270987) (lf 13624270987)) (node (lf 7449600039) (lf 87970057420808) (lf 7449600039) (lf 7449600039)) (node (lf 131405532684431) (lf 855785089639366712) (lf 131405532684431) (lf 131405532684431)) (lf 1135041812513980628)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 11437233557518980268054) (lf 1062926485121531916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5973286937) (lf 3277077)) (node (node (lf 12550660251) (lf 7822320301741961707564) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 10738630676) (lf 35738356244535) (lf 35738356244535)) (lf 1925349) (lf 3375457))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213000) (lf 950363985986175012) (lf 127555698213000) (lf 127555698213000)) (node (lf 99135754527527676485877768) (lf 8560172046994641551398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104127639757)) (node (node (lf 112161729912970) (lf 113259898847256) (lf 112161729912970) (lf 112161729912970)) (node (lf 92487031319405306755432466) (lf 765686708812726280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396576851988690042896) (lf 15838576720) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389615675)) (node (node (lf 116560313385109) (lf 116560447045686) (lf 116560313385109) (lf 116560313385109)) (node (lf 135802505322663) (lf 1071933684510752780) (lf 135802505322663) (lf 135802505322663)) (lf 1007691) (lf 3227943)) (node (node (lf 105014166282383) (lf 9298023804341949300790) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309023) (lf 765702107344224292) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3244397))) (node (node (node (lf 10134610055) (lf 1008911880586788928) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416811) (lf 14161477688) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 1044928579018293290) (lf 15772278987) (lf 15772278987)) (lf 16040943823)) (node (node (lf 927820697673220230) (lf 9297969744653746339864) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 855758701360300040) (lf 1482805) (lf 1482805)) (lf 8117540287063797563540) (lf 16980599021)) (node (node (lf 1253401) (lf 112163608428616) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 738668409583337486) (lf 4362543129) (lf 4362543129)) (lf 1663131) (lf 3359035)) (node (node (lf 123705863905425) (lf 1004393985495842824) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047669808) (lf 107762877497392) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9003074085041038983332) (lf 3391869))) (node (node (node (lf 110510650499207) (lf 100065222246416) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 1071972722542493758) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 1044942872669356080) (lf 130306960629901) (lf 130306960629901)) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 102265185058846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 738678309214519308) (lf 134702322573477) (lf 134702322573477)) (lf 1827015) (lf 3252619)) (node (node (lf 119307280490633) (lf 6862963501421172195358) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751532957909018) (lf 8781478919489890746382) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1135030266232471756) (lf 3391821)) (node (node (lf 10773132750418740527108) (lf 1071979316256817164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 15973220462) (lf 46734412161093) (lf 46734412161093)) (lf 7047274569) (lf 13087473688)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 1728672) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 1044925280483409956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846250155)) (node (node (lf 1155085) (lf 9298077826646756917264) (lf 1155085) (lf 1155085)) (node (lf 11142328850567661961230) (lf 1098966279136378888) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1071978770998018190) (lf 1098979471933440056) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 828739302619283468) (lf 101717107957911) (lf 101717107957911)) (lf 14564368537) (lf 3490073)) (node (node (lf 1302559) (lf 7822239241346715402292) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9932505108) (lf 4362592311) (lf 4362592311)) (lf 1925351) (lf 3490145))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 122606686961702) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 101166478721066) (lf 128106595131529) (lf 128106595131529)) (lf 15906676909)) (node (node (lf 43432789811215) (lf 6641539518842936737816) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 9127198728) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990867) (lf 130857453863016) (lf 1990867) (lf 1990867)) (lf 16980599019)) (node (node (lf 3691241495) (lf 109963645616186) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 738678309348737038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827037) (lf 3309873)) (node (node (lf 8191075032088930599054) (lf 9298113878533520130106) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 1062939682751217700) (lf 106115691405495) (lf 106115691405495)) (lf 7852564517) (lf 3309941))) (node (node (node (lf 13356032135) (lf 927851487487967304) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 14161576004) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 855785088431358000) (lf 59928820162629) (lf 59928820162629)) (lf 1958125)) (node (node (lf 1187857) (lf 9297978751853001097240) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 8560172030501967134728) (lf 29140480991253) (lf 29140480991253)) (lf 729159) (lf 16980484317)) (node (node (lf 10330573011789929414664) (lf 138551887888456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107974297) (lf 93468018163726) (lf 101717107974297) (lf 101717107974297)) (lf 6510321749) (lf 3408193)) (node (node (lf 1008894837821472912) (lf 950363984107126792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1441187619047669808) (lf 130852622024752) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047274535) (lf 3359103))) (node (node (node (lf 10268844169) (lf 112159850332176) (lf 10268844169) (lf 10268844169)) (node (lf 3288686607) (lf 1099008066416705644) (lf 3288686607) (lf 3288686607)) (node (lf 1062970472097464460) (lf 104465550524466) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8389566517)) (node (node (lf 88520417992841) (lf 113260301500446) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702591025301) (lf 87970326118412) (lf 134702591025301) (lf 134702591025301)) (lf 1630359) (lf 3178761)) (node (node (lf 6789122479188201341064) (lf 7084387480700872769566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610995) (lf 127552879132686) (lf 138001528610995) (lf 138001528610995)) (lf 1843297) (lf 3539279)) (node (node (lf 88255274414894044026257412) (lf 1004396184921784334) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 129753110380624) (lf 125907840344261) (lf 125907840344261)) (lf 1908967) (lf 878307490654584856)))) (node (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 15637733513) (lf 10738098256) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 855775192826642470) (lf 57729796874311) (lf 57729796874311)) (lf 68726792478797)) (node (node (lf 9887797121270329483268) (lf 86871619387416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288702993) (lf 91268592222216) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 129755123646526) (lf 44535523155985) (lf 44535523155985)) (lf 135805928259766)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 127552744914956) (lf 135802505339063) (lf 135802505339063)) (lf 1008925627771322520) (lf 3490079)) (node (node (lf 1288063580369010702) (lf 7822284277342989189172) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 532543) (lf 101165002326036) (lf 532543) (lf 532543)) (lf 1990891) (lf 3195235))) (node (node (node (lf 1006706695) (lf 819754099167117364) (lf 1006706695) (lf 1006706695)) (node (lf 837764100167843978) (lf 14966669354) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1044953874296258696) (lf 127554758180906) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127590605)) (node (node (lf 113809185431691) (lf 9297933715856727310360) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213631667) (lf 101164197019656) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 8560172060188781084734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135045111048913082)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 87970460336142) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 8265042170506912530496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144299327646) (lf 855775199403425830) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638241477) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 1135019269370642508) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119232770189) (lf 15839518828) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 13153894448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679219)) (node (node (lf 26939175854089) (lf 7822284261949826400280) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 639588116121894924) (lf 64325255864357) (lf 64325255864357)) (lf 1777875) (lf 210014909087806)) (node (node (lf 10330573028832560971784) (lf 138552156323916) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526453) (lf 9529851918) (lf 12953526453) (lf 12953526453)) (lf 8389369941) (lf 3547567)) (node (node (lf 303139) (lf 122606285062156) (lf 303139) (lf 303139)) (node (lf 12953526433) (lf 855785095008075832) (lf 12953526433) (lf 12953526433)) (lf 15638257831) (lf 3473791))) (node (node (node (lf 900803498022609030) (lf 138548129792016) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449485351) (lf 7231754255613330292744) (lf 7449485351) (lf 7449485351)) (node (lf 12322920481182758551622) (lf 104465953177656) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 112434676543674628493180980)) (node (node (lf 87970662170764) (lf 98967589650476) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098979476296319124) (lf 7231862344203410636812) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510288981) (lf 3326217)) (node (node (lf 7969822190145161576584) (lf 7600923336363444011038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 855761999895183374) (lf 138001260109995) (lf 138001260109995)) (lf 193520556802128) (lf 3473749)) (node (node (lf 125906229502117) (lf 1004407180038225934) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 93469494558756) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15638241481) (lf 13087522846)))) (node (node (node (node (lf 873787397950750854) (lf 13825761358) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15637880969) (lf 1004396186398179364) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 11140726822) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676)) (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 6789167505832317108232) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 127556503011396) (lf 53331750395977) (lf 53331750395977)) (lf 206715971371064)) (node (node (lf 98966248267922) (lf 105565330604086) (lf 98966248267922) (lf 98966248267922)) (node (lf 105015642841239) (lf 882782498147827724) (lf 105015642841239) (lf 105015642841239)) (lf 761883) (lf 3227941)) (node (node (lf 88521357615247) (lf 7084387493895012302902) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341815) (lf 9932767252) (lf 4228341815) (lf 4228341815)) (lf 1990819) (lf 3309929))) (node (node (node (lf 9597689991) (lf 878307492667850806) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 116011227922480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7181279307) (lf 855777393057972266) (lf 7181279307) (lf 7181279307)) (lf 9298226494919463764140)) (node (node (lf 113810124955787) (lf 7379508360984463310872) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 127552476479496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 121510330671253) (lf 1711436586065756252)) (node (node (lf 10671546503) (lf 113262583201856) (lf 10671546503) (lf 10671546503)) (node (lf 3825655833) (lf 6125057700878335901710) (lf 3825655833) (lf 3825655833)) (lf 1728715) (lf 3506487)) (node (node (lf 106113677910161) (lf 8265069192104676802624) (lf 106113677910161) (lf 106113677910161)) (node (lf 105565935550622) (lf 11409817642) (lf 105565935550622) (lf 105565935550622)) (lf 15906676901) (lf 3539321))) (node (node (node (lf 9740205143287027277830) (lf 7084234350616960499728) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119165653132) (lf 122608297836606) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886871693) (lf 15972810800) (lf 130305886871693) (lf 130305886871693)) (lf 16846348531)) (node (node (lf 44531361882121) (lf 9298113859841822457880) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 8559928838321111941132) (lf 101716973740197) (lf 101716973740197)) (lf 1777815) (lf 2072769)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845495992472) (lf 97866064740366) (lf 864792845495992472) (lf 864792845495992472)) (lf 16980386013) (lf 3342661)) (node (node (lf 1368227) (lf 14966423564) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 13154648132) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 13087408144))) (node (node (node (lf 11476770955) (lf 6715425569931664982032) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 78074452492296) (lf 2886000655) (lf 2886000655)) (node (lf 12322920480632667160590) (lf 129754720993336) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 139104664461525)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 828739301008605196) (lf 34638441930803) (lf 34638441930803)) (lf 6510288969) (lf 3375377)) (node (node (lf 2080595979) (lf 7379508371979579588652) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998013082) (lf 8781532962685419290638) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101272225) (lf 3424599)) (node (node (lf 6912663591) (lf 14161182740) (lf 6912663591) (lf 6912663591)) (node (lf 5302198343) (lf 104464611000356) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 12080930868))))) (node (node (node (node (node (lf 90117) (lf 12483584058) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 122606687879206) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 130852890460196) (lf 15503843527) (lf 15503843527)) (lf 16846282987)) (node (node (lf 11476885643) (lf 9298023783451228373008) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 10738532360) (lf 7449403407) (lf 7449403407)) (node (lf 1071978770998051014) (lf 8707718987882426777656) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135041812513980596)) (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579666835849238) (lf 97865930522636) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 729113) (lf 3293461)) (node (node (lf 12550627475) (lf 9298059827641410191404) (lf 12550627475) (lf 12550627475)) (node (lf 4362592315) (lf 1071944682177413140) (lf 4362592315) (lf 4362592315)) (lf 1990885) (lf 3408225))) (node (node (node (lf 1409392645) (lf 15033172003) (lf 1409392645) (lf 1409392645)) (node (lf 127555698196616) (lf 1004407181514620964) (lf 127555698196616) (lf 127555698196616)) (node (lf 99135754527527676485861384) (lf 11408900138) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104127639725)) (node (node (lf 112161729937549) (lf 116558433779736) (lf 112161729937549) (lf 112161729937549)) (node (lf 102816619602099) (lf 8560054936911655288840) (lf 102816619602099) (lf 102816619602099)) (node (lf 696403) (lf 15972810832) (lf 696403) (lf 696403)) (lf 1007731)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1098955282677628940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 614427) (lf 3457327)) (node (node (lf 87421577519247) (lf 7600923351756606799930) (lf 87421577519247) (lf 87421577519247)) (node (lf 516151) (lf 90170691289124) (lf 516151) (lf 516151)) (lf 7047258149) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1008913531800387648) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 14966784056) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 11945787440) (lf 13893197963) (lf 13893197963)) (lf 16040911055)) (node (node (lf 927828394321764490) (lf 7084369463003828371480) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638579237) (lf 8560145008904202862600) (lf 31339638579237) (lf 31339638579237)) (lf 9003002018649834406036) (lf 139105067245805)) (node (node (lf 31337759301653) (lf 113263120072776) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710617616408) (lf 8560027918612425900046) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 2056347) (lf 3391803)) (node (node (lf 123708011454617) (lf 1004396184519131144) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 10738073648) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1892455) (lf 3416479))) (node (node (node (lf 10268778631) (lf 102264245534736) (lf 10268778631) (lf 10268778631)) (node (lf 129753983254668) (lf 1071979319612260414) (lf 129753983254668) (lf 129753983254668)) (node (lf 1062970472097464516) (lf 127550328799280) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8389566579)) (node (node (lf 10035389090457605750792) (lf 105563719991326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573461) (lf 765699906978791436) (lf 134702322573461) (lf 134702322573461)) (lf 2023647) (lf 3260675)) (node (node (lf 101715631349897) (lf 7379472335485979164702) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957843482) (lf 104463134605326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1843423) (lf 3457357)) (node (node (lf 10773348927599370608674) (lf 122606285078542) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 16375873652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258185) (lf 810737553325326360)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 1826976) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 93469628776486) (lf 1646665) (lf 1646665)) (lf 15772246187)) (node (node (lf 42334217707533) (lf 9298086833846011674640) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567661928462) (lf 90169080578056) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092016033906830) (lf 107764890763326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135041811574325428)) (node (node (lf 10182836929063844724740) (lf 109963242962996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 104463000387596) (lf 135802102669491) (lf 135802102669491)) (lf 15101272265) (lf 3359007)) (node (node (lf 34636696870935) (lf 8264961099116549947444) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356211743) (lf 1062930883168043028) (lf 35738356211743) (lf 35738356211743)) (lf 1990887) (lf 3514795))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 14966636582) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874296258756) (lf 104465013653546) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16980484301)) (node (node (lf 5301739535) (lf 7379472332187444281368) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 855758700152225800) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728659) (lf 130857722298476) (lf 1728659) (lf 1728659)) (lf 16980598971)) (node (node (lf 3691175943) (lf 112162668904506) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 747685508603494414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810643) (lf 3162419)) (node (node (lf 8191210140627843104918) (lf 7527172407557188288576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405471) (lf 1098968479770247204) (lf 106115691405471) (lf 106115691405471)) (lf 6778560549) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 1135017070347386952) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 14966882372) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 101160438923312) (lf 44535388872717) (lf 44535388872717)) (lf 1958121)) (node (node (lf 9346855575561) (lf 7084387477402337886232) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 1098953083654373384) (lf 64324987412517) (lf 64324987412517)) (lf 729111) (lf 1139548161054703836)) (node (node (lf 10330573028832560988180) (lf 113263388508236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 8560054940210190172174) (lf 12953526455) (lf 12953526455)) (lf 6510321741) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 1004407179635572744) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926222979120) (lf 134151156957232) (lf 175926222979120) (lf 175926222979120)) (lf 16040927463) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 113259361976336) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485355) (lf 720652915320127496) (lf 7449485355) (lf 7449485355)) (node (lf 8707854107422429315212) (lf 11946033202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564565)) (node (node (lf 88520417976457) (lf 116558836432926) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322458773) (lf 1062937482385784844) (lf 134702322458773) (lf 134702322458773)) (lf 2023575) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 8264979101420431556638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 129751902421006) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401323098192) (lf 3211601)) (node (node (lf 12148121765) (lf 122605076348942) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 134151156957264) (lf 125908377215173) (lf 125908377215173)) (lf 15638257865) (lf 954870333587488792)))) (node (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 130856850292846) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 97867675353126) (lf 57729259986953) (lf 57729259986953)) (lf 68726792478765)) (node (node (lf 95117487743115) (lf 94568200896536) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477585) (lf 7010510420318724866056) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412361) (lf 130854635290686) (lf 53331750412361) (lf 53331750412361)) (lf 7852597305)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 129751768203276) (lf 101717107859607) (lf 101717107859607)) (lf 761939) (lf 3522847)) (node (node (lf 1288063580368977934) (lf 9298023803242437673012) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 9002839851673342902292) (lf 4362592287) (lf 4362592287)) (lf 1925315) (lf 3309923))) (node (node (node (lf 2617319431) (lf 954862082686615587) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578930204834) (lf 1071979318270083114) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1044953874296242312) (lf 129753781469226) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 6715425574329711493144) (lf 87420906365063) (lf 87420906365063)) (node (lf 133602945163411) (lf 7010591485112017682440) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 1044939574134571070) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 12282175639) (lf 138550948364346) (lf 12282175639) (lf 12282175639)) (node (lf 3825655861) (lf 1044923084010487822) (lf 3825655861) (lf 3825655861)) (lf 1827019) (lf 3359031)) (node (node (lf 88521357598865) (lf 9298059838636526469184) (lf 88521357598865) (lf 88521357598865)) (node (lf 105565935583414) (lf 91270203179046) (lf 105565935583414) (lf 105565935583414)) (lf 15638241445) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 1135023667417153620) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 15973736558) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 655408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 44531361898505) (lf 9298023787849274884120) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 6789041407241773760524) (lf 64325255864341) (lf 64325255864341)) (lf 1827033) (lf 25636487230)) (node (node (lf 88520954929301) (lf 116562057658446) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 855761998687109134) (lf 106115288703129) (lf 106115288703129)) (lf 8389369933) (lf 3178821)) (node (node (lf 319523) (lf 1004392886252634124) (lf 319523) (lf 319523)) (node (lf 106115624272032) (lf 882806692772347960) (lf 106115624272032) (lf 106115624272032)) (lf 16577847527) (lf 3506559))) (node (node (node (lf 1138699) (lf 6715326490739862650896) (lf 1138699) (lf 1138699)) (node (lf 4228259855) (lf 720654014831771656) (lf 4228259855) (lf 4228259855)) (node (lf 12322785372643846045710) (lf 107764488110136) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 139104664576213)) (node (node (lf 87970662170760) (lf 100067101294636) (lf 87970662170760) (lf 87970662170760)) (node (lf 1098977826827436180) (lf 738667310071709708) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 5973385289) (lf 3195149)) (node (node (lf 7969822190145161560200) (lf 7822284265248361283614) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855786745484361882) (lf 8560145012202737745934) (lf 855786745484361882) (lf 855786745484361882)) (lf 193520556769360) (lf 3490133)) (node (node (lf 1026919682631049378) (lf 122605076611086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276696404162) (lf 11006246948) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1908937) (lf 11544059948)))) (node (node (node (node (lf 872488965) (lf 13825065027) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 122606552743972) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874249) (lf 129753513033766) (lf 57729796874249) (lf 57729796874249)) (lf 16980484331)) (node (node (lf 94567664820362) (lf 105563317338136) (lf 94567664820362) (lf 94567664820362)) (node (lf 32439284441139) (lf 93467615510536) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388905489) (lf 129755526299716) (lf 44535388905489) (lf 44535388905489)) (lf 206715166064696)) (node (node (lf 116558434312338) (lf 109963377180726) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322675) (lf 8560172032700990390284) (lf 135802505322675) (lf 135802505322675)) (lf 680011) (lf 3309861)) (node (node (lf 105014166282395) (lf 8264979114614571089974) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 129752305074196) (lf 4228341791) (lf 4228341791)) (lf 8929278100447367282850) (lf 3342697))) (node (node (node (lf 10134560903) (lf 954870335600754742) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 122608297689136) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 8560145027595900534826) (lf 13893214411) (lf 13893214411)) (lf 1957999)) (node (node (lf 113810124955783) (lf 7527082313574408159256) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 129751499767816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134705007206549) (lf 1711436586065690716)) (node (node (lf 12282224791) (lf 116561118134336) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 90169483231246) (lf 35737953542169) (lf 35737953542169)) (lf 2056403) (lf 3522871)) (node (node (lf 123705863954577) (lf 9298113881832055013440) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015844192414) (lf 1062942981286101034) (lf 105015844192414) (lf 105015844192414)) (lf 16443547845) (lf 3187075))) (node (node (node (lf 9740205143287027277828) (lf 86871082516496) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 129753983303844) (lf 1044957721847988286) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960629957) (lf 16375513136) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243)) (node (node (lf 44533509398541) (lf 94568603549726) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 666609713886167052) (lf 101716973740181) (lf 101716973740181)) (lf 1728711) (lf 1843393)) (node (node (lf 101715631349909) (lf 138552693194836) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 101164599672846) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3293511)) (node (node (lf 1400995) (lf 1004407179904008204) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1310800) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 918841536031588368))) (node (node (node (lf 13624254603) (lf 7084360451406527102992) (lf 13624254603) (lf 13624254603)) (node (lf 4228210703) (lf 7010402333927667777544) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717255) (lf 130854232637496) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461493)) (node (node (lf 10403094675) (lf 112161729380396) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 9395634188) (lf 34638441930791) (lf 34638441930791)) (lf 794713) (lf 3457297)) (node (node (lf 3959676955) (lf 7379517379178834346028) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 8781695092272004923406) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1013431976714764448) (lf 3490135)) (node (node (lf 10847144912192639614982) (lf 14966489108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 107763145932836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 12080144436))))) (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 122606956314666) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 134151425392676) (lf 13893165191) (lf 13893165191)) (lf 16040943819)) (node (node (lf 13624500363) (lf 7527172381168909221904) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 1044923083607834632) (lf 7449600015) (lf 7449600015)) (node (lf 999912930287337614) (lf 8781505964177399201848) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135041812513849524)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 101164465455116) (lf 105015777091763) (lf 105015777091763)) (lf 15101272277) (lf 3375385)) (node (node (lf 12550627467) (lf 8265096202707324796972) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 90169885884436) (lf 35738356244511) (lf 35738356244511)) (lf 1876163) (lf 3440993))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1071979317867429924) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 855777391849898026) (lf 110514274869385) (lf 110514274869385)) (lf 16980484325)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 8781415865796572561416) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 16375513168) (lf 1745107) (lf 1745107)) (lf 1007675)) (node (node (lf 2080579607) (lf 138550679928886) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 720657313769357326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007643) (lf 3211569)) (node (node (lf 105014032031887) (lf 8265006138411358617658) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 11007164452) (lf 4228309023) (lf 4228309023)) (lf 7315693637) (lf 3285391))) (node (node (node (lf 13355835527) (lf 1135014321366990912) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 1004407182856798264) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1062947375842476080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407344877774)) (node (node (lf 927828394321764486) (lf 7822239225953552613400) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339638579221) (lf 8781505937789120135176) (lf 31339638579221) (lf 31339638579221)) (lf 9002984002601856041108) (lf 16980549869)) (node (node (lf 31337759301641) (lf 116561655005256) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 91268994875406) (lf 106115288719541) (lf 106115288719541)) (lf 9224371956932425629850) (lf 3350935)) (node (node (lf 123708011454609) (lf 14966390792) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028280) (lf 127554087092272) (lf 175926223028280) (lf 175926223028280)) (lf 7449944167) (lf 3441021))) (node (node (node (lf 110511187370119) (lf 105562780467216) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288686631) (lf 1062972120760156228) (lf 3288686631) (lf 3288686631)) (node (lf 990904631520952460) (lf 134148203872304) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389566565)) (node (node (lf 79724190736521) (lf 109961766567966) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 87970325856268) (lf 101716973625493) (lf 101716973625493)) (lf 1826967) (lf 3318163)) (node (node (lf 119307817394313) (lf 6863008537417445982238) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 107761669537806) (lf 105015911276715) (lf 105015911276715)) (lf 1827023) (lf 3359055)) (node (node (lf 10773348923200854310916) (lf 1004392886386851854) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 107762877595716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1621353597059760200) (lf 878300893584719896)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 122608298491966) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 7010528451209908797478) (lf 44535120453701) (lf 44535120453701)) (lf 9224444023324234301610)) (node (node (lf 9887652990688889487364) (lf 9298113855443775946768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567259275278) (lf 7231862342004387381256) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535523156041) (lf 12751339582) (lf 44535523156041) (lf 44535523156041)) (lf 16577880247)) (node (node (lf 83418980840614172431630340) (lf 112162266251316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 107761535320076) (lf 105015777091751) (lf 105015777091751)) (lf 15101272217) (lf 3440927)) (node (node (lf 1288046537603203086) (lf 9297978767246163886132) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592311) (lf 1098959680723877908) (lf 4362592311) (lf 4362592311)) (lf 1892547) (lf 3539297))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 1004407181648838694) (lf 129204227498123) (lf 129204227498123)) (node (lf 972888033719779464) (lf 107763548586026) (lf 972888033719779464) (lf 972888033719779464)) (lf 16980484269)) (node (node (lf 5301854223) (lf 7822194189957278826520) (lf 5301854223) (lf 5301854223)) (node (lf 133602810945683) (lf 882780298319101960) (lf 133602810945683) (lf 133602810945683)) (node (lf 1744981) (lf 134156257230956) (lf 1744981) (lf 1744981)) (lf 16846315707)) (node (node (lf 10268893331) (lf 113262180548666) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 87970460073998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 3309875)) (node (node (lf 8191210140627843104910) (lf 7600959383852160712768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691372703) (lf 91270202916902) (lf 106115691372703) (lf 106115691372703)) (lf 15906709733) (lf 3375481))) (node (node (node (lf 1122313) (lf 927853686511222860) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1826896) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1071957873766367280) (lf 59928551661581) (lf 59928551661581)) (lf 1941737)) (node (node (lf 26939175854093) (lf 7822257240352062128152) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 720654015100207116) (lf 64324987412501) (lf 64324987412501)) (lf 581655) (lf 25636585582)) (node (node (lf 84628054252196339615170568) (lf 116561923440716) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719513) (lf 8707628892800135020558) (lf 106115288719513) (lf 106115288719513)) (lf 8389402717) (lf 3506497)) (node (node (lf 1008911880453079184) (lf 1062972116733624328) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575609) (lf 11946688562) (lf 12953575609) (lf 12953575609)) (lf 16577798375) (lf 3408255))) (node (node (node (lf 13490069641) (lf 116557896908816) (lf 13490069641) (lf 13490069641)) (node (lf 4228259879) (lf 6789032397843495747592) (lf 4228259879) (lf 4228259879)) (node (lf 1062970472097415308) (lf 129754318340146) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7852433461)) (node (node (lf 720655664502898824) (lf 123155906297886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828761849185206420) (lf 1098966279404814348) (lf 828761849185206420) (lf 828761849185206420)) (lf 9076798002143725928598) (lf 3227913)) (node (node (lf 7969822190145161576596) (lf 7379562407478526738462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 130851414065166) (lf 138001528610987) (lf 138001528610987)) (lf 1585320401323098192) (lf 3375445)) (node (node (lf 15369347237) (lf 14161133582) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 1099009161700474990) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481) (lf 1135014318682636312)))) (node (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 134154579869812) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 101166210285606) (lf 57729796874309) (lf 57729796874309)) (lf 68726792233005)) (node (node (lf 112709673787531) (lf 98966247473176) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605713) (lf 8781397851398063046664) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523123217) (lf 134153170223166) (lf 44535523123217) (lf 44535523123217)) (lf 206715971502168)) (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 130851279847436) (lf 135802102669479) (lf 135802102669479)) (lf 761931) (lf 3178789)) (node (node (lf 10551816850382935736334) (lf 9298077846437966217268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341815) (lf 104463537258516) (lf 4228341815) (lf 4228341815)) (lf 1925283) (lf 3178857))) (node (node (node (lf 4764803079) (lf 1008905283517022260) (lf 4764803079) (lf 4764803079)) (node (lf 1053936882281627786) (lf 1728560) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 130853293113386) (lf 1663051) (lf 1663051)) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 6862999526919656341528) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213598867) (lf 107761266884616) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1071961172301447230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 109964048269376) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 1062937482520002574) (lf 35737953558553) (lf 35737953558553)) (lf 2056415) (lf 3408183)) (node (node (lf 106113677910169) (lf 7822338327135587500096) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144299327646) (lf 1071947981517602854) (lf 864796144299327646) (lf 864796144299327646)) (lf 16443613413) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 83572547584016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 16376291444) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 15570108464) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147)) (node (node (lf 44533509398543) (lf 8265042148516679974936) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 78074720927756) (lf 64324987297813) (lf 64324987297813)) (lf 1777863) (lf 210014909087806)) (node (node (lf 88520954929289) (lf 123159127523406) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 78070694674446) (lf 12416622745) (lf 12416622745)) (lf 15101305045) (lf 3195205)) (node (node (lf 417827) (lf 1004393985764278284) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1098979474886524984) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3539327))) (node (node (node (lf 9597722763) (lf 7084261372214724771856) (lf 9597722763) (lf 9597722763)) (node (lf 7449600049) (lf 6272532570977943535624) (lf 7449600049) (lf 7449600049)) (node (lf 12322920481182758551566) (lf 12348686392) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104664576181)) (node (node (lf 87970662154376) (lf 102266124582956) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098979476296204436) (lf 93467883945996) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 729173) (lf 3244301)) (node (node (lf 1269787) (lf 9298023791147809767454) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 8781505941087655018510) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101305049) (lf 3359063)) (node (node (lf 1368103) (lf 1071979316391034894) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 97867541135396) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1925227) (lf 13087637548)))) (node (node (node (node (lf 1409359877) (lf 13826023502) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213028) (lf 14161313828) (lf 127555698213028) (lf 127555698213028)) (node (lf 99135754527527676485877828) (lf 7231979452087373643814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726093)) (node (node (lf 112159850864778) (lf 109961363914776) (lf 112159850864778) (lf 112159850864778)) (node (lf 63225878454323) (lf 7010528434717234380808) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750395921) (lf 130855037943876) (lf 53331750395921) (lf 53331750395921)) (lf 2056315)) (node (node (lf 954862087250813074) (lf 112162400469046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135801968418983) (lf 8781532961585907662860) (lf 135801968418983) (lf 135801968418983)) (lf 1007699) (lf 3326245)) (node (node (lf 88521357582479) (lf 7527136373262611120182) (lf 88521357582479) (lf 88521357582479)) (node (lf 516155) (lf 134150351650836) (lf 516155) (lf 516155)) (lf 7315726437) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1135014320695902262) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 130856849883184) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 882798990822244394) (lf 15772262603) (lf 15772262603)) (lf 909415)) (node (node (lf 711647915559436422) (lf 7822230218754297856024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061900174174208146) (lf 130851011411976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 134704470204565) (lf 1711436585663037532)) (node (node (lf 12282159239) (lf 123158187999296) (lf 12282159239) (lf 12282159239)) (node (lf 4362543157) (lf 7010501416418004992014) (lf 4362543157) (lf 4362543157)) (lf 1728667) (lf 3178809)) (node (node (lf 123708011454623) (lf 9298167936022699835476) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 101165807632432) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 94567664025616) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 1062965523287736382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 104458973855792) (lf 121509793800333) (lf 121509793800333)) (lf 16846315699)) (node (node (lf 44533509398537) (lf 98966650126366) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025331) (lf 81373255860236) (lf 134702591025331) (lf 134702591025331)) (lf 2023635) (lf 16913268928)) (node (node (lf 119307817394325) (lf 138553498501216) (lf 119307817394325) (lf 119307817394325)) (node (lf 11584834533905444192282) (lf 7010591488410552565774) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16980353237) (lf 3375433)) (node (node (lf 1466531) (lf 122604942393356) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 15570567272) (lf 1663171) (lf 1663171)) (lf 9076870068535266164902) (lf 1135014318145765392))) (node (node (node (lf 10403045515) (lf 7084369458605781860368) (lf 10403045515) (lf 10403045515)) (node (lf 7449600043) (lf 8781289765007005958152) (lf 7449600043) (lf 7449600043)) (node (lf 113813078204559) (lf 134152767569976) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 113261241024556) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 855760899175481356) (lf 34638307680295) (lf 34638307680295)) (lf 6510288921) (lf 3522833)) (node (node (lf 10671579283) (lf 7379535393577343860780) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 738678309751390228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 12282290311) (lf 1062972117538930708) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 11006509092) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 13087703092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885426211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 14966587440) (lf 12416508069) (lf 12416508069)) (node (lf 15503777927) (lf 882795692287361060) (lf 15503777927) (lf 15503777927)) (lf 16040943787)) (node (node (lf 7453250302387237781643) (lf 9298059812248247402512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567661961254) (lf 1062937482117349384) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1071978770998050958) (lf 882806687403638840) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1103514964915290292)) (node (node (lf 46730922074117) (lf 102266661453876) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957927) (lf 7010591487311040937996) (lf 101717107957927) (lf 101717107957927)) (lf 14564368585) (lf 3424537)) (node (node (lf 837756402512576650) (lf 7084369478396991160372) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592315) (lf 93468420816916) (lf 4362592315) (lf 4362592315)) (lf 1876131) (lf 3473761))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 3959791659) (lf 1004396186532397094) (lf 3959791659) (lf 3959791659)) (node (lf 119310502109321) (lf 1071950177184907306) (lf 119310502109321) (lf 119310502109321)) (lf 15906676941)) (node (node (lf 2080514063) (lf 138548666662936) (lf 2080514063) (lf 2080514063)) (node (lf 133602945179827) (lf 828737101985349640) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 129757942218856) (lf 1728707) (lf 1728707)) (lf 16980599027)) (node (node (lf 3691192343) (lf 105565599039546) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 81373390077966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12765696388744587329562) (lf 3244337)) (node (node (lf 105014031999119) (lf 9298023806540972556346) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 882795697656070180) (lf 516127) (lf 516127)) (lf 7315693605) (lf 3482023))) (node (node (node (lf 11208417415) (lf 918844288233209928) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 14966833214) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 12348489776) (lf 1679437) (lf 1679437)) (lf 16040960233)) (node (node (lf 927828394254614662) (lf 8264961083723387158552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864371) (lf 882780299124572168) (lf 64325255864371) (lf 64325255864371)) (lf 9003002017000365523092) (lf 16980549853)) (node (node (lf 10330428896601853558792) (lf 123158724870216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 7010510423617259749390) (lf 12416639157) (lf 12416639157)) (lf 1810525) (lf 3375425)) (node (node (lf 864779649745617040) (lf 855758701561626632) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 175926223028272) (lf 129753110380592) (lf 175926223028272) (lf 175926223028272)) (lf 7047274567) (lf 3506557))) (node (node (node (lf 13490004103) (lf 109960827043856) (lf 13490004103) (lf 13490004103)) (node (lf 4228259883) (lf 1062977070374420584) (lf 4228259883) (lf 4228259883)) (node (lf 1062962225558880396) (lf 101167015591986) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566549)) (node (node (lf 88520417992845) (lf 112160789856286) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025317) (lf 10738565132) (lf 134702591025317) (lf 134702591025317)) (lf 2023623) (lf 3350935)) (node (node (lf 119309428072601) (lf 7084369466302363254814) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276699) (lf 9530114062) (lf 105015911276699) (lf 105015911276699)) (lf 1826975) (lf 3457359)) (node (node (lf 10773348927598900822020) (lf 1004393985898496014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 1071964474192019524) (lf 117111747322053) (lf 117111747322053)) (lf 15638257865) (lf 878301993096364056)))) (node (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 15637880999) (lf 116011631378500) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 11140464678) (lf 57729259987013) (lf 57729259987013)) (lf 1941613)) (node (node (lf 9887797121270329483274) (lf 9298167898639304491024) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4362477613) (lf 747672308155727880) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 127556100358206) (lf 53331750412365) (lf 53331750412365)) (lf 16577781943)) (node (node (lf 10182981059645083369476) (lf 113261777895476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 9395896332) (lf 105015777091735) (lf 105015777091735)) (lf 14564270233) (lf 3473695)) (node (node (lf 1288063580369010710) (lf 7527136372163099492404) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 97866467393556) (lf 4362592287) (lf 4362592287)) (lf 1892515) (lf 3162467))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 129205167022219) (lf 14161362986) (lf 129205167022219) (lf 129205167022219)) (node (lf 1044945627757707400) (lf 11409162282) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906480301)) (node (node (lf 87420906365067) (lf 8264916047727113371672) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816619585683) (lf 1071931485487235080) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 882809985938522174) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 10671562903) (lf 116560715481146) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 882793497424855054) (lf 1515577) (lf 1515577)) (lf 2056413) (lf 3326259)) (node (node (lf 8191210140627843072142) (lf 7822320312737077985344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 11141382182) (lf 105015911309471) (lf 105015911309471)) (lf 16443580645) (lf 3408249))) (node (node (node (lf 13745036271623) (lf 954875284275494988) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 15839420524) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 12751192112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15973843176)) (node (node (lf 44531361898509) (lf 7527136356769936703512) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 6051171644292049518604) (lf 31339638464533) (lf 31339638464533)) (lf 1540279456575832086) (lf 25636585534)) (node (node (lf 10330573028832560988168) (lf 123158993305676) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 828740400520232974) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 3522881)) (node (node (lf 1008911880453030032) (lf 1004380791624548364) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575585) (lf 12349341752) (lf 12953575585) (lf 12953575585)) (lf 15638257863) (lf 3441023))) (node (node (node (lf 13490135177) (lf 123154966773776) (lf 13490135177) (lf 13490135177)) (node (lf 3288653839) (lf 76974940848136) (lf 3288653839) (lf 3288653839)) (node (lf 1695823) (lf 134152364916786) (lf 1695823) (lf 1695823)) (lf 68727329169461)) (node (node (lf 79724123619464) (lf 138549069316126) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098979476296319140) (lf 90169349013516) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1777753) (lf 3293449)) (node (node (lf 7969822186296669536392) (lf 7527136360068471586846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 134149948997646) (lf 102816351084699) (lf 102816351084699)) (lf 193520556802136) (lf 3391829)) (node (node (lf 15369412773) (lf 14966439950) (lf 15369412773) (lf 15369412773)) (node (lf 954875284611965122) (lf 7010510435711887654948) (lf 954875284611965122) (lf 954875284611965122)) (lf 1908965) (lf 10940039198)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 1004393987374891044) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 107763280150566) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590572)) (node (node (lf 112711552835723) (lf 100065759117336) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474381414416) (lf 765686706665242632) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750412305) (lf 13153992772) (lf 53331750412305) (lf 53331750412305)) (lf 206715971502136)) (node (node (lf 117110136316053) (lf 102266795671606) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 134149814779916) (lf 105015642841255) (lf 105015642841255)) (lf 1007709) (lf 3195173)) (node (node (lf 88521357615255) (lf 9298113875234985246772) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148511) (lf 107762072190996) (lf 34638576148511) (lf 34638576148511)) (lf 1990851) (lf 3211625))) (node (node (node (lf 4764852231) (lf 1135006073083625524) (lf 4764852231) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 1826864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 134151828045866) (lf 5302231115) (lf 5302231115)) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 7084360455804573614104) (lf 113810124972175) (lf 113810124972175)) (node (lf 6863008549520194945170) (lf 9127460872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704738771141) (lf 8781695121958818873412) (lf 134704738771141) (lf 134704738771141)) (lf 1711436586065756268)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 1071944681774759950) (lf 4362543159) (lf 4362543159)) (lf 1826971) (lf 3424567)) (node (node (lf 123705863954585) (lf 9298077853035035983936) (lf 123705863954585) (lf 123705863954585)) (node (lf 105565935583390) (lf 93469226172458) (lf 105565935583390) (lf 105565935583390)) (lf 15906676933) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 6641512492847125954576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 16376389748) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 15838576688) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515)) (node (node (lf 26939175837705) (lf 8265096191712208519192) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716797751741415444) (lf 639588118269378572) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 2023641) (lf 2072801)) (node (node (lf 101715631349911) (lf 138552290541646) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 1071934784022118414) (lf 12953526425) (lf 12953526425)) (lf 15101305037) (lf 3227973)) (node (node (lf 1351843) (lf 14161117196) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 12751994942) (lf 581699) (lf 581699)) (lf 16040911015) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 9297870661063897497616) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 639585917098639368) (lf 7449485327) (lf 7449485327)) (node (lf 12322920481182758518798) (lf 127555697705016) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 134706483601589)) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 801717702841729036) (lf 1499191) (lf 1499191)) (lf 5973385241) (lf 3293453)) (node (node (lf 2080595987) (lf 9298086841542593069086) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 8560172033800502018062) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101304993) (lf 3408215)) (node (node (lf 3691307015) (lf 116009215361044) (lf 3691307015) (lf 3691307015)) (node (lf 1630279) (lf 101166076067876) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 12080021539)))) (node (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 14966620196) (lf 127554490237064) (lf 127554490237064)) (node (lf 99135164195684672269221896) (lf 855775194034716710) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726061)) (node (node (lf 918828891648401546) (lf 112160387203096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92484965266054652776169490) (lf 7231889363602151653384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750363153) (lf 15570108496) (lf 53331750363153) (lf 53331750363153)) (lf 1024123)) (node (node (lf 116560313360530) (lf 113261912113206) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015642742935) (lf 1044912086343876620) (lf 105015642742935) (lf 105015642742935)) (lf 679963) (lf 3162407)) (node (node (lf 105014166282391) (lf 7600923349557583544374) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341791) (lf 1098959680724140052) (lf 4228341791) (lf 4228341791)) (lf 7852597349) (lf 3195245))) (node (node (node (lf 13355786375) (lf 954870336271843392) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 12348710968) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 8560172049193664806954) (lf 13758980235) (lf 13758980235)) (lf 909391)) (node (node (lf 7600770206283894702214) (lf 8264952076524132401176) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 7231979435594699227144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9003002018649834406084) (lf 16980599029)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 7231862345302922264590) (lf 3825639449) (lf 3825639449)) (lf 2056395) (lf 3211577)) (node (node (lf 106113677861009) (lf 1004379691844468744) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356228145) (lf 1310768) (lf 35738356228145) (lf 35738356228145)) (lf 15369543845) (lf 3375485))) (node (node (node (lf 9731907719) (lf 98965710602256) (lf 9731907719) (lf 9731907719)) (node (lf 129753983303820) (lf 1062972120357503038) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886822541) (lf 107757508788272) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 10035244958226898321416) (lf 100066161770526) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 99517816152213) (lf 9002677717688710758412) (lf 99517816152213) (lf 99517816152213)) (lf 1728663) (lf 3162371)) (node (node (lf 101715094446217) (lf 6715389548831227346974) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909034) (lf 828740402130911246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16980353229) (lf 3424585)) (node (node (lf 1351717) (lf 1044957718492545036) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 15839002732) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 7379562399781945344016) (lf 11476787339) (lf 11476787339)) (node (lf 7449436175) (lf 9002677715489687502856) (lf 7449436175) (lf 7449436175)) (node (lf 131405532717199) (lf 7231979461982978293816) (lf 131405532717199) (lf 131405532717199)) (lf 134705544077493)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579666835947542) (lf 76971183046668) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 729161) (lf 3178773)) (node (node (lf 10671579275) (lf 7527172396562072010796) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 87970862727188) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3318163)) (node (node (lf 15503646887) (lf 1098994317488193556) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 127554355527716) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p34070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a943674dd58a6214a46ea4e438cce36ea720c06b1a0138fe67e87ae9c7b017400c4e3b867a38e633686989c6f0d3470981709c6b199c6d14da189f615346d0473585fe0d8439a8e338f861d0a399c7cb0e6538c66e387ac8eeb1f2c3ba84ce9c5f0a6417f4e2d8a4a36fa261c509098538ae33086989c531ecc3c2856e8e9f1d443a74e278fa21d9e3d387669c4b18ac2344e07874a381a711c3a1198533361998ccc9c431a941cc8dd29c3f37242b74e1d87020f1270dc1170985386625485449c2f32fc00c4e158d3e36fa3c4c5670f11384e2b383ad1c2600e40d74e138ace0eb46eb8d8d02fa0062703c69f1c0e330a6f0c4f9093e15b23c4c3ab199d1c2e3a3874d0f961e2c38587891bc2063a6b9c4a51ae538466dc81251c1f1e340c787138ea21c4a706c5570af5382e1d186ce8e6f1ecc39b4e098f0a1c1e3d987069c0f1dac6df4d979b2e063a702c69f1b25380e26787050f961dd2700c7470e9a1f2c3c5870b0f12063c6dac5190add364e1c68db51b851f266c987c89bb337643854dff823237f600780a09bf712642b64df984fe31626fbc0b7090937d6252855b098537ce25284c29be30f9c25f4dad825236b26f7c74d0e2206426f6c4a5097d37ae3c587889bd303f415b4cdb99b6052a6f3c40109d9379614983c69bc7029c0c94de1899615ba6efc2a306e5377635086b89bb70a8c1bb433186620bfa6ecc7cb0f01375e2b383ad1bab04ec0d54dd38ade37463c08dcf8f961f243674dcd82fe02bc0d4473b8ea21cea6e5c7890f161d323b7cda50edd37263c08dc78f961f226e2c2a3064d370e1c686ce9b831e046624dbf874a1b3a6dec3af0276333a6ddc3931b4536e627e856e9b6f1b3c6dac7c90f9636ce3a383c49b630ff42184daf8f861f026d6c38502f6063a6d5c7730f161f1c35c4da98d7233e46624da7894613c425a8cff198936963e187cc9b471a7c6c887c10f861f343674da18d7215bc67cccf90f81367e099816c9b3b198435c47118f161c426cdc6991b331e243c587b69b2f0f146cac70b1b271f2c3a34d918d3e1ae26c7c12f199d34962b18d249b1b05fc0d541e5805a07926c5c55b07ce13026c4c3410a06053a6c3c44319c91c7e03c8d288dd3015c38f87bb0dd117662ed85d909d936162c8859502020af26c1c7b70e131e2c3844d8180f2026a6bfc60100f2095411b4d279a4e1c5a6aac5d11aa935f6041854488db175c303846d040935ee30082329aeb07746ba4d798b761a0a6bbc0bd008213b26bac0fd05c634ba39fc7170f7a1cfa6b9c555098535c603f82349adf151465f8457014135b60ee82dd0cae0aea6b5c0a11ad3116423085449acf0ffc2184d6581fa04626b1c5cd0b35358620080189abf07742c48591040a002c15f4d5d83ba002400782050b160afa6adc50709d9356630f859a9aaf06140c180189aab010c10246f38f7a1bca36fc6df000d354e303864e9aa3060c1bb4d4f8c1215123d0c7ab0f410fd61ec845f07e9353628384c28f53116c22a85448dcb14fc23446718ce2043c37287a89a9717dc2e286170afa1e743dd878e9a930f641fa4d47809213b2693c7bd0e491e8e0eb8d268dcf1b9c3d147218f761c7a370c6e10e4135161ed8045090217542044d438bfa17fc2a24d418b360064101859b00321a3c09e832a9a7f003c11482bc9a7b075c2de81f29a77195c341473d8c0208d214fc0f7053d1cae39587bb0e7934e61ec85bf07e11c0e1ec85bf07e5043608686e58dca1c0a236c0090469119e236852d08cd34de21f8468823b002c200811d1a6b143c21846f78efe1bda699c6f50f561d5a698c79d0c3134be32b82bc9a5b1e8438cc7ab0e3134ae3058085046d34a630382349a4f0ae42c181f29a4b1554282857a818b1f2c38540c3818600240624aa58cae0b843434a9d85ba0c141ac4a97952e2a74555827d155d2a76135826715892a5e54b8aa504ea2a7253dc0850a8929de32b85af0d0129d653b8a75153a09a453d4a7584e6099c53a4a77955629dc13d8a969a4702042a24d2180fe180411c4d1f8bae17ec3224d1d87921ec43d9874a9a37158c285857a9a33158c252850509d933a62b18ce899cf15946734d178cb6077418d82bf06ca0d9c0434d158c1208d2689c4ed0a8a344632c86909a1f0dec686c6af0d5a166a685ccd1036234260bf801888670ffc2008204885f10cc26a842e9a0f0f6425e85bb07e9341630286030a89340e287816e9a03143c0b84cff8f0633f63e1876e99f705fc0434cf98f861e0a228c43708a133de221848a99eb070c4714cf38a1633c61fe8cef8be610c2676c355022e05ba675c56507fa33a621d848499cf0ff42444ce587fa158c2424ce38d561b2a670c43b08c5337e303823899bb140c09283410326053c66dc70b0f961c1266cc17b0d4a335e0c88cd58d9e1dae388878b0fa505ce305854482d305cc26c816886eb1d543de876a86e70dd42a1837299a717e430b4cd1826a05f40d84631867a0f12310c6210c62166a311c6230c66166a667c1810355333614d82fe9997140c19c869899930e2c6614cc780d205aa662c4f10a9215ba661c129031d33062a5849d08a115ae2a5849d09fa15aa65fc07700f61512547c28104ea2a3a65ec5950b0207ca65dc0fd057532e60e881e495e32bc4012801f14e12bc6578801b1519) (ReplayFast.packedGroup 6 0x1d6c3e787c50f6e3c827a3c5df0c9d3d1634f86cc9e870dc42a24cd5814e0e9c66a81929e8336fc7188cca8dc7128c218842f07ee0f7c3718cfd0961360e7948d831e593cfe0c081b09e7b003c08c4f3b8b161a02785c1371e153ce603f8d289e6f3ca46c18cca9e6b0e9478f8dbe9e671334349814e9e6318fc3694ebd8cc23af2797cd0508fe1112796c3390d353cae1fe84849e53049c19c814e9e4f0fe423947778eee1e5a792c4d903613c8e21e85449d3301b474c47c1827a1f02790c6cd0d2a1ad431d85df0c1e193a78fc7d31e3b1c440c94cff99fe12c278dce2708e11d8e3b187709e3311dc78bce270da13c562598cfd0f0615b2789c13500313c4634f86ce9e1f06bc786c1a903020eca785c2a502053c262dd83f08d1710ec24146858d16160c3424f078cce1544782ce7d09693c0e35283971cb53c0665c8d279a4e0a5a77fc43708e53bf609a81029db7175c1024ed1898e34e417a4e8b8a0e37ca709c0e90f5536a603c80a09b4f1b7c37f4d7b8b7e07ca69fc7810ae5345e21b84709a170a8c1914cf5816e10ec2424ced83de352266cc3fd08551f2e01f84ec8f87198408284c48f8304dc00c47bd8a123b6a3ddc54d0f811ece09d8e128f6315346d447ab8ace342a3d3c50f1da11e960bd8e8a8f3f15246d3479b801e345a3c9c39f19b107962d581e48f23076c6bd446d83b611b23c7c0111a7d0a7e0ea829e8f171424676477f836e33d2150c1d505410f8e1ea83e287cb0f541f241e383a2078a0f4c1d103d112d625184b48963128c25841e783a2079a0f0c1d103c11d6e3c5875a8ddb1eac37647778f7a1dda3aac7bd0ea91c5e3de87168efb1ef43cf47638f4e1d8a37dc7a70df5133e3d984ce8ef71ecc3d847618f861d82398c7c30e61149e3e585268e831f2c3a047458e8a1e6a3acc7450eb10fee3bf83fa8ddf1dfc37747018f4a1c022bec7bb0af91b7e3dd86de8afb1e3c2be47798f2615f23bbc7910af9149e3be8526899f1de4267475b8ef6133a371c777099d0fee3ad83fa800f1b8c0034e7f8d4a05ec73f4efb8b9207ee0e981fa9df30b7432b80ff06120aea6f8c5070ab637c277bc12f035512fe2ae84be9d63143c7584d8d8ace36326f4c1dd1bd1363e2b38d8e9aab07646aa4d7183b635c238fc1db0e3d34860ed8d20954b16f45524d2f83ba34ba77ac2e11a7910ce0ec84329a2b076c68a4cf78aca33da66fc1db19bd07ce0eb81f287e70f641f9465f8952197a081c4ab020508160ec82048463076c118457b8ac615ea263c4a5098d130625284c0898b1294262444587ba11121f7c3d907dd0fc61ec83f0890b1594242440987b6102211cc1db047108ce0ed8232846f076c11b423583b608d2243c565090d120e2b2848289131594244448b8aca122a15ec1dd05790afe0ee82be8577077415d42b783ba0ada15cc1dd057132ee0ee8cba835f159c0d741a98ace06a2667c567199d06ae2b381aa835b159c0d64ef38a161e8273bc3af1ced35fe0ed8d7e9a57076c6954cd18ace3342778c12d02d506c62b381b09ddf0ffc2764eed8a4611ca775c43b08d13ba66e680189dcf38c434c4ee58a9a1a7c3e04ee3824e0c0a25fc4a50cf212fa770c56507fa13b276fc3a31cc93b7616982d517ed3b6e0b68171022638f26e6c5671b993b6602683df08593b5e1d7813b064d38362ef842a8f43158c70647578c321e843ab4ed58ea21f1a769c0af01660062768c06b02d613a421847c189f61f02767c6a11b413a2e0928e8a9d9b06dc0b64ecb8aae118a764c5410c193b1e0db8dbc9d8b158c0db8d8e8f831a643d787c30f821ae2761c7af0d293b062b486dc9d7f0d2408b8e58831f04940c74ebd820a37ca75dc10502d93ae63e483c29d6f1d1c1e34eb58d521a9c2cd4eb38a62150c365475f8f661d7a30dc6250c36166a758c12f036601ac0b54e4f8d4a393a757c69b1b9e1eb2756cd990d35369635283990d9d1d0e7398da50e85374e6e98eab8996396a754c17d1a113a9e27d86a5073e374a6fbc56707fa37da70dc5091c351d763b2875c8967128c2594e299c521ec2752c3f90841386e33e8e1a9a53076c6944ea3824a052a261c4a50aba130a750c2a305dd3a7e251810509693a7627d856e9d3701ac74cc0f51d2f03cc3b9c07501411d463c587728dfb1d4437e47658f961d9274ac6ab1bb51cf60ed873c82a30ebc6ed414782a2132c0a34e938e661d1a748c4cb060537c62528df09b1712946c543c187120f0225fc3eb097d3536252855d0cfa353270dc4a50aba386a747c12f0ace06cc0d4817102da02bc0888e3c8e471e9c3914e8d8c56157c3654e8b8d4239fa744c4a51c353a1e1a08e858d3e0e446db4e838d320c9619287c09bdf0a4c0538def078d3a066d787489cff0e7c72d4e618a06398273ece3f0d3139ee34f8e749cf3045400c4e778ace04ec0c081b09ceb19a46d04e738d4a0e743674e7189d2139c1934e6f8aba1b2a736c43b0a8939ae08980189cd319e4339859a9ccf13ec662866d1b3539962a6869f1ba5398e29286ce9cc3052c6c18698864b1f0c3d74323864613ac1924e5f8d42397633486b89cb733540c74e598266395e284816c9cab0d141e94e538a5e14c41bb4e518946199c25a4dbd8ace36f2727c3871b6d39360c78e4b9b2a0f22724c7c9078d391e2848df49c8b)) (q (ReplayFast.packedGroup 6 0x740c781930a3e05e40bb8031099e043c1eb8da6932b15342a589949b171dec3838ebc83ab141c6f88d8b0cc2041480941d383a60754180498d8db63c6c27d835106963f8436c898d074e39927f0c6d9122a13ec7f050a38a0e36c2850c54d0ad9427e281814a9d7b140c6658ebd0295424e28285552122195c65d9092a13b195c84dc5b50d0542662828555212f04646f9509583020722849c6830b761302848cd651be5423e297853106f1423634f8e318d3238c436650519d6a3eba701c5d90409271e093850307f2014c82889c71c05422e668908903621eac2a08405090942262748139090a421e2218018a10b122424384e90a8206c2841c5071b1542062ff8444a0ff141c218507d88221dd283cc5df0d353c6e1a88912976b09bc5da4ed38c7e0fe421b8f1b0da9366e8348ed31a1341a40d781ad027234224c4c05f003122fe6cd86db06a222fc489477980ea030228dcd7b043d10e628d843708721dd43bc803507f522fe1a88d9b20f21b644cb88bf0696262483dc4fd1dbd41e645f84fd065e33143c2877b1ffe1b646cd8351122941de03680f2a0eb17943a2871c917f0d4436c8d9b0db60d5c19788bf117a230446b86671fc61a62839c6a51ba141c629f8462a0df0eac0c08376a0db06040d64f53880a02d42424d9b9ea6366c1978e66a0d71644343504580da41125e6cbcd17020b245d24d9b8db2366a808cda50e7640426cdc3570db6235c7a9832f12b619a42a68d9b0add41a60be813503553f1e7e383e29dfb05f477e4ccd872e04a4666817b0e721c440ca5067826a1e227a9c6db06ae229436d834b12b23d4c0938922a0cb179402b86ef0f31418e0be8544a0c301e404e505f891e417621b8474a09f33348278f7aa0b7142c6775059881e12c282bc18305753c4e09c8f12a0ab199c73e505380da142c21850518a06014c7944e7d9cfa12c2666c1291999413e38887389d9f19a47674ccd872e3332826c54d2019336e0948cdb1985412e2a886671b5736ac25a46f58e321bd2824c6150d75411e12c8d2104c541162f9842ea01b19a480650438cd23b92820c62d04c540ee81d90432082308a821c23d04922bd2820c24315f540ee5f9903b17e140fe11e824b186540f61228c56a07708fc57750398b161a1a81bc3a3074e0e744b248d789f6235a81ac62d04b540ce3698e310d3540c628b856ea05f1b4c6e4856c91af13d428188d68b9f173c2e684eca037406c5f14dd19ba215b2816c5b904ae07ca815c5491e0940a6093814aa04f19b42a78f04a04b0f8425950239daa36427a0c69f0cd23d02810c6691dcf1a7c77386cea03f1a646cc856ca03b0ddc68a83728ec70f843b1501b979a0b2c5d2501984aa1cf280bc5190a2e396a80ac22b0b351cee39d87d49e0f13d47835013824e3982808c3991999403e6658e311b4940367418e5ea0172b3453980d7165938061c581291c020f12804c06f069e04cc68050079a9210aa802c62b19c1400e1d482a31ca5378e0948de2a003157c31584629fff199c34c4ffd8ba208127fdc6670d713fe605387929fef323406a8c4e9feb01fc00c4ff3873a39927f8c3ad1e9922b647b86db11ee1b644564fef867e399a7f6c6570d0d3fae0fa82209fd319843bd8cca9c5b38b43c04f2187ba1512456c8ad11fe240448185490d3e33143c087830f0a371c6d7877b0cce3c827f3c63b0c9d3f962de86809fc736646624fe1874a39927efc5490ad93f763c08de09fb71dac3694fd98d3e33527ebc66f1bb93f5634f8e0a9bc70e846f14fd38a8a0de47e8c60b1f9f021411a4dc589b2135c1d48dc49f9b0e6c0c84fcb8e721cdc38887cf1c453a560c08e949f9316e40f945f18bd617c42cd4f779b32332a699cd3307c526160548f7708e922be3c287070f021ccc093814b029e041402682f104420a640fa8300915b22bc45684fd130922be27b84f1115d3f1e3ac871c9f8b16dc1f84fc382fe02e40d44fc1881213b2781c1291e053efe0548f268ec7153c228876309613ef62588e3f9c7e1a527ddc50d0f413ee63ad87b695e72c241688af29f6f029c0c84fb58b161a0a7d9c06f0be61434677842f1a0e3e0a7d8cdeb0add3ebe32a86829f5b18ac31283f09f570ccc34c4fa98ef61a627d3c4e708613e9609981709f470ff42414fa19b9a1ef27cfc063026205aa7cec17f0a893e6e275816c9f3315042344f978b760fca7cac3f91a2d3c562a484f109320f8478a4f93816a00627c8c3f30b6e11a27c7c043040934c62be8d309f1b1dec34a4f8b865e1a627c4c06902d13e1e03481709f0b0ac432f4f8389aa13a40b74f818b7e35227bfc2ed14ee0bd23c3c7670f0d3df609781709ef70e5c0bd8cc29ef313742a24f778a4606327bac3df09653dce01e821c9ee314fc3654f6f9daa1ad27a5cf4b0fa13cce03a809e8847140433084c707be108c799841e9edb13340a74f6b83fe1a3c2ee4f0382f63c0a7b4c03900e13d9e0388f65801604626f3c0411bcd3d8e75a85449d3f198474f4f61867e1a627afc3f308c53d7603a809a9eaf1d946e38f568c4318847adc43d08c53d6634682a70cbd3d5e2388f558a421b32716c0c51b8e388e7168e229ea70cfc33681091cc13d462cd8f4f888219042414f4d83020a8c73b837706e61abc6b8477d8c321df43cb4f4b8ece11d27a4c69f099e) (ReplayFast.packedGroup 6 0x3a9a4b2c393071a0e1c4b246f58dea02324f3c5630ace07324f0c0c313c5277e29b853509c613942b389dd86ee0ca41dc49d38a6a14a436590fe8407080c19449cd8222072a4e1c5491d4d27061db8326937f09dc13889f121d628b22d4c1d103ca07840f180290b4616a44e647158ace0eda017c9d303d608ec1608565146e285c4df801f03c21c743a289c1005e098c4f086010c8e277c2d186450b8607ec4ee402f946e26fc01780d1144d00be11d8a37142e26fc16089d3003e078438b872503d627044e18297077a0e4430385650c8a170c2c6910300f2337c8828255058208ec00f81e10e3a1d1438a87210a6a158c29486dd0d9600bc52f8a5b14b2169c0fdc41b0bc900be03c81db0a6e138c272856707720d9417b832906920ba478585630ace00640e5802f03f6280a4e1ca1714a5270612d82590aca159c4f38075018e030c02180e71406099450249bf942e28dc0f585650ace26fc12d825913ce01d44e780c71386010c13289c093cf15944fe8d1f143627a413289e6943709a487849fd946609a44fa49cf8aca159c4fe49c58192030a4dfca17146e271412a89e1139e26fa4eac07f018d273e2b285671a3e275413789cf00fe286a4e2ca17146e07ac1318079138928ae1e78a12945315942b38a1a938b15942b38a53138a4414515826f13de286e01c80c6942f28dc50b8a29143527362d389cc94870efc5214a2984e209dc5144a6581920a5a514c9ef0aca159c06180e721d6280a513c5650ace032406e90fa943728dc50d8a16944b168c2e2907503c5286e2b2856704d609c413b8a2713d2010c03a80c69433032404e49cd939a299a50bca3703d60964138827713aa43ac4e749e58ace27941dc49fd81ca030a4f5c3cf140d0a061408a2921d60a144f549cd939a27f45348a65097a10a24e9c1eb142e274c50c8a1b0c96289287ac34902e128961358a2493cb43d41db49d383d6285c50c89d30aca159c883910d13ca030c88449e586a6139426981bf02e2286c07289e4a21b28642b185671402073407391099436279613489e4a20f158c2b39109220d442e2b39036a21328042b1856703920d440758222817f01d405f51078396280250bc1eb13a6286c50b90eb13ca441413b8a24a20b15948794a178aca159c50b89e50186039c5004a17942e09bc50d50f38c0e43ca881c5650c0e172c322510180fe337a87fc5630db943f60b781caa1f315c42b9851521f143d629b853521e943ee06189f2a1f3132423950f789f615ca7efc4f11fbd43d6151837aa1e7175c32250f184de289a877c039017d43b601281e0a1d715942b3807f21d3010c06350e799a20f3c0d450e5859e30124b0c39d074e2582871c2ef097a0bb2870c01f1971437e02480430909437636c86388eb31d6437850db8a1a07043d050d98c7e1b4286bc3f9092611ca86ac6570575434e0728794a1a3190c2018482a19f156c21d8627219b0fb423150cb817233ea7b1c55f1ec510a621490c98b620fca863c4f9092615b2862c0fb00fa0062861c4f92141430627c85729a9716746a54f5789f20fe4249863f0ae63d5c3c04e0f89921334707856ca17f04ec1d681b9035d42f63c38470a1771f443e987671bd611c4264856ca1732bec5f9824f18ad42de119823900f2098a85ac5b108520fc2859c251014142c60758464a15f15742af8d48a15b004404d4bff97fe2c441248c54a14b0bd480bc0fd057d1bfe80b86ff15ea091457746ff848e1bfa80bcb131802090c6194f8f801e046a78dc00b023526362a288c1833201f405e48bb8026028245ac1ef0cf60bba454cc4f17f2092c6484857836a06aa3fdc863011624aa3fbcbfd161e092462947e590c2022c48e46ff849e2fc236fc6070465144e03180188873003c08f4301997e026a087c5d71f1d014645f835706a20d2c19786db1e36263402888b3115213ec1e883cd20d21b64460854d0d3e0c0408786611ada1a6484687ad0f5e18ec6e38daf1b4a1ad445a860f03020ddc32785ef1f5d0c06028835706a21b64460869f0db63c6c2a6834b116613ec1d18dd0821f1f943f18301117637c445c849f021d0c063f287e3093a043e6cd885680a342941ef83d907a21b6c78d84fd131a22fc256835106960cbc28988dd0ff21fec3fb885f120a3824093901712161e043c187850a0e0754399877b0e0e362c4868ccb1e5a3ca40a585310a8e157424e8051009e2454331843906020c0c07b837f021e41a40d681ab0dfe010436f80730031429636d8f1b09fa22fc1a8834b065e429406489051c12049c80b890b0f0a141c3bd870719961f0c0a550ab8a9615b2854c6bf0a8937ee2a58dfaa14f02ec05c80188f2b01d404e46118cc237c221cc7610b3e172421c85e5089e1e54308857c9c1313f424f80530ae6382479450a586a2144c42f45c787ae171c1fd87998f3217923bbc7770bc9405e27e856f0ae6217c2a5849f121a07544854ead83b2075c10f4e0b9d5a15b2289c3510696241436d8f1b09fa0d4419790170a26382c7945017824e13f484f8e0b8e0e4292289c0c909fa0cbc852877b0d3613f419790170a2615bc3c08dc71c1542963c2856f0a9a1b6448a5017803a049c27e877b099e1a642e380350826167c83250138e8a1792705c51d1c153f861f390449d7b04a427d83a5202e38b6716856e9b4f))) (q (q (ReplayFast.packedGroup 6 0x19b473e50ef80de0d540b450ed870e153c71a50eb8cd2298a873c55307c24152813c5030212409a76aced50961439626a857aa197371c3ba851d0d9d42ce2bd84d509b21214815c541035140962a790249e6f13ec8154f358a063cda6c1c5031b05299e2968a668f6304a479a466f8cde1ec26f7c38f1bdd276e1a889daa10f04d4873504b85a6439281ec23d20793cb62818f2c9e53140c79443fb87ae0fea1afc5bb06bd406634f8dc290af04bc42b4f6f8886432a797c07921653a5603f82309b8b0d146e241e5875e3a520e8c1d103c936ae0978daa8b9714142e54ecb85d634f225fc507097d3a0e35283870d9d374e34f83931ba528061b08e330f9a2802711c489090e101484349d1854607bc4e84dab836a1e226adc4a51ab511c624983f908e1349e2a28a6781023cba532c4e909b233ba531ce831b21296e099806f0f15295e01f8425081127ae4f582f494a706042b386ab0abe1512525c1810351291e0d9812f02e2373471e4a4598f232b41688c00947719bc6d54a3389e2412a512c35307a5288e3e68daf0d69287e1ec83dd1d95286e28285551bd9285e1ec85970b0a14242608ded022e1a0a509c6b10a89283633386b6940f15246e84a01873e1b3a4f8c01313c602821b5c36b0a89279685b825a909b1aac2a2484998a22d941348c2c908f211c24784991091211e4268493108d278e1ec83dd200127861ec83db00d6143c21649db83d6088a4e9c341213d274619181fd03fe355c6868376939707ac177495f81621af622184848d6f15447b784b48b971554260435f897a0fca1aec35f0a4a0d722d4c5cb0c06166a140c6b70a2e1af2017c02f0ace279446d89d309c60a041e9895f005e27942b184e5120216a447c806f0f1623fc2a48ebd1d4e272c47945a98b5215944f2802f050223f405485631202125c8608781018a371c71188f30f26272e4df88f4850316a414084e3079e03242b2856713a2281c06689e092bf28cc2d4473f8ac6159c0e445a9850227942d4895f139a0b0451d8a230e7e276a2d4c5a9050227944e682c113a22804503873f9a4e43b2392c5170a4a3842140c9d30aca159c14089cf00ea43a410d4281850200bc392871f140e278c13b8a128e4b2814140c2810b530f3c271428193ca274c27183d30502285c4af89cd005e0b042b185671476272c511801f03c21c6c38b86ef0e4a29947ae81c913e205040688a52850328344e984e307a600bc4f289cd0a6a14cc29484d305da0bd40ee86570b5203ac0df80e70446086c45685af0ba213041ec864b0b360a0430645a993a60bd41768657141a138c1e9802f13ca273416085370a6a158c272856709a607240a0816f009a026c007807906f20afc17b895f148a288c1a1873f0b51283627186d913a6138c1e98a0d142e19341114a1782b2299a506c9d313ca0b0429484d305ea16d450684c108be193432483f10816257c5118a63144a296a506c9d313f70bd42da89eb85da195c34049e593be441403c90191479277e51b90eb1461274e27183d114150fd62db83f489c728dc2718a1f005e273447b84e3220a08f451e91131461138e2b185671416285c50584e321de43f2271c2df13a614dc29a84e309ca0dec38a89e493a70bac01789df0f22274a4efc4e30a6a0b7c175865f03de075c29b856706ee274c30089eb0026166c4ef81ff077127ae017873c93cb0c9c883496193f6295c2578a4a92bf00bc2b383a712be26fc4b0495f8ace0e8c4af4977814e02ac4bb49cd941627944e6859313d600bc29b8535141a08d41bd4a0d9436289c4f583bd0ace43c24f2ca1b144e28341de807913c927364e68a1b144e27ac88b8a0d077a291c07580e7003213842728567009607f41dc49cd93d60ef429b856309ca159c15489cd0205445e29b8535222b07740ed837aa22701e480c51118c1a166a502ca0713c609a4502510f879244363e486d293d70ef42b383b713d5440e0ed82370b260062875c23d143d291e1de89e6947b294451b824b143d27ae1de89eb148d28ae03c8230944f289c5234a0d9416443450d9103077a27bc51590fd148e14dc29a8567147a0b7c38a837b21d628341dc4a3d947a2792886ca271437282c1de8a1aa2170c341dc42a18ca20a82884c3b906ed44164ec9105143d441e8858a46a20b092451b41e9804a07a2877c5630ace43bc0e650fd8ac613942b384d321f9440e50580a5077a279c2b1856721ff072c03480eea1f7192c10e50f185460ee2877c0690395376e02b86ef0e3529a6477895d1d7a2492533c5630ace03ac0e44a5f92420e644974a5990b6218475e886e83d31bd40f44a2b81d2279a4b6c97307c225b24ccc39f1331283627184e506560ca44fa89e493fb28344f5c39d0722159c1d38968937f14dc29a8dda805f29644fe802f011207ac131835104b226fc52f89eb079e278a4f5c9eb04ee28aa52fd0eb00fe28a410d4a5993fa00bc04481eb04c60d4412c83d3137e0a0451ec07f1479294e0188054948714a426982df05c237ca51ec5650ace43ac10d80e921dd28ce2b18567145b03240e449fd83d600bc04489fc944f290c51b49f58ace0d941db4281850227d24dfc647220a0872140c9bf04ea0a024dfc9bf147527d64fa8a6304e628f250dc5630ace285e1aa81ca940742ec36849fd8ac6410436e49e98a9a) (ReplayFast.packedGroup 6 0x48d64ad9125a24a199c3dc924512160f8491a876d2493371c90a51258f72252448a833d1cf91ee63dc89110f723ea44ad47b98f7244943339245248f05e444a52458a9e13d4875c33d21d5449648a9027114d1ee63dc91251221490e1c9869f1b6d44968928fa9867a19a47d451258f72256a740c10522491ee63dc86851d0240243338beb0cce153c27a89050726288c19b92429d031ee4342866717d60e3c19e86670a9e13d4740924388924152920c3bd0db91ee63dc866d12291ee680487b9124948fe1ac8bd491670cdc19e8341116548f619b834111913bfe2478efea4770ef4760523989f60cdc700523787c248d243dc87b066621f23dcc38b066e1ee291ac4f50a9e12c23dcc4f50d321ee43a783c4a46701bc678523182523932917c68f1ddd027e128809ea45b029c1d38e62a45704cc1a7816e931704cc4c54fa9872645241e284cb1f5148a6099806f069e340a913c34f1f1141262a99048a44b19ec33a859a883b13fc2a783e109621a4c20e520f886e02a49074fa99f521d2a7dec4f51f79488e19e8e4ea4430e4c14980a70792398c3a3521f8252452290ecd1d0d31486e0548437072648543e887d30ece1c4490784cd03254866305844481c30a4c07052179a1a1512725c293066e04a4725521587263c42909c2a31395454614991509dab3b5414052118cce288a907c49108e53efe24d84371f7d35ce2828d72a41b142c1fe842c9ac30f6c6b0520b871e482614783c8a3bf104c2674fb9867e0ce44c34ed98946140c76c869907ee3ee2803c3fd0a16401a76cc5030d321ebc3db8cfd0e1212c476c814e8e031d2c1e441798682140c1c991de82ef198450d410b8be6193a01bc1091475001e01b817702f2001c380810aa40f0cdc34c5205868e07ac8e15203866e04a46cb51818aa64602740ce81078947e68fc8018a1e30dec8788378a4030e9c78851ff860609bc1e4515587261eb43dc80c51b8e1d3c36986cf079209dc8aa4da78682049428183930d3e1b3c8a087cf0fa61eb438287110d3236240a586671b4d18ce33c86330d9547f633c86250d9547ee28187470e961ccc3bd870705fe332c166814aa3f31f040fe805f016a101402551f78b0e16643414fb58afe3ed28facbf718ce0b245c851f38b0a165c34151f18bae088289dc58d0b2e1a4489d4a138b2e164c1ee8a129aab086c6aa82229e0b13d478251ef80ea47a28f6c25106f547ae099832aa3d300e405e51e786560c8c34682bca3cb01ac07a51e39b8e1b4a8f0cfcb074a0bfa8efc6990f5a45060628dc7228147760528ce6a3b701b411051d983d60bd2852d0a505dd475e03a80bca3ab16042c186b0a3a703f415e51d19ee6019c11151cf9a72286a8e6c65b0d21472e2828d731e12172a8e4c0850471471e2008d5aa38b180411b51c380be47060fe821aa37f075c0ed82589a8307741578d40a37b135c26c8328a37707ac13151b981fa0dda728c4f51ca146de3008238a36b135c26c83269cc30ce4730479989b2135c194912d0f3146ce32a86b0a363049473051af8b0216443414a238d3e288a8d6c5810b221a028d5c21d22da088a8d4c31b063213b2511ca231e21469e2698544a34b195c8b951a38b6a16dc26351a1a25a38f28cfc437091e18fc85d86d2a0bb18fc055905ca33b1004218519b86fe37428ccc50719e1465e24790aaa32b0ccc8104cdb874a336a04fc079013d3e4e0588f92a2bb0e9c8ae519384520de28c8c5b50d01463e19c877b0e6e332c17f866105320bc28c6c56507fa356a8c5c69f1e22185451151898df6037a3ccc1fd00310fee1fd8798a30f0eec1e94f739ee6088a8c2c4fb0a9619b467f51758d1a16648ba5171a2e21efa8c1c39d1ba146063509048a2ff276c0f58f739ee601c28bec39f1c8945ee1a883d2a2f315fc10251778d3e374267fc49907c233fc2b6517587fa3b844af87c0a2e716f434151719b8e3c428b7c6150501409e19f90269da337cc2838ed0a2db00f4102516b9b8e39ca8b4c4991ba141ae2c0906aa2cf075c17651658666399a8b1c66d09694586281814f0d3601342ef8220a2bf089c1b1515d8e4a1b3a8adc54b1b7145661cf9072a2af07f411051558a4a064245cc33d068222e28a9c1251cfd37be0bd8dee9cbb0f146cb87490a4a36bc72e515187223ae47884e819d020a028a7c50b1b61392e053838f1c96064a749c3c91d260bfa6d9c3931b66450e0628dc72285453614a83caa29736240688192a2930e4c6cb85251b6d336e093814b19b61c142928dc71b7d36ce1a08db2a28f1a3c2018d189c9b0e4c1e48e4d0e8e45162928dcea2870e4c8a0c6cf0a4a063a89fc387227b3ae47414e63818a371c73181909377140c1a0869a864b0c9435a4993932619a433389909327264c33689baa2770f6c25384eca27344d42478942a26f024c00c4ef18a12044c7784ced99da088a89ac48d09322552899c2a9226304b40814f9b89ae3e6a897c64d205a088a896c1dd03b20ca2895cc5118b612bc5c451298802012a893c5b11a914496287806f02d538e627a8e38a247207c410801880b720043ff801880b3045c88b400180b2000402d50f5826643d2890c5530cd2368a88fc6d3223b389c82e511b826601a488cc34f02e1445e1aa8f88a20f0bd41768657057d43f6098806502d539f627f854f07c2)) (q (ReplayFast.packedGroup 6 0x1b4c2928283032949d6412806b1de249ce287806b20ee479467780751ac149c628b8dcea4cf143c035818921ea0e4c1dc8bd6a1df04448774f8d86aa3e32929c61111aa494c80483931d7a492c3188904a4a701ac28783551c8213a46774e01866e0cf44824611928e235403486111d7a246a308c6111c0225144859079867a399a700c8d51387142488d461191aa04cc30886e31c3643d41a482a309aa135c193837f128a33143c08dc71cc61b4c05280ad0c7612244a1461191aa270c30889310a1e01ac70090f51316393a700c38502f6480c491461191aa270c371907924a63a9c2a48e011c36488c3084e0189f6380419b8920a4a704cc720832f1c9d41e683c8ebd122d41e627d806b24e20cf41c98e67125e494c28b854b0d9e24ac3e792670ef641e2929c39309f615bc83ec78120fa398a308c4fb24e615242a58911120a24343089252a4e715bc3c080c51ef62412700ce01070a05ec490854924dd49c6035850f21ea241a4c5c32f066e0cf44c58e409387270c938833d1215270e46a86e31c3624a44e18946a4e3393c49449c393862512937c70b0789235637186d711a9493e3308d7291ab2354905cdb3114947fe3398f8491ab235492391ff071e492c905833d1129482e90584fb00da41dc0528e630f0215bc449854b24be227a925c4fb0e8e1d34818cdc71bd640c2922c5170d9d47fe92388d50dc647fc3c0838f1cc6029483b5243877e2efa920c1fd225147fe27d8cc50ade228c2a5867d1be2227a745c1dd03b60dca737c55d1d15394633e8e6e91ab39446d988d4a0fb02940794e51a48e2272206c40d1cba41f43d646e3800e24fc37191ff1ca148f60218018881b13d425186951f7a1eb43db87751bd610342b6521b869220342ef8069222e446c07a82230222025416f8798a3ff436c36e51a18c5e098a899c5650876433c8688d0d0a8a3d4c6ab50e7874e0642371c0070dc624da7c6c1eb20a91b8e36e8e510aa6492c00390e71276199c27a86e3126a0f84258876d1b8e385448c46e38a1a154c03584f50cce24640948e150dc61f3c2ef8f8ca1cf1b74728850d22353ffe1fc848d083d39460038e5111353eee6e392009f3702d489b4ec19de2006275bc5b70b6a37b23b4c6691f5506363b48713031939467288007127d39467608503024a001c7288d251d6e3bcc49d8935094615443338f49074e45043d6876d20b21a5275bcec11ca234940038eb7065e0cfc49b85030aa624ec484866711920e9c49a914107c23b663b684b09d6f001c7608e511a4a24dc28181250aa624ec33390e71db224d2728c00712792f465e887b69c233e343e74ced80d203d25e9c349026605a47cd91a0917b3c443b788bc97a337ac4194bbda38607f40f985ef044100de2a88036919301b42f98ced208922c633b8f58911b153470848878802031a3dcc4f51ffd001e44380070f720cdc49247b98f7222341de8355110e0e4c0c483b917a122364438007247a452409281291191221e00387b9111a3afc80492410a1a446c7dd83ef177a221c1c988b0910f221c5e04bbd8526221c5ec48b1814e398c75b488d911a0d0400388a6911b1ee41a3888d11622ef2446c3bd0f720d1c36e80071d7e1434804911b0f420fbc5e99221110d22264ad894907c22542443c88d110e0f8444448b18f720d1c0038e51054645240929155051e493c4588661139539461de87b9068e0e4c7288bd0a06340c436750ef830644ca7c8cf9108c9415603481710446086c0988ffc9e0f017489b80f09ca306241db4e438aa2199c6ee410d853e03dc0864cc98e0a36221eac3ed098d00ae33b865e800f49043dc82c11c86050428692150f9a1f3c67e877b0f4200ac25184f50aa2199c72884b1000e1a5434c8105065e367c0b68123099e103c877891a805748543ea874f0f9e1cdc34f8393005634944908337025247fc3d8402b8a1a48543e687d50e9e36bc719869f07263afc87a8d9f129a044482488ff0af600ac921892e805714c4297852d103e20840c482a306f608a471e912310da47a401f921b090a254a003c6670aa213d42518337071604a490390551e0e1eb41ea802b018a1ccc3ba8cc90326074c0034d9f8692367a396c22906f50436086872ca48705ec92287929c87390c1a09242a4db0a541e34e439c8634944514e438aa2390a935c1eb1125111665f84449db3142c76c526980da03d2931c04301793e562468f94a48f13ec1c9812522861c946d3c7811b6a396a3dcd263122a0ef43dc86dc906713ec85e47b9a4c61ee4419850d0f42243245ec5511ca120ce9318d251066199c92348339066369c45e5263877a498c36e526787ce01ac2175263a4c6155c92d8fa924c9498e7d49263067a1ee49108888a4c73ea493190db24cb36cc45352639f521ee44a8526189b6151292fc09901e943962ab90e50d15497627d83c51b9642f292dc50d0af549666ab8544a4af0fb450d525580ea03d2929d2070f5a1edc0628deb1b6a3322928c6850a7e14bc7d783ed0b6a118a85ec54d0add407e29083f9092642f272ec4fb203d365e334833d078a1d2c3bd924f1cba14646cb524f89961a62926ce4f126535e62608d791be5492692487808f730ef43dc924b9a4a1b72922c3c704d20d8a91ac64b090d44961c786308f7344943dc92350aa6251448884ff21d5) (q (ReplayFast.packedGroup 6 0x1a42070c0a701c14a560f582eca5270d1c11152918526029c5a9528f8a9a397a707ce0f08394a363178469087a472412f4f21894e3c82945c28f078d4a2631784689c7f38fc3e9528782b20882914c5bf24520fca7f2cfe505d926b624b89aca50b32b461b824118b54a0e099834f13814a062c285970d0d49f6031922aa4f715346c8527389521a1a90dc2af2261459e0ee91669a07019468152178c6e1b2a8b1c54922c545962338469097a3dc287ac12513a53f36350854d217a33e667c86ba9f5b15242584f75895612a415f4e6d80de340a71fcdeb0ae5389619f90429c3317cc2154e178876121a4c3c4a50aca10ec8688986999b1594736488b8aca10ec8688ce10c4e18744214797815a222a2f2c5e507c61d543cb4bd3887a08d24c2c0a9130a133423b488d873622323d3c17b0f4d2ef621d8fa29387014c07149b58cda48da4c8c56521a2210a4c3d0cf242d210e2cd8d0d1c31210628c856c8f4f029c7e646e388061222206c3f30b761b2a13fc2af020505862af8e24823b2844034811d04fe284486d893d03121b8c508811d02c221043d384ff04fe246448481290666210c49d84a30a9219b42068e38908709fc08e8a1101e602940c486e302c2210448c8909199a249c1998129101233b404a89e30f4e13fc20585091de2006405a83a512720fe47d6484199da025404c80f313c6157c099911b069e489c26884d309ae14245de912d023e431407e80c7064e10ec42683b682c32844034827f1422047486d893d142233b408e809504fe05843718a1113c6386c3d384ff123224ec4048129094615244208111003203cc05a893907f249f48634841a22e28420b0c6e3142204743d3840b21b609fc0c48991136a210c42083490266386c2af8161130e025426b927a82c33e441ee8541087e261c71e81611e1526d613f8a110dc6386c08e893b0a92202440689910f4e13fc205855f130e13540b089b51f22150421f8f0b17a526d6406809501ca2f4c8778f0b124e15048ac8485092624e24ced2730f99264613f86e31422047486d893d1c3624ec2a4834902d204143d384ff0abe18ac90d898f0cc2338c493839f22b21a9424986cf12721f346708cfd1ee9263e71f84b48f4f047450886e313c64a04035850f208a41dc2f98cef19da3ab41f484570f4e136c27083ff080243147b14987a1ea367c02e8111003210fc04a8f9091ab137c0988e16832b100c276411d8dc609fc08e86d71279047613f88d51386065408e899d22ca26d208ec19511aa15a408e827f250506564e188d50ad20474205819509f6284413f898f1322261c24c854b09463c541f081290ada04143c087850eea1dec0348f89065e1a6c20983ef158d270e13f893704fe28442b48195023a23544e19283a30a24ea4e1c98f13223c54082922691ab09fc49b88d504fe152c27d8e2d123123564e18a10823b4a040c48a11032a2354287806b20ee17cc6788ced00ea1e9c08e80c691ab28440358ef111a9467e2a5919ea50309fc49a527b9c7a0a9487789c0832b09fc49e819514221b8c70d827f222e041449b8f1512754776096811102d50656371827f14224a0427a8e1b126e24f449a806b0a1e43d448c8129032a1eb43c0927b2156177c2478db1127106561d380c51b8e1b4c367863b0c7e149449c91dd032949ee93d869aa503386c49d527f802a046293dc32f1191487e65f80a0a2b701b492f46218abe01b46f883e70ce610bc2f586210be12846371915b0abe09fc44d8503024a1b5c315893d1cfe3af449389190d56284449d921f1989284640688091fc224d493d893909260fe48608a1124fb133c3c2527b894a159421d84690a8a02540c191f89cdf1984737515b84fe24dc8ad889aa4f337cc26385071a7149ce7198362a2b71b8c36b893d22b6487e3c08dc722b9482e07e811e83c7169c0f148c7866e0d044635155809a0882878c33d0682225283ec24f178d27c619b86118682225a13fd15504fe01a419e83370dc61b5c30889051226446c1c98509122241f466246118dc6455419b827f0dae062490586ab0c2220a487889228c234554371920b0d5609fc70d8611066e0cbc7c48105031227c487889211e2a1e7c48e86611317157c4c549f1904233b478a89f101322052905d1550312490c1db8bd684ff1b8c36b9155067a0d0430884ff114a22541c9920b11321aac90f87811b8e398c36980a5050618ec13b827f01e603c45d68bb70422444c327521f8ae633142b784991146151c44f867d0c561b2a905c7df0fc21b5c45284ff1d4e3a0c3c985470a92152c3e980a51146227c6f5867d0ae603cc078849300be02544508e79087637cc26a84849f5b157435590cb0f5a1a643308ded1f5a1b2a878d0ef06aa01a488d82a30f320614878807f00f203b28aad20b0dc61b5c9299155243e248a8aac6d722361424939891312b2455471c52778d3240c63d690310f6d49d675e8896a4171b8c36b9253241549ce1a38bcea4cf13047848df2a4a70e3c8efd24b07893ec67d8874c9c533abc34d85171c51450e2af80990c6e3baa382c341024a13fc8a183931cb61eb4382818f0a3a1a6c6c491df0e19262e3158ce28c231b8c36b861091ab01ac2f98ead24e5184646a861124a6499c4c590090726244c491812924ea256471c87ad018a1ccc6e383030d9e) (ReplayFast.packedGroup 6 0x435e27d8493267e435c3b287670f021f44922856ca683125c968533f89f6148428a8dd0a67b0a4c99dc3372673492c1e44f5989ea3b9e3338ee68d4f1a9c7ac4f779eee3a727aad0c70c7e1e043b28dc71eaa11c2508c1cb14214c2e9858e9c9a2f389c68b533783720f4a99ac1810a893d0e1b78f42a66701c4211c0090139051e24a8f26828b108c082814702921a4c0a253318aba1512997c12f0366292a3b1c4ff0cce1d8a996c0a721cd4cae1ef86611f593ede1c78fb69c9b0e448cf4c3d824a0d0472647018e0e1c02501c54b091e280a5bdc39d20411b561ce863f0d4a1b525bcc1dd03b20c8a53ecb7b16f2106453e4aa1987a10645505033872218fc819532980422bc2993c55b07ce118a992c33d0cda3c1271ac5511c690f1e34f83c69a0301bc680528b87064a2a991d2d71d414c861d483d2846f34ac3008d7d046d3d863348f609b270cdc6c9531f80ee027298ec4a9057940fe09781a8a07b2b940658a80976f04c43e54445888a1512121cba3176e090c57248d5825a23525f8cbf1207e40f46114bf197e630041208bf0a63702dc85f531982fe06a276ece1122f9319e1d583ad057d2e465c88edd18f90b2e16582c705a22fd2165cbf70596319a98bc0191aae464a98ac6411f45059e0b3815709d94c4e09781b714953d2e31f80ab1e961b32988c4fd1cc94c3e1d38da69f7720cc7dd8780a61b140c7574743873a1d0c984530ba2d61e027f9c4fb1fe52806352817b073e2802446c17b11194c26350915e940718fc21b8a02a60f13ec73253058d3e36da981c69f25f93c8e791859a9c3b0cdc70e52f78a9a13f47d892f6a60313ec70f8e82a28b1d1c8a2870a80cb04c40328d00a5ff049c19c814aa5fb0cd46c94db7868236da755ceab25321e026e5c33b09fa372c1e252fb8682393a921c6270b35468e04b8018a2232f5c9218bce9e1b468c2638df308be141c1f84bc9894e12a429c853b22212ed65c08be305a62f3a5d6c449082e0f8a59bc62f08cd2cae78683b8937326e45e48bb5166d26e64dc827705062eb24dccb2d04e22caa4d8c9b1092a26e2637cc6f170a30141668bf498df31bc5c782cb173931be16a82c918dd4be60678ae4a5ef0cd470e5029866a40a297ac12903253a6e0df8f8d1d354bce2878d610032019421652d9816e4b62978c0390ef14bbe0be81a8a5db04c40d980b303514bae18282b6a5d316bc34152e78016003c06051e581f6061a7c6d1e5037e01ac28788bf257634040b4812d1f1a047a972c5490a9625328f2c1bf00d647949738169022e4b92973c1bf23ca0d4c972c7f90b32076c0eb858703ba096c316868320354b8e0eb81d906ae086a8f2c9e1037e01ac77891e5226e04c41ab8e40a5c3096c3658ce30d5208e2705c4fb1c1547960df91e4a5bf06ec68d4d9d9b3a35ca96ec5a1083200043ac83e2a5b705c40b6803921890d76719835c940f1a9450352d9825e37340d480f302fa38f20fdc59d0b9207ea577c07f0471108673c8d72849f093c57741458a0213340a284209d131424744422f87524b5c151837306460bb417781ff03fa39e433f8677045e166a96bc3a913a14b563048236a5a731bc60282c318f94b4687b92cf9b923a0a6e7c69f07260f1e6e783c688eb1d946e38474a49f140c1a08698a173041492746bd9e72181c2eb8d290d7a19125d5c6010bfa0de25d3c483090e101405e424f849e42e41248b12849f093c1258afa95df300457790b896fb2eac5be84af174d3f062ec8fc0a59b182411952cb8a9612742b852c981f604624e1c49f13854b1e028835888eb3d5423a52c5855e0062859c0b7216606ec2968531090a4b0e27481a8a5830d3472052b18da6389c23c510f8c7e0e44149910e930b1e046e3878d0e9e1ccc1a08127071a0c0c36982710791063624b89850f024ac40c64f178326064426685230a4a3c5c23c52bf86ca337a747c2531f91291e747817d148d4af63008d70a3f7049c8fd83c4a09b13ec82652bb837e446a7bdcf7b1bb220ca7f2cfe505e11ece0da8133069a1ecc68052b98cce368290dc3931cc53aae0bd86a51d5615ca420c1930322132c42049858eca03144c2418d8ae215cc28a818ca16706ec8594a678a82299a8e4c18324353eb62788fac9f0b1a347c2502589e6409287ec50f21f9421e0be90869abf182c8e44d5d862e0d946ae8d5f0471362e19c8d8a93a3075c4e852b7894a0c027b0c5031ec1374e2a68dd283ab0ce40ea4ed3891a3b4a844c135211137862a68de0a56b10f430652b3a45a1e0294ccdc722f9222e21d86ab222a18ac94c888b0d9616ec4c8526380fe498a0c6c4cb03194ac628c8570831b02a40c68474a55f127c8604eed892e15c47768780a55b193423352ab814e1ec2954c3ff0855373e6e787468d1316f43444aef849a2bba51dc54d09e228ea953c7810ae14a962d981f287ab34f41ea81f29a830ac46a052a38d3e1aea56bcad701ae2d52950c4ab09520aea78ed0d90fa602b478e529f8f0e11ca94ec4fd024a0e9471687250a32396a94dc3a721b14a6635786411f713bb63b280c50152064c0c884cd1dd949860928192a2c713f485e4fb98aca10ec930868a8513029c1498288918713ec8b148b79f7222dc19988c29b97372c2b9503189f640c26d3c725024a13ec8a08da69cdb0d5473652978ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x141c8f987e10a0e0eac1ec80171cc236f49d293a70982394c6b683d2a74f0ba41e953a587b213146f68e5305b60f4a730c50709f60f6400b8013001a06e47618e61274a1302730c1051cc220029d2c5470ade1e143bd8ccb00b547ce1ec8017023247cc26253a3a74220743f093a30372208466287851d861dec6658800a74736f44108549274620043ec8339092e39729d1c78909b20eac8368dbd07b20f6c2a4880106723974247842d0856205407292aca74305dc40253998fe205dc9cc88049e431574790539f87224c1a9ccc56927321b729cec7811b8e4e6e31f83910da54e6640683dd094e294c40a8e4d10391f0e66587c325fd4e5e1ab8f86a70f0e4471a484d8ac60f74253855910994a9e23a92a69d4b01342ef8ea4a177152c21b90bb0d994e0605690e6a1ef12bc5cd4b758c7e0e8c5ba4ec3802600340608e769c1b1e0487b41779c1a20a40bb8ec30a9a4d0636c882c9d87207476187d9092e460a761c3d9270e41144084e0d8db605da6c8c337079105de6c8880d02ee20724f0c6671d8505de0bb89e11c1a141c00b8013001a4dfc8914e0d8fc20d0427d83d907b60e1c7068e2893c33864414417793c24d0441486d7270220b40bb8814a6834d043ec539583d6087a9c9c1b3272304bc720537f8a924c02228c76108a13646406881d272220446c89381272620526c8d37f02ee1b5c41641779d061f346d783d9002e004c00690ed0aa636440bb9122a6ff03242b1835b094e005c009800d26fe1f8428088150aae278c1a08387142620b477381872712448a9c9c6a5070e3b4a9c0c3d907ba004c9c0539190222074406882909264b429c7c7410706457a59bc099166d4e362ad8a16a71718bc99351838d4a13ec8c15389837634929c3c49321821e046e386d4a70b172c7658a1aa70715a40e54ec38d7236bc76153818aae118c9c084649c330f641ed850b1c314e06317809aa5a7073c0d74cff89e233fa165c2cb25a54dfe40a90db0fb13c863558f20a6fb1a7c9bdc3910d9d4de61c68e64a2d714242604f218ace060479050e18cd236427ffc555142d30ee2848c3a9a5b45ac3df484793c2211a30bc53b0a6a13b22fbc5f70b4e185c69690e0960318545804ffd8aba37b26acc6291ab129ae0d091e88ebb0334535447387f20f8421b8fff0eba11ca7f1c3391dcd395e08b8e569f731a943678dc91d3939ae1bf93069cc3049c7304dcb874640826c5c21b1ffa088a663c8f31b7a0e7447a4a03940642e448189011b163f8c4788cc711261b6447b8dcb1fde23fa6e5c4a50abe488c47a86ab1b7a060466788f3199a0dfc6e581d511fa124c47c4cc79b161fcc3fa8fb911fe14246cd86d9198e446c1d94cc78a1237340c08cc725da39aa7dccfe311e2157c7dc93778db223da7dcc66d0a9213ec19e8391264a1a6408287ad1d62371c47c8e830da61b3c7aa88f50c761a7447e81811f713f8e6c5862b0fe61fd42af86d911ee3f8c67188f525f6224c70d88ff0a924ddc1a483b31b353f8e36c88f71b16198433e88ff26f2224c7f1924ea6f315241aa93778fe61fd45238e4109aa23e47aa8cf511f90cc61cc83309b1704ec479812f1126048c26c855f0db223dc1c689851d3a331428b88ff0d9e362c3e743318662369274cc3a3233d280e85c8e99120223cc47d84fb027636f42a588f50d4a0e745018dd111fa126405b88f91bef06a42a08df69d3342e448088fb09f6152c74c88f50746467c47e80b7149613a4244863b1c3f387c3694e9991f6152c27d86a50732374424c8e9911f14dd63528db6a6e71f443b38f94a6e30fe49584701824e014c28083350e02053a9b7cd6108611a9e33a86a6a6db1dac99650b98dae240a751c5031d4642e434c5149824a45227e5c10521e93cde2a0846286631cec093829b066137063468d8f85620c9a61dc1170989260e33683331e6d26069a28dc092ff14340db87a092f71b6c47b496382523f2c18148ab8db6258c455897b11ee1b5c003497b91ee3bcc4bf925b0ab215544bd890292ff236c7628ec706fe23cc36b89031a4a0cdc7ac88fe92fb0cf471c497b91f623d487688fe92f304bc1d981aa92c71b6c47b88ab0a1a1b5c4c1800712c61e844bf897906fe0e1c6c7897c92f3154c8908e351b4625e44c08661269122ae61d88ab0db623dc1a08e4f12fa1b5c4c180072606258c6de897a9c9339243684c3b8a161b6c47b86d71a4a15ec44989030682140c47f80071dce236c1bf838d1baa23ca5b9c3452641147e28f84ce96972d2c134827318752d2e5b9826716953f060ec81d70439351e6a38fc0a0c712ac831417382e60df29b5c075174d40162af90049f9f159c1d581810a8a3f3c1bc4f87837e3e1a9b4c06903994d9e6078b5104f2308a4c3c55b130d4d965d380c280ab1bb402a5363890a19129b0c5b107e14d7e1ad82bea6bb14246f6535b977209045df53598d262f3a9abc0331df54d5603882a18012026a07bc0f70541221622580d911094d4e44f808b10a94d469a68ba1a6a22efa571cba115c608f45704ba1849208fc5d0535195ce08fc5dc534f8b2218e29a6c23b014519c632e82bc8ca303dc32882cd0ce14d2e0e0811ca693045c6b95347824e362a9a2c39323c54d0e31d86d2a67f0d0489f52459e2613b223bc3f9092a11da78cc63f1e31265e2a4854d132d) (ReplayFast.packedGroup 6 0x121a9efc08303514f7621d90d0a7b735ec69e8ffca7b334f46f653d79b4e22529eac101030d35ae0808d6aa7a7003c04d53d182b204629e7c4df09ba0c9a9e6c05104454f2e06e80d115ad3cee2bf8f3aa793003c04e4cf78d3e4aaa05cc0b919ed485e2af9216a78f15746714d038262340a9e2c3a3260d381e0bd8e06a787143c6d853c187520d340df83d2a28b18bc59b80991a12097c3818d5f22894efe1ab851302d14ef61c68dd09d270a4c1c48e92a7771c1c75181051f0d4ee61498391078d26660908ae305dd259e11a8fd1046606142a2496592ca259c1ca83a112d1259e4cc8966a4df05ec1c2926e9edb0fc450d441f8a021d7c3838f6d083d2a0603f80c094e729cc55b8b3101a22f0a539ca8101aa03745394a819502034c59653b78342031a9dac5a319714ece2af8468a7630ab432f53af8ab63332187c30f09d9211e4238ae8a75b19fc6f953ab89de35e446b50cd8a7e14bc86653a985a2474c16553a78c5e026423453a583fe0caa8e7d173239d4e8e0998d4706593ba69768ee8a743176419644f789ee0b2a9ccc3ff02cd2f4627d866917a23eaa6eccdd910654e0e76788a489ef056c637403789ee00da084c10912752e4e19f81090cda2e4a9a0c5b10b5e37b2960c1bf02664b02994cc2304fb09f462c531d8212229298ac5051af14c0e33493029b4336844ac5303867a31f297fc5091af14ba60218e028c6b07b412c825b0c6a02723a0c7410e8d194600e8650a5bb12ac98e4f5f88763d7a924c34902dd478625484a523c1490617a86c513f5486606d8f00a3ff12a42528680a3fb0d6c69051ef849a293a8f0c6c50d01129e0ed84a9094e18042dc859aa34f0c5c76d51a18342072a8c7c1a1077145d626d84d10861459601880d100ad128625284ab02350f8e26891a686eb0f8c1ba84a0a28b156c234424798ae2bec1238c22a27707c41775139801a004c05e5025820a4092825d2b3198937666ec87a6973b143c0378db0910b105c4424b9180fe02f2368c3c90f921b42168cb9120962e141688b9ca0eb002c00780bc86d70db41b550558036036402b4d638d1a358a571c0fd0235090e57182428f2f029c3cb4dc99b923d12826c667246d3f8e20c83e49faf0e4c8a24fc780424b72755c3851d55222e2af888a9c5313ec71449c7805a271a7c3c50325fd29ae03f8a6a9f0b06249c14bad8b4a2eb267fc33320990b362a58cfe81ef0b3407b4f7f809a4ca278ec0e523dd3bb622093149dcf194c9744be98d5a2fa25f3c13d17cd001e359800694cf14e45334ec3810a486275dc293052223da751c127231d398688d90549c4f12a48ba4e198aba4592445c9e31115263e27a898e93a30d1c4e843d58ab60f52702c12923c1284e2538a129b9f15a489c4d0981324682677c5511fad2fb60368cee97d31a348ff4be780ce49025f2c55d23f92e0e3668ae19c4e11da4e6c21d02c6087a0f0c6ad1f0900a62d1802920ea07824e3c5ab1f8e07424b9c3f508be41fc7e2485384960934570484d8ace151426f81aa9097076c009807f1a11211674a8844908f2fa42268be4908b06b40bf8230907f165c15e483d92ea199c4b9483b820a3ac23dec11f003204c43de483983d60d5410d481d8e261f5490047ed869a04cc2848f868fd70d4c2c98597002616141d490030546285c1b986810fd30a8c4e58234833f0e9c78e417783d63dfa02dc19f105a016c4148fbb02ed016e36d805b10191f0e14a8dce80b71f0c0cf93a102ee165c00b80130b0a003441688290fd21fd41c992151b2e1f3c3fe87eb065e0d0419b87e100b63ffc15181eb0d020bba3f5c82d0ef61c1c3dc88211ffe3a8c3f047e9905a1f9e1478dce8f87067c27d8177105a203492490bc833f067c36c880c833f1b5c9d086ab02ee20741ee84a7105213ec3e189cd0726491c0cf81750a3214942a28eed1ba21f843ec855f108d067e40e819f02ed1f0e41483930ffa0cf48ef419fa7021dac9cd4177a74205dc3f88013001a067c6de88391ced067e0cf86db1019067e40e87f10f861fa40cf8181109a20741ec85930b2e005c2c685850c8a3494340811b0c7e2f9c5f68b83095e1fac429930310751f762e582e91435067e0c0884d0376067c75d87dd0fda1f9c19b8e048fbb1f7400b8013001a4c0c02d47dd801a1f7441e838d1c3201c44e3884a907306ec06047e98fe2060442687c30ace44ec27785051cc23aec3c48ccf0fd2211441c883f06fe3f8a75dc1bd101939863f88567227615e43f885672276141428584ef030221343e1881d199e0dfc7308ebb10761f9c1a08ee69d770dfc19b8ee726061faa730c7ed10a620f442584a3024e18fc1fc84cf0f9e1b4a3e1c7f10ace04bc9d081770a1a3b1c89d417790521fc40bb87c3273135b61978eba8f871f0c6d588048f871f0c40e8f57102121466f682eb0981213e16f82e1098d1f6e08c84c68f8720749d083ab1ada19843e181b90f12136442793a50fb5213e1d581b920da1e2426c8e610bbe13ec1ec83db085a0f4c072832f0db24ab434d87b71bd6465c427866710a139861ec83db08551f6e790850723e51f0e3f08d6d0cc24e8427d881d07b2005c009800d1d8639842838df11bda151c3ed856d0f0a1dec38387c300b51f6e24b848f0fb539866b68017002600348918667268135b69d093a31e42)) (q (ReplayFast.packedGroup 6 0x256a9d5c6d912b6228c1ce931088530eb440f882111b109764a98f551289057e04c81b3085203d40af862f166e06cc758825c885318bc0978b37013206cc2144e418a5e14fc23244299c82097612e80f501e210a4880864e84bb1c0c12e522987a22f5a3a0d3090e824a2a3bcc94d0ef224bc9d5893b278648a4436829327d223ac1c8924b260e0f244ad833d03ca24429f4c86d0ad206240e6922d0f024abc8048944a4534f0c91488eb279f06cc6de5229a75624ec1c793c3103e208427d9307249640c44ad855f0c560d3c03483c5067a24448778ce30cc21a542ef822304420bac91481fd0032025423353c3a75624ec4908389267a4f0a9a1cdc726854f0e1c4881f104221b427d8337247223ac0c0812f0366373499792ed014a02dc4a9939b0c7e435c81987cf128a177c3bd850f00d610c41fb84db00324ac487784351222294c3b4895aa75736ac36c88eb1f76256a921c61d24854cd61c4903109f6481a801c62b0abe432423148c58e0634223bcc94d118a24bc451877912760d044dfc39123bd1de645184fd0db2256c95090bd0f0a1dec6de81b91cee06041d4881f10423d8448882a320060d147f88d0b1bbe0ddc4df81fd03fe343499191130ef216ec67052a1a7d223aa466c0a710d9231646688c4a463025400c48c59242231483d895aa3f313a479f5161824e0ce48b048d98372366a462c8c511b147b60dc917a918b15a446b88c49f630f445df48c59dbe2312466c94d0db2233449d892111a30cd47d848cd918a2334468855f0ad218ac67188d70cc20cdc1c692769f630e3427e83c51f624bf2896c86d093e460a798c3a31e6143ee7f883a91bbe08a404e89bf87520a8c9e789bf1b8a342c0c0813b06ee176468693230b6a46ea7d8c5171f61430603593c29e330cdc9184eb99b860cd475c48359456093a418c3ad1b3520be69c88508fc70e9c0568f18860f155c6664015802a056c08c42b78ace0aec15b92a10cba4cd20d6c0b727d6505c0d68307023220c43f1882f0c9220d285fcb3b05aa2c9a41ac0b71c4520be2c381db0b2a445441780eb04b219243628e170c7120be75680ef0c8e385c8fb862d01411f8e05b93eb060e20c40d690b30fc60cbc85f8835105e03ac75685df0c8e42141bf8e28905f076c81d8259105d42fe05b93eb060e20c43f19417035a06e41ac80b727d6262418388310fc6360c18686492109360e326821e9063075c816898901dd1f8e18380b727d61f8c09d8831043a086c32389890912139c8964831816e0c1c9f581d9131244bc07747e3816e1b8c183941727d61f8c0ec89890446191c244840504091f8e10e821b0bbe01344c488311b061f8a371c6430dc5388e9f58e22860f0c1c815c1d703b62fc412d87f2860f0c1c05b93eb0c96388a734c3411c510c1e0d681b9016e4fac3278643060e39a48f690c1205539a618381ad037202dc9f58e69217e43060758989049e098c41750bf816e4fac0d681b91cd240ae7568223035a06e4a0b80b727d647e2734d0b303ae43ec36e43078c9e190432181ad0372505c05b93eb217e39a418381d7205606044c381190032430493c4307816e4faca0b81ad0c9e190c32090bf1cd206e49d580eb02320c1a734c1b9016e42cc8f693ab01d63ab473486dca75703bc12782630fe6262285fc0b727d642fc9d589890b0e166434353ab816e4fac0d681b90c9e190c85f91ed282e3ab411191f9a3f20d62961cc2b04d22d8a8f6c0b703ae40ac2de89891cee060468680ef21aa47b469e50bf816e4fac0d681b9282e048488a8989060e43ec85f430798de0b4410f830706b144560ee81d718dd43ee8158ce3003243062968f52a17f06b40dc940ea05702dc0eb908b23f20eca6bcc26916b50426084889a965712648604837893222720d6d417016e4fac859902b165613a409d84850a5a14fc2a081ad222a0dfc1d986d90232161c2cc868303ae07749d58c6f106a399441b4b2b816e4fac81592c3282e42cc0d485410232121426a81a90a6206bc2cc81d703b242fc59586d91af222fc87d50bf83b6075c85f9414a82f02dc0d9812f035206bc2a0848509aa4e5c2a0848509aa446c5955415a82a40d436e54158c922fc43f95413a7d626240795411a5ca15baa07d0b30db950367a9843b28054b0e05b848709121504961502b816e0064844902b1ea5502e6028c5b04922c5aa04c50902be499aa03c6530d213e260df83571f1150161a8902ca8070024050506580661724832540189aa135c2ee4c35986a09dc5a453ff8d560dea9f5c3dd27d54ff65d293fb977208f45df53f987b60f74241805aa7ef311c582824d18f135461548d50a7eb0f6c1ee93f100b54fce35592cca7e3120c9f7cf391fa212129f6cbf7185208f462353eb87b6121402d53e9a61e228a9f3c011014125ae1ce896aa7cb316c58b823f186d4a062de820b042a075c940906b154a1f046b18328a7c7311c5c482c5188528c629f90d11d69276651b8a31047e2762123c24727c64f9411f8b12a7cb30cc9f1c24d04822bd2605c26f18154cc62529330a7b7166434680190566197a83ec015023d2eee005811e95cb2b9403c885292d70e9c4b54ba9844e0e746124aeb8a124f6a572d35b15d62b945e34aeba6b62eea572c23d1751214e5728853175209245754ae5974641f457253e1816e) (q (ReplayFast.packedGroup 6 0x1d0295bc0a30ab64adaa0bcfc504c550560f589cca50f056c943541182b2088aa07cdf51a7107de315864e825707dc09553c78c5a4f1a095c12b06054fa60378cf2a6db4db436753df8556272a782c661020a3c12783cf0701e54f0e3e7939aa76b3e0c2164d1d866e347490353ab887e3e429d0d01506f14cf67b391caa6470e4489052d78366366a85dc48f2175258e1d28962a58b0d1c991487b868e4b5a43cc87910f5389e2cb8e269a6f025469b4f7d83663df28ffc0e71eb93f8e2d08fe2a3f7007c9da51e181ca3d728d2c5b523c145fe2d791fea07b0b848d24a6b81d229aa5d6c021175924ee0af893a94cf14cc533500b9d5a4b120a2c4ff028908be1a3822e9ef70cf48fd4dc386a245fa46ac39126791d8e27288d4891b12343b1475da01640f4068875c90a73dec131475b8146214a39cc68f1ea11c2632b92fe8c7b32fc04e451da68e0fee3a587cf006b370c28e838d0da60d041e481270a064e6c31e827106061ce439987090eb61eb479480351376493c209859f07f505ce0c085550a0a158c25282a302760ebc745817311631ab44584f5189ce1a347a85393867a3a120b9c1730d1e4e829c8c185087e210a924c13324914e063bd8e2a90f30cdc19e8878a4af19fc92b53738c7e4dcc9cd536985523bf2996d23101dd472608991c8a6570c1c2028d56885318fc214531b8c56420e8419326a5e702943c9460d8c8208ac30641958aca1a3c0ca52a7892e18fc95345718c7e15c2841c43f21060f9c08992f29e4f10dc79352d99c361b72086c265175d008e011810c850f07d414341739a1a05cc2cd52a1838234925dbcbb724353c9e2468f26a0af0dcc82b83789d730e3475c505f8f1a1d3c6f24f239a1a3c8a2b8c48f0ae2417a92ac95f035915c63c385708e5f1cbc2bd447389e612342395227a5da489a462cb371de62312919c55725111fa61a387e89d2f0d241d94dad9b5a01a474b8ceca44f07040978dcd2166016c00c4f7d86aa01a47be5213868e484a8cfd2ef0359457e90b932b200944ee77690d124493a7e74f82ee840708ac114859b00321a3c101512d8cf644ea88ec50f2465297e9b4922a83f304bc2b38fc303f2297c00c4de5872237925dbc27726891f2605b932e87870f0c3e4939a94bf297c5db40e1893603827afc5571ebd446e0f589cb1d3f3a7c17650e187123792811c1d903ae086a396c13d0f82355c39644b5a04612d2861c1ff043936b61aa8daca05315fc2f791aaa027155c7754e9b97022f642578be29bf32d446fc8c229d2704e48944e0799be44049ef4da18e3e093a17dcc47189e0bec6074a5f8a7a06a2397c53103511c0635392250c36338a0fccfc30176006207bc2930a060d041c481270e020f24749921d0e8e1d2c399877b0e0e0c0c4dd902903f2167c39780f68f3318fc24887988e5f404c397488d8c5e193a3ccd11d1e8911de3528e48885302ac23b404b8366446c26a9227069e01a40998dcd0222366c3cc8019062e02cc025425d8312071c003415f911a097421488eb1b5624bc0da815f129a154c3508da112421b6c4ac84fb19fe24441a98a5f1ba2127424c886d272225126d0c25d085223ac67bc1b5069a0eb41e944298db210a2306c4410c1910a6703886d12b610a467b892088533a6c4ad825d0d3e430c21489110db619a46d050c392b60e9c8af4e9b925e256c1cf86db2259381e12e86db12b2256c0af894d1d36381c4a2892f0932430c3c087831b8e36bc8708e151241438612e81bf02be25342a9842921c22442703c95b233e381c490519f92b61a8412e815f129a154c9608945073e13fc36d916912b1457e12e81c3225b4c1c4ac50fb8d1a0c9a7bdd06104b53b4e09881709cc349540794e558932460a6dbd2b3259536b60f58e6084bb1b6c12e49a9873a3b4a12ec6d912b6228c4ac84fd04ba36dc4d48edf124126a627e815f135224446d694109b6f4a844ac4dad8f0a1dec7b0895a95c307241e949bda60e09d47a249a99b7a06e41d58ff105460d147458ed713961a34340858521f5208629f854106ed0976410825d0db226a2446c6d912b5097612e888c919b06e41c0488d90421b644de4821925e256446b882114be3992410c8a302be25342a9888d11d62084436849d230520860af894d2636254c1ce919e8dab1b5440ec63f01562b823bcc81d265910a61a9932082bf1b6c223815f12b10e061d68e5483570f3c627415f929a1de412e893b07023a0c3e98deb02be21b495792d1128a125c287806f19e2254a0afc42911d6097449d8e830faa1d3c3e68e3303560e0409983870d4a0d6c0d9815f11fe0a3c8af83c302ea0cbc0d49393014a02dc4a290d712a510a63c988cd04ba24ec741817b1ba6256c3e987110f9a38cc0bd83870d4a4e048af8953228623fa1c0c25d12760e1c3528db7114506ae49084291146097449d83810d4a370c3e687d31c661c446d688eb03564cf443641ab825e1a9449d892107020d6c0d9815f076623fc0d5817522bd10a612e893b0d4a4bf212ec25d1ef623ac9d58821103e1b644ad87b3128a1534214912c9ef71b644f4895a84bb4eac36c895b0d4215341ad89211ef623ac27d8cff12220d4c0da812f14be374412e886d092e127c4a989451f86143c032816d0222448a12ec1b5103e20849c992d904b93dee49086d91ef6) (ReplayFast.packedGroup 6 0x3f5e3a392711fad534e453915311dd20c60dc8830a9a313c476f4e57825e395aa67c1db1fea1eaa1cdc17b07355336283806d17da17cc2199394a9970d041e24f859f0a001a9c7c5190a2e4e3a508c1891421270e4e18928a613014c24f814487370e6c9844cf999f220caa64c76d209940e62bf9038a98f1a7c3528932a98b0564933514da23e255a3a4c7492299530e45380f7124911de1c38476a98300fc67454af8aa252ba82cd05900e152fe099834f02d952c677586490d151d26a588748a97b03544365059807600fc68c4a639222365c4754a579d0e52a24f0c0a716591d4652b81648287128c2a88a630cce12d47fd89e102861efc3e387750ea24162632c50d1f492c8e0cf89389597237419988de935324541998924934f2c8c56580d718c9268635289a891a72684469499d8d4a26724d0c9a7066226825c9c9151726229aa5dc39f074a245a6cacd9524c152a61de94a8a5fb4bf44304307860e2542187c311061d0fae1f58f50a97310fc04b9232a96f036c5535195874a4652a5aca1f296719249fc4afd98ba2bf406c8aaa87870e441e14a8997d62f2c06e8a88a96336bc824511982664462a57c553129912d627a86670aa212d2a56c8bd122152ae42d8fa910bd45267438341229223ba568c0d915a152a6453825d11213fee2a88ffa9bcb48b43a38de4a94f38d445154a5a94a0d0407b9151124952969dc88a6a947122424384d50a5a15eaa50c949270e2512a4fd0b9000e236a531c5510cce13d4531549b8836376c8fd4c97956a325a18ac57f29350c4e1898314a93b16e412b8638a937162431c5499822a35327f1c0211fc54bc607292f0a92b4f4c0c35493985a2e1c2578c36992f327c55b8419192d523ea49948f2929525e11f8b0ea5df04d49775493a9262b52a4acb51019e314aa46c601291a1e42a49cafb01aa2c3aa48c00900e1523e06d80cd16cd08ce1d482328493287451a824913ad52363558966a9172b7458684af162d519ea338aa915f6036462942bd86b60af28ebc0e723ad522632991729bf309445154c35986a37e28ebc0430342475aa43c1a124c53beea2f8efb155152160e58bdea83f08ec11a4a5594aa507aa41c0eb01391df62ce81fb0bf21df2a40d3d302320f52a3fc07904a2026a975c36525d551f62a2836b0106337a9b3c05315053beea3c8c528e431c8477d47cb80761f2a5a4cb4926cd437e0758bde9f3308ec04d4f378a623cda02bc03300ad1b9629786e49aef14c47cc4bf5a48a35da15cd0a505712e3e21d90de956b2e3c64c841b15692e3e20a841715710b0e1618bf5058a2e12161c2c3059e2e3a122cca1185e09145fe547ba35a3cec322541fa83e2beaa3cc0d316a151b603781c882cb05940aa84eca8cf51b4a33544ba89624faa3bc6b12366475432e82f103e551d611d8232a8e731ac5fe82c9173149162b39244a8e33c4c0d84c0b8ba619125a4cc0b169209945a2546f8afe1912605c269181551b606e80d7161d196632c8616a6c744043038d5f26c52d6659d8b5905922c9aa2fd45f156e035453c4091843a175c8d5408f8f820ca2001c08f00060242a35c2411921015e00d8056a8d3199c0af444d961e32842268c96a8cf29bc06d8ab694ab4f2c53780cd14f1292606e8bda93f3295452484af13f130d661a826b04d22db2a32cba504962f7aa31ca6b17bd023620a808ca8c3102c1f8545f81ba03445b3545d819202f282ac2510e3d34ce0d08f1c938f058c0e746ef80862a0218ac31509d9023622489c6800b006c37b86ef000a0232013c02701b6112c6998090800b001482a451b80da41142f9851aa8ab5154451545b815624e2a2cd459124e0e5448c544d87225132a2cc3830712245a4b8c60915dd02a60548875015625c2a2bcf5912a151567ac88a6a8a7029c056886aa61b0e1c3528341261951468a988a4a89f36142a2544d873a249a054c865015224e2a25c667127551262a992a29a9f357c6a754478c121ac24f0c69f13c125be08e897492db25b44b74ecd8a1a04bc76652c98476338c36592d517e146e608c92c9237151169ad8bdea88709245d240378d3e00daa20c15f087208c4a218ecb1f925102a21d03b225e2fc2a20c66d25094cde1d69336a87f06e46de534f8b064d3aa1ec50902bd50ee6bd8d3d26b94ac61d380ad256131b660082c318d938de0da812f1c6d50e681e9090a86f1b644815229a86e0f34914519383562efa384c5090e1137ce6ab80191a1a464a384c7091be550de5e783cf18e1419e04c80f08c7b129431e4ef98f12419c26c8ef9212d4e8668693a093370e741d1899aa86b0eac1e9543387564cdaa18c0f9212d3b5e34682b11dad4bfe9a387ce9ea33d448c6511f8c7e1244055911ea56318fc95852db8a1204cc97f8df30d1a195c1934a178a12285c96d4bf7988e09245fb53a58d1e4e92235c55b08d54f1e33e93c6a85f07b4814542d866e1a6a996c43b1ea64cb2a15c2a3223539660f6826294bf0d3c2848a5f1cb144ee2af862b08764014671913b07e54f7e33a93dea85309dc7314f9b80d610c2783cced1f363c1a206c55f0c5640145de840ca84f07d410e4cc187c23302a12c62d19c50f0e14783c2a847016c05b93eaa84304441528efca83f2aa40658b50a83b05fc0d8541b847608f47e48ba4a8331a4c62a47418706)))) (q (q (ReplayFast.packedGroup 6 0x14243e3815f020a12d21b1c36112460eb4396813b274a19a441288291dae39dc0c08dab2742356405288a50bde07b4281833f1ec2098c1119021211a1ed4044804d04ea46221b0c333202224c46d594fd114906be140854d06c606bc0da883e835f0d8c396836105020eb409d854d1bae06bc6c68dd520d2208c41fd30b2a21209e8b8928e90472de450b815f0d3e1f1c0828a328f8f2de441f94be86c71cb41b08281075a2de409d93a51dae06044198e7b0f021ff46e393a11ab23d142f78fe686c30a04396836119fe1f1c0da83628f8f1534a868ecf2a1d0d8e2a6812f1a020d8c4828907121613ec1cc849f20e50d8e3348ee524f60ccc3e3891b1bd637821b0cdab260e0d841d1890486c320cc5e88785112e1dec7b04281847637644768823104e244c34f86691d2224c41cf817b0f4a45f445287cd0f9e38cc6d7877b06c20d8c6ee8cef05020a742fc855302be183c4a794ef128e13fc34a859d0bc234c2748cdd912262094437882911da3a443969321075207240998d8f274a07b419381e1274205d43bc4dd99fd627a64f48dd92a553fae748872d26420724396932100220ea42a68f411f7604cc9d287f111ba4a9c6c788e9064e078492a4d8f82663fac34291c91b1e088c0318159262e14bc96d4d8f8bde3b9c6c78ec89fd70784168815922cd3d067dd885a9d231cb4a9a8e15924623b44898e15074a46547a083330f9e13fc39b89471d2217cc7f54acb95965402a9ad5351f76237aa9ac54d17a213ec71688dc93b717cc4ed4cff99fe21baa99c2f501fa0bbaa98c86110aa140c4198fe98f0a3fa44574cff99fe2182a90c92311da24c482789129bb337641d395209be73a2c0f68df299ff218c67f885eaa5f0e8c36793bb0f9d54b64f481b510a94e0ea9581b5112a22649c188a6aa5723b447788dd2a533b3c470552787563a2c68693a1055641ba9c5d2af259633144a489512716057a4f5c10513d5549698588989fbb15347538929245a3f72a91c1d502bd546ea8d890693d3218c42d887113d221baa90c931260e24ca7fcc8ef1ff221c2a8cc12319a9361e6c3809c9c23199c7088f109cbb14ec75a85d52489372e2a58e5c93cb152c7dc47358b0207b44f2472d8e5a0d2c1a8805106ae1b6436d832f2a32140c6e583310e6a40326e5c9171b9624caa8fc829100a200467f882caa3b47dc88a47358d421b6c28c854d1246049c14d899b0e69546e75388dcaa330d441a58357114e229444a889919fe225aa8bc8ed1e06248aa8ac931122e3af447040118022075c0ed91bf013a18bc12d5513873e0e6446f5011873240442659020aa23226471289068663249448a8331114d543e482889509fa3882a86c933122e2f4448350439266410c4834ff3924a3fcc48b545385ca49e25bac85b10c221aca298b74aa170e9c46e55099eb22452a83c3a31eb121ce1d388729b33366434b5505a78a225a192c69f0649540e47788a7253a2492192c667064a1ee2a7dd4fb11dd540627d9020a9ff20cc3c08dc724023b7c46f54fba61e229a77ccbf9059231a2396c6db117e3be40c083ab29f61574355872ca9f70d5c028834b065e53ec49188a512ba53f62818dcaa9f70d5c028834b29f624947128896a9f70cbca7cc3a324513be636c835700a20d2c1978ef91122237c47688ef09fa372a77ccf4109f63be494e8e2512493d0649188a51e82257277cc897232a229a396c37707a20d5c1a88ef9117d0c9e74581ed207a52247d7872d064d459e11185ef1d91430e32690c31ab13b26745864b0c9a17a49fc859b274234341158ec885770aec16547eb9d16097c114822b0b361f049d2435386a6045c8b387eb045d4c5e7459316a9ef0f441368baea81f0b7ca0784c4a9eb0ea4745822f27d64fe40738649237553ce231911308c93fae0378feaa9e339e417a54efa71a420c8fb8df0a9db0934629523d931e177c73080f3247a08825b9c1c916e550ae1a282a31d3e0ea46ef942b27ea21ea996cf932659276e03789daa4ab356430692548a27144c3c54ea9a33e101475454eb875e3a2a28dd15b0a353ba609781b31dd1538608288bca54f02ac9534979836625e26fbc0b71bed4efe983837f07a546d6a70868121491ef600587bc907f4efc41f91b4a9d306d41c0434d869a4cda9d7c3d1044545868b081f5116d49560f6859aa33f12949d75091a1220dca09ad19f09d204d492a519f816e37348cf54e783d60bcaa72c0e9039d505e69c94169e9b0ebc7a650fb854e43eaa71c58103e2279631489e4a9c3162c2c891ab0c9a2792a62c661020a0bd2457c7850ef60ce479685df115d33e62a68cf8a9631424a6254958aae52c298dc07729292f4e21f8bd2a117278c98d5089a7d64222771d3eb211522de19c8ee2916722cc45b54df84763aea306c6af0c193e6e2878f9aa9bb1b6c9a5540da81a0a82575ce1b15d54f6e22f8fc49487290c017420383b6080a3dec7bd02314e460089390a6570f6c9954e1380be384a6b5c00f1ad515c62a58570918b3494462479981561e6212ec3bd04b9165e2cb93daa62b155498a4139875607ac6c58d5502723cfaa6dc43b1ea63aa466654d999d63d74775441f883e1e12a6bc33711e53f5e1c98fd6a13f427c7948cc50ca1535631780991aed4c269848928a83b057c95cc69f257149c674a941d0461) (ReplayFast.packedGroup 6 0x2322116c05501be06fc7358a24826b07ac0348d5501e5015636d80551226015409a86db0db2257209ac22d026a33fc02a86db1a9e1f1c498422d81be04d402a86db045a0d34452422d826a015436d8361124504d636d8055026a353c47683a7045904d609a80550db6229209ac13501be3e2408280550db612d4a90943d257504d606f872d00aa1b6c36c93c11c29015636c8983122a15344c180df0e5a1a7c02a8905026a4cdca8d4135930633fc7dd88dc80ab260c02a889509fa037c94e88dd037204d44878cff120e0e646e88493091e29a24c1c05501be1b644c189951266531c51d8acb037204d46eb895729aa18fc85d895095971b64a694a3b93061b644ca80550661265606f89830e5a2654a94933700aa260c698882789f6209c810833f113126564c180550cd215341d38da71a59260e02a8e7b027333fc36c94fa80ab1b6402a891501be1b640df806902720dfc02a925f132a3e34485890d09f61a7c8b4405581be1b6402a81bf0e5a01a47c692e324be260c499894912a220b427d854b230a12640af91591b1a23ba4c1c0df1f12041434f89832576142451d815e9307037c36c81bf00d2497c7c680550db6547c4c18d3101be1b640df872d00d24b8c7c48105159622f46c6815e93071a7c2a694bb1b1e413c199904280ab015406f86d9037e01a49e092e324be3e240828925105a25444c18e9902be255c0898f0680ab037c36c81bf02720dfc9e08dab1596153406f81bf0e5a01a47c68f8924be4f04a1783f102720dfc0828141019208ec1de869f117a057c28493970246363c6df83330f9e1cdc6238ab118e60c0c14b8033004201543934d8f9236247427d91689a5b22646968ddc9b1b04bc7d04d4f81be140c27f88a51f1a251a1b0c6d906c225726a0c8dd22ba2252698c39d0746245a565c8ef15962372680c3a7073a2382540c89511ba454c48347a58f4a2a0267fc0df0e5a50ca677c18504524ffa392c1250e4a396a661d275112130162ad935c970b005c07e808e96f713ec9dd870d0f0a36d46614a8191ba4f5c4894a699216456c4864a3384e2305250bc0a7015623a2503c2a5064527ae0f68d4093b704cc6e082a31bbe43bc8968202935322dc2ef942681bf1b6406f498f8a0608b23d9c0a7074e2d4a116c33f204106be91b94c51e2904e639683d281bf1b6c06f822d12ba04e44998871105a20ac0d7872d1ff21cd4739813b075a4c2c3e990fb274a152c6f5859b12a210f49c5422d81be257443881af0e5a249411687b3114d08b606f8139126606bc1b18ff882731b6c06f822d114e21c40d7872d12ba1ecc09c89248f67140c7048fe9129215ac662952312a108b636d81af01be257409c898e835f1b6c06f81af045a229c499891513521cb47fc83ad067e0e74638422d835e26a406f895d126621c4416882b09f63fe471b87b30a1225240af849f073a281a0d7c1af01be25720d7c9a9035e037c48a872d264242540e48ed707522de409d93a501be20b49d081ed114e39dc6ac85ef1fde08b412d822323a2057c540898721a506be4d480df035e25724e1d22d0ed906be1d4872d1b564c8406f882d10e2245447781af137b412c0af49a981be24944d494f8931f037c6d58a6886630cc449948739a9e08e241fcb8517f612bc6024823859637a416847eb912a0ce448247b58e06118c12b8f908f4f2084a7983728f4b24141d288dc8f3f019c8ce47719a1a355c00c8377056a4e8206fc6db01bd1bf60318ed28df70e8c43946b782aa380a193c3db07ba016c89c8484845b39643f541af9b1e06bc19381e0835f14248e48133274a363c0f68df31d9207f4943927c81c73c443e7877b0e0e1cdc8b040df835e00440f5872d01c61bf4414886f01be24c439a8e73073a1f3c3e8877b0ece1adc45285030f4a23b409d83ad21f64e94861859b04b608b4303810b128e3dcc21485df12aa384434a908502be198405d94f08d6f1bf40d7801101c620a443780df126239cc3e9871129d21e9c47640df8d3e07ac39682a3242608bc94a866102be04142a884f52236263c35b88bd0eda1dc42ef860f1b8e1bec94991bb1e8a01340448275050a037a37ec0e3035e1cb42a681390f3e1ed409d83ad21f6549428190bd0f1a1bf43c08dc702721534983882326163d1431d9307002207ac396880521860a144de810b1385208e1ce88628f6b07249df479f835e038c09c854d028253a44ed879f2a5a3a743c08dc71fba39cc470479f83d61cb45128ebf06fe057c39a89eb117904e600881eb0e5a0ea415192131b8a4a5433081050f3e057c08b822f1162438c33f805b1d9233646e140e3835e07ac39680e302721ed44988923114a0e646d281270672403c3e786610e6e38bc17747b58272038c2a68ff320f6549209cc0e3035e0d8ca8a951701c606bc1b1854d02710d8e0f5872d036a395c39a91b482735454a898fb881c706bc1b180e312461a7c452872d2a5d038e1b181af0e5a038c1e983ab0501038e2a681eb0e5a072484a9531027240a402693071d3a1e043c68dc70dfa3d1431d83a31002549c14292a704ea247c0718403093a1a2c48e436386c621bc491869f1b564aac47643639b560a0627d94fe835f0a0439681af105221bc412891306c2248c1b189310f6a229428187c7867e2dea3dac3ad027606d471b8d8d20d2)) (q (ReplayFast.packedGroup 6 0x17641a7832886a70d3c347813306a607fc194435383fe17a434781330656122c23580550ace27d411089cf00d20d4c502448b88d60154316868f0266097c0ff93a513ea0ca2235c4a50a1204cc34784ed080e17642e7858f0b1a162c70d855d069e0ca4110806908d6122c08991d323461aac31e448b82661294284868f09da101c917858f0b1a1574260926708ae468c08090a888d7142409984a50bb20d3c3478329274a18b42c585891c36097c1b2878f04710d861b080cd01aa2c221b0cb5f01b62b4a1a9c6d703990d361d388e2868b3f5c89240a38696028a06fd1e51ad1028e36c80a301be01544998345075a4cdc438856712060a441ce930b175228e42a38d2b04624b347ce4345868a037c05194d312650d1667b80a301be23bc499882d10563fe48be92c10fda01a47c487cd0fa625240af810519fa37ac2a48f151186431c4a8891512ae0444996413981d24fac4c4413587a2260a051c6d901be028ca1f94fb2782028e02a856901463fc409a8b731c36057c2788549198a1e0c67e942a826b028c02a8ff10ad22dcc02a80a31fe2037c1d48ddf068a342c93182a31ce21af4410848b06a6057c43889570a924a9a051c6d90752037c02a856912062454415834b0272229c09a90950392159c09d8e771dae4e947f7833f02be0d34051899527ed0d36252834b00aa0d349f6875b049d04d606f813482730d2c06f882d105621c402a8903075204cc6d593a51b8223bc09c83611af636dc14887b312a23d74921846686c3015406f89030e4a26f209cc0df1b5623bc804894925664aba09acdbd29f5037ea0e805501be0d141b0846b266e04e402a854d026911ae1b080df0a9a01542358ff1261623d2235c36101be153435980550ad204d41a283a906a62b821b0c0df068a0d8499b80df06c201547f894e90a9a4c2c41987831b5e49ec33087850e0e1d7c2a6886311324a8c30a892b0ab637c4984436181be20dc02a81398752377c74593f5045d037e02a80df027223d476788f08273037c09c80551f76236a09cc0551b5604e206fc54d0d6601542b480df06c235ec1a587c703120eb499b83d3036a4e0ca8884fd0ade1e0c6d791812546183c05182470a5234ac23540a3a902028a3e3c0df0f8e1fb434f8e7515011f1e359856913d10d8602a80df11920d8a06fc6b300aa0ea406f8dab1cee1f1c6bd92a506c23ce44ca864e8a5314a448647c781be39dc0c0943f0276159c1d484a500aa3a2c1a593a51dae0d341278bf10eb7028c2ad822c869b192432693f90446490c95e90d3207508b603f8fd11a2a151206fc0550ad208b46bd899b069a072482280df217a1e043c18dc71b5e3504294c66924f50d364cd8055045a35ec1d4834b0d6604cc28492bb28763704294852f22e64adc2628159197a3d048478d7114a908b61a5875b0ad2266c0e491c307522de43598055069a28f4127822d11522fc49fc80791fa2345411a87c7235e37fc168950a869b15a40e491c316f21acc324864d27f2087411181ff00da03ac6ab80df20762eac1a690bd0e7a18e43c08f3d0b6a371c1688d4093370d2c990475b87520d2c35981331b821c941d4834b0266370428492bb16f201544cd875b0a121bf48e486b3271a2b9400c499ba01204cc9d28b790d66192484d93f924863f149ae852d01463d049a892bd090e285c5968acd01b62cc21b0c373211e0abc1b0499580aa3f223e3c4a50ab649621a6cb79094a156c313861d248634341a64725869604cc9d2850925762de402a8995049e028c39287c6932b1424324864d21364fe4111924300de05647e284c4930751947d848cd849a2b9a464c60f106b1a7c67c4725a71a1c923e3c7c70fb7093c6c08bf08f8f4e34284813316f21294921909b0d1e0654602832b1a8e117c8824725a106426c6f8439785c2503a1b1c83517e10d8681e87da869b0ac46e0837d09ca259a140cd7b27b108b66d08bf0827323c47128892826b23d475388da81bf13f427c889c80ab04e436c86db12ba04e436d81350d3e037c02a88cd11da08b4498945102721b6c09a80df00aa2334476869f045a24c41cf8e450f9a33f40df8f8d1d7e251c8a2815f209a253a116c1390db6037c6a78055119a23b439693c126422294a7a83a7024a450472d815f0eda1464a1541358272015436d872d124604d467f899b1e221f3c3bd8737050222940f5822c850304d467f86d906c6015209ac6db027223b4491805501be1cb41d28f110f9e1dec39b81eb045a22940df8134845b26a4796413980aa037c36c872d027206e41c08cff1a6208b449984fb1c8a1f4c6f5834d129245146fd8950845b04e467f80df0e5a06e402a83811a6215341168281228a0d8434f8d8f1e22049c3e7877b0e6e0ce466582ff0cc20a644e5436191320d848c142818272037c39681b900aa0e041a641398502037c36c8139126623bc0bd8055072e45f41cf87d30e4a37ac45381bf1f1a3afc4a4815f228a3f7c24c8950872f0a0436c813911de24cc02a872d124a0e5c3e38b7b114d1f1e06f87c70273037c14088c9037e04e2464c72d05024c8409c80df00aa1cb409a4281850220de68093068f8f01540df83bb14490a062a680550db6037c396828127824c8415194f502be235c662878319fa446a1ccc3a70746237a1b0c837113d0d360f58d09299a) (q (ReplayFast.packedGroup 6 0x204440a9123115b3d14402c76f20991e3641488050f1a20349cf882c900b20a43fe80a302be534440047fd8f1a20b23ecc05500b60f741ed93f1048d1e3636b878d002e004c00691230fe220a436c880d130218ec9fc478d8db21e3436b88288f1b005c009800d2246152427d880d00b6331498087850f1a20143bd874f1c761ff40f28801066e0e344c283c90fc21f2414987d89157105456148938d3e3ae212fc593002608d41304247848e097c025485d984a304413c8b52906f5064623425584aa36a23fac6c50d091bfe9ad8bdf1772506c5df426184c21bfc02547f3887a350c23147e3868e281a3e3c3a7072225a23ddc3590441051627e8053093e4abc3c2877b0ebe1c1c0a286988ed70cfc33487ba8ed313c42a489850add1c964b1826f0f61067e1cf899d1c89013e8d68f8f0469012e02788f70722012a027c04b009e067c46d81b9198e0e8c025419f874e012a094cea3116e3cb408281f50bbe45540a6404b80961b6c48086d9033d012e02788f70096240485c812909ea15443928f5921d60d0447888930a1a07046d64725809e012c4808129217223dc86d88930da30d047ac418d866a336a025c56911ee013c02588f5260e240c0c688db14221fcc8ef833d11e2386c87788ff198a26043c0863b0c7e398c47e8651814a388a0c6d24b009e0634a6588928387152c74e404b91ee013c3fa87f306b6012c479923911b6070c97b889307664b5a0e1c04f2472236c19b84fb031a40c47228fb91c521a6444987cf0a92167c09387070e6e053c17f86510295012e47b86d11126012c46d81c30e4a240c9118ea711e2152470d88fe8e4b153493741c38266013c19e88f100d21e2c9bf88fe8097013c3fa87f303860cf402588f08da323dc1a081c38386497448141c389f61fd43f990311c8a3ee471486990fa2151c28a854b0a92177c330876711f623fc31581f71be21b2c31d88f9219a11c451888fc833f4c1c481418d8366280a0a3c54d22ed013e42e81c31202063447980a311ee013c0e6814711fe417c662418d809e070c48084fb10ba063446d81cd1bc603143c090bd286d06360e18901009e051c47f8cc50f1a1d3c42e90e1033d013e0e1890109f60634237885d0da223ec24e90ab0f021e146e3877b0e0e1c9447b80a311e6369475e88f511b636ac3c48893024638246658f2d1e52167c02783a30b8e432a392c1c31202217436888fb093a13ec855878125a223d4392922d11b51c960e1890110ba36f446a88f28da3070c480885d0da21c9447c849f17b51c960e183bd031a1b742af862b29b11b460e18901031a23dc05188f30da223e45de93771206192c1d19311173a224a368c1c3120223dc42e849f286e23dc05188f309f6153485087850ef61da402883d30d3e466a0e1c97b038623d41c390b91c6a04a20e1c1c311b642e409484f50aa243ac47883911e9a535c7ac41c39bca21720cfc8f7036a051c456418d91fa2174055863f031a240424b84751c19063642e818d112618fc05590b90d3e067c24a88ab036e070c46d88f707264a6c20fc76b1e2d067e85c869f10ba0634449841f115606dc46d87e3099a067a20fc85d0c7e02ac5c1418d815618fc2b58901031a236c20f8b83115606f447b8ebb07220d04368456b892e13f423a8d3e883f145c34f90b9254e24020c6c63f031a0494480819f0d3e42e21e5c497254e145c28a8f4a878306cc77481a51b35075602992af093e107a0a3c90110ba051c0ea81cf1c36240c2a688330f0636bc1e083cb0cc237747a688f487970d2408b8509187637d417a8a5b1a710f06480814710ba07540e78e1b120620cc3c08dc711ee406447941d5858213ec0da80a303aa224c47988fb0ad601447f44147920213ec42e88f1028e23ec96587850ef61c1c1e081b50146224c4798f8717a238247d58105120639bc47c43c1920221740a388fb25961e343a788f111ee0f041e588f711f6152c27d872521d6240a392c3af0302159c252855d0f8d0f0647888f7067a23cc75d83c0828f23c442e89010ab6075447b81cf2876051c1e5d22311e9051e42e81d511ee0cf43f987f5028e23cc73b91c9014a429c47e8ebb092e1c941e54147830213ec42e8567094a2f4448186ab14a6467c95b843511fa125c2b987810f0a1d943bd8fab0cc2130c6f8815b02b223e45798ab70196051a0eac1b50146224c4798e0903aa23e23e3c6ab1fa504a647f81290f8e34940dd885c8f8f1f1ca4f897a8f8f236c4bd88ff025221740e0889311fe42e43d9d21502f21f3c33087071f9635ca094c12911b61ecc4bd81b7115613fc2058555217214144bf88fb24ce154c08b90eb11e11ece44990b90db623dc3adc34122a110a697f9018825325ec0948def11e904a685c92150f9e1c1c3e987110eb60e4c3e887671b2e06243d981230252032485c86b30a0a15542b184a50fe652a43fa88f111e643bc08b8a5b1162144c9d691cb11f210a40c28f23228e23f23d9cfd921711d6e1c98125229630f2392c7470e9a1d946f590f88d7b09046188c370c671a4c61445cf884a109c276458f8aba18ca188c31106160dca2c6c1db202914a61bc830527fd122e04a843f27650d4e1a98aeb069e07fc2f4821c88d7441451e89df06ca35fa1a9c68f0b1604cc2848e1b0aba1294316835319c6130c36591d30a6a) (ReplayFast.packedGroup 6 0x4a124b4c1eb068e0bb2408d12b291609345cd8c9b095e32b2113c055009e012a0f3cca117fa092c629419f82f6067a0dfcddb03cd013e5ef8ba504962efa009c013044e1b6c0df896911da1b6c4128059114a01541a891531262038c49183a90546377c4088777045e013c17640e3874a038a4b4c227037204a2006c00d13d51636006858c920700344ed4771801a1dc2480c00d1cb923fe006925491fb003475448fb801a468a47cc00d214d144e006851291ef003498b48f5801a533a479c00d29b50fae00683ea91e300345fa408f801a023a46fc00d2489236e006947091b300347a848c9801a4e82461c00d22751ce60068738917700349c84173801a05ca0fcc00d03f1080e00682028e03003438048b1801a48c243dc00d1461210e006924290630034709482d801a358a414c00d1ab1186e006861a904f00344c44815801a3e4a408c00d258920360069224900300347894763801a1d8a3ffc00d10f51ff6006900a845f00341174421801a10822f8c00d0be11fe600688428fe300344c847ef801a261a310c00d0c411f0600691368f5700343e045a9801a16a23bbc00d13a11dae0068f628e870034862473b801a355a332c00d20a1198e0068d9a8c47003475a4613801a38f22e4c00d1cf1166e0068a468823003468643d7801a1eaa1e0c00d1a1d0e6e0068622866300342cd4019801a0062113c2270db6257436d8059114a244c1d1898e844f1b6c02c88a5122600340df80150db6248c113883111d9089e1d3898e837f1b6c4ae40138736159c032805900aa012c05181bf07820f5c1bf83ab00260cc4413805106723d640e98907188e057c5208743044e09bc2ad8175185208b45ad43d7801a005446c43c1912e24947128904837f0e6c03281bf23d9074e788873b116d06fe1e080a309f60dfc1d594c70d9e1f3c0e9892506a206fa0e9c00d06fe0eaca6386cf0f9a36bc1e080a303720154025854d03a61ffc48b87431ff6377435d817502be1984307855b1be234dc48d8f131eaa06a405b891e83a70dfc27d81470a9a1b3c3e787370ef61f346d781270672074c6658f2d116e199433185c900aa012c35d86130ed6133c1eb84110eed1dae1e68a3e878301644538059014654121ddc00d0ab61294899439b80b20e6c0518cc287370e6c98793c50146237a1cdc05906af028ca81412986a204a2032c95100ca1b6c4a7406586ae1a7c3b5890d01461a7c3b58503123a049c1d18fd50f9e0144032435780b2227a14dcf591291097e2a8921082530f4c1bf80590db21b6c452895d0a063c443e687cf1c6604a447683ad124606fe09380648253016445283d306fe0154025812500ca248c1d4839b1261019639b87070ef60ce40944059801a06fc1ab806925c63e241e9806500b2028c1dd825f02220f04079405986ae06fc1e9837f0db21b6c14d8f89020a244c3f7805902bd019636c806925c60d5c0df83d30752097c02c8f89020a1b6c1bf811102be01a43f785490fe2003473080f300323e4c03289571eaa25223f8c00d0a92199c91e47ef917a25723f6c0a312250a6e160829b06ae06fc1e982c100d23e2402a804b0fda0ea4a20436380aa0d8c025423584c2098c11a47e180aa43723ecc00d09ca137c0208d571a4600623dec5d906511e366688e7721a918b602a862c8d9b156c84d84c68c5b090c02541a3a0da21340d18cce8b334b74a274593897615821eec05514550d16316804a802b00541ee8808802b00543fc834506fb153427d90ea868b20ac1a287f9002a1fbc19e81db03ba488c40186ab03020df41bf91de868b1fe41a280148b0b40d4025456d867a44f200ac56d104a1b5c2c280151a4a41f22c2d51d0ff115b63fc856d03ba075c8fb82ca8adb1fe40eb81dd0596075c0ed86c504b5146e0ed81d7237e40ec025425b84b62fc402543dd83b6075c02a804b20762fc42c385950db218e422f87f90b32426c88a927f180a41f21edc52f20e10d7600681db1fe90c9e00686d90ff20d744828909247213ec46e812f1b9a3b044888549064e15b43c08dc7121203cc05b939b121d0c9e07980b7121e124c247890b0a36243214dc35700d2408c12fc1bf00aa0d5c7c480690536097c1938d8a87b335d48e9865d0d950d7636b8912864f45e40f9429b801a00243de425f84424a9410d401386fe015402588971132004c44a4017824e0ce484f40139b4a0a6c3e6822706b9003600b86d727f220a431d84fb0026152c2b787811b8e003429286cc801b005c36b882909f6004c2a5800d0ade1e0406293eb014a439a006c00d28461fc2009c01713c62052006c25f001a005c2c9801304723c84193425fa966004c00b89e300b702741234017802e1b742c2825f002e003402d856507b20f741ed80130a0a172c50d85551ffe34948f982e305d612149fc81c7033206843248a1310a640722c2c82d0b0a4fac05293f90c76508c00687f11e8a0e4c3e98711260e49844148fff0fc1161600b880c84bf52d436e80178f1a005c02a85930b0a18e445d8829001a0f649c2825e8f1b003402d83d90ab61e3200bc0a300aa164c2c288010ffa005c31c87d8802f00341ec83dd002d1ff6006805b07b6004c45d809b271a33d43f0929d0fe11e36a598ce0802f156c232400da9661e3450f858500b64fe431d864b200e1ff400b8013001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c40685e9086a07da288c08703ae1442302cee31856313c68f946a8813021c0eb84090a2303c404a85108bcb16cc3274511a5de504a277c06d0e050f162ee8330810f021c2af8557088e3682172c0550db9021e0eb808705ca193c2f485b3078a085c05780b303e6026466381a10c090f1605980af010e07ac0eb801902fa159c255822d03d6091c073944485cb021c05b80af0166075c27783c503d6281c00c824705ca2de432284358bd247c21e2c4ef0c76021c05b80af016602940eb85110a72179402a8801003228342f485d50bae174c46f843520d220c40dd81b304421b741978359065a1ff4a2683c5121224f444d8ab51fde188449d43c5a89a44341e2443581322b8402a80870a2210d405b80a506fe06844628ced14621b7438184b719862ad46d4894726e225526d4cda921ae24a49ba889c9b5324b49ba88a0956b24f449a90d71271283627780b70c8918163b88a388bcb02dca3781f28a233564565846289df02bc05986050c0633ea175d44d1b59021e3178a1f0c9a18ac05780b303ae0064172817d010e134430e862f0ace0bac22f8b7901ce35a4822869d0bca13bc9b48d0889df13bc315860f020a045428886db1419097e12f893e941b2834a508ab517b5283649d8a0d127d1796088911685d718ac04382eb0a1601b42f242eb810e075c31580af016600641758da9041203d4204c1bb081136b66278b0b047e30aa175c2eb207a3bf26d4c0af016600640be84d10c3a18ac2b38da90b923bf49b484c7055a1ac43d44da989ae13547c8853f0c9217749d88842810f18ac223808701d21e846d0c0130db9021e0598087015e36a467d845901ea06ec6d04da98aae118407a8da18372366e31586dc99f7159c83181d70031021e315852f010e4b7c036904508be179607a840983721b72043c53f03ae021c32382170bd24f842048801012a02bc07740878a7e075c2b3808709d213ac4008095015e03bc67d82090bca196632485dc8bcb18bc2dc85430a7e14bc30e81d70ff251d2043c62f0b7214fc31581d7010e102432493e0810f150c29f853b0a5e159c2c585d90bca0254057808703620daca2345e58a8614fc29781d703e6006417282210bca1c0c7c890b116f206a22f2c1d70b920e5c77e42e585ca0b6477e44099086102432c45c58b4210542e285e49b23168420c90649b1f3adc31c4d8da1fe03c26c0c7811d3926263478d18847713ec93b409b8476026a4b4c23b13110d2e11d834a809725a40254d7b84764fca6bac23b269d33be677804a845b08ec1164d71847649c22c7c58f00950036006804a8b1b163402549039206012a140c23b05011f6e11d87da9adf4a2402547718ee2012a39ac735009535aea17804a8f6b1ed402540118022012a6b1d047009523fe47f804a91f723ec0254d59a74e012a47bc8f70095015602a804a9aaf539c0254d55a82e012a6a7c23b1e990c5611d83149a8f08ec7994d41a9c6012a69fd1bb009534f6a6a804a9a5b08ec9aa4d2ba972012a694c23b1b51348e11d90ac854308ec1504d1584765232119c23b0465343e11d931a97a708ec5e94d0d847650ea684c23b28ed1836306804a99ff419c0254cf7a82a012a66dd39500952326464804a998f497c025488d911a012a661d425009532f69ef804a98d34f1c0254c3ba52a012a429c853009530de8af804a8407080c0254c25a426012a462c8c500951cf611d873c982748cc025477384761dca608c23b1bf92fd611d93e6975308eca064b9d8476500a5cdc23b27dd2e1e11d93f0970708ec90f430184760c025bdc23b2709259e11d896696f308ec8f04b73a286012a5afd14500952d4e11d93d2966f08ec6b54b09a3b2012a422c23b108908de11d8236945708ec5154af3847647fa31ac63500952bae11d91c482ef05dc02548399072012a414c82900952b9611d92bc95c32cdc0254ad3847635ba565c23b1af52b0e11d8fce950308ec96a4a6984764b3252dd2e10095291e11d8fd09483342402543d584760f5251fc23b1a7928ee11d901c94734a340254a31a2b6012a512d2050095287e11d8fc88f2308ec3c847c18f82012a509c23b22051b7e11d86de940f08ec79c4a05847634a2501c23b1eb927d611d8e9493d708ec76549e9a082012a4f1c23b1bfd11b611d846c8e3f08ec38f478f8f1e012a4edc23b1a55274611d8ef4939f08ec68a439b8736012a12bc257009507ce11d81f284a30944025425384a6012a115c22b0095025e04b804a83d707ac0254231847608c230fc61f009518be317804a8c7308ec31c40a184760282131c263009507b60f6804a8c5318a402541f183e2012a12cc2590095024e049804a845308a402549cba236012a4ded217009518de31b804a935304ec91740998132012a4cec3a91bbd266e2238012813701dc04d4991871a0bfa4c1c055009613144c149898542026c39d807906f122fe1c48d9090a34c6400c47a3945e28d411e8a1c8ea74b2403c825a8e5715643654721a256524c12090f719350d2e428828085fb0854109820706a222fc1a5823b1af61e8c1e6872b07a22f74197922907a212b454194f718a2303c7f1803305fa1c843a9472b988631a41368c1286874c74489429f85f20a7c3958342930f31e43498ca6930720440af497ba7ca44aca45823f170e12bc6164837906e) (ReplayFast.packedGroup 6 0x34e0748391077a088c10f910b01a51fbe143818f13d20abc1c880a50a1a15e43adc3bd01ea1d6c0268cdd15d11aee28f8287031e1aec382cd3900fe1cf412746bb8a3e0a1c6aa41758c5243443f8882902ea19dc35d88231b2e252438288a68d77225446e87051215147e0c780b5050e01fc15783bd03b6142c776941f15de147c0748d251a3614b47d1864b0c9233647c082348a3f3bb4285914f241a16c42f885e70ee2389c1dc436d8c962ef2143c18f055e3c7403f828708760db4931947f174e192c10f436d81ce026450390e4850f063c157807f013a039c69286d7016a3cbc78e839106ba0a1c286812d02d647740b8920b0d0a0cbc80d8288860f298c4ad4289aa122442143c3bd0d75063e0c786d7050e0a3c5238ce512920abc4778487090a1c7c1c88a0501061b7c26d851f10e24a44144836d060d147e07881c1187a229a143c18f148e121c1c8863b0d3e0a3c724418f8fde1b5c157828707fa0ef40c788ef12a225241448871269649920c7c7ef055e0e4414383fd080a0fdc36b81db1e221f343e787d319fa1c4444488232726063c1c18899113e227444a8229209a228c2e491ca831f0494281851f031d22261578391050e13a426a88891a4a15b400388ea9113050415783911e221f3467e87ef050e0ff4274857703824e4c44493b911792d5608b91ca917b21a4433904d10da52c43c5488991ba2784486890b05130a4c14447ef855e0e4414383fd080a136c26a86d7077a076c70b855708761e846ac8d2b182653cc30381c7047251fc47d932b0e761fbc87783711f2e44c427b8105295a2452144c0a709362d52143c2af0dae452415786d719d212142968443091218ec44486490c960e442bd8f4f044a1b4c3e88723051223bc47388912242070446e885b19ee0a4c14342898da61f443918289117a27847d488710382229a4f0c8950382217a45ec8bd10aa49ac11a80eb19b6088c94981f5065e258c44b48bd86aa07ac111948304c522262bc850d0dae0abc1de825d0d771aec3adc11d11211aee1de811d15d10976a548ae90d76097443846bb85262782293cbc3178e11245e0444d9122229c44e88a3113e4d14a6442af8dae42cc15785270a1a06dc097897f0e5e15ec6928fc30a5a14c477b837f0d76381c6908fa3196a0fbc2b6886d129a251424d844c8d770dfc05d81b70a1a1aec4a69121122243bc1ae46bb825e15b67ac8d6d1179149e15790b30a4e21541a0850307224df47ac90210f9e1f54436885f0ef61d3c2aa85050d3219841e48e4f268e0a3c4318c2510c1149e157852722a20d0435d4527855e149c4f891508a4f076c73b807f0176149c2b690f122a115b6210867f02e5149e2939151065e0cf41a088951a9e0a8c1c894e11875149e3ad88a2855f42cc43882930722149c45383410a060f2490e913f0e8e198449980f71b8e0604492937b075e1a741bb82a3055e245484c866d12b5149e85988710a4e0a4c28681b712fe34942bd895112b614c477b856d1d8e249419b911d0eeb06dc692895b12a225241f78889093639f46438355122915b61c883bd12662bbc1d98e830ada3bb43e68915129233f48128d9e8a4f149c453850d036e04bc397452785260d0489f893301ee39dc492418b89fe1a7c2a984a3209a1db46e385270eea062c788482395d222423e3c4ef1f05032e06587c685674ea441182b30595368655d8aa904962a2a573cbbf28862b9a6cec6010b5a18e25fcc6772691034e5858c8b17f2034c6464d3d880617a47b54cb58a1a1e8404e4b0784be24ea442cb07156622146404c5d996a307c1388c5c910b221463f4cff82020bc2575caeb04a517962dc85e499f707cc50f85e4998f076c6af8cdf0472121c24191ad235e01142e485ca947701fc51d89f4997318dc2334c4f80ea010c00c45c580421712615c73b06f51d0652385448d7722641c1c3830d7622942a68fb88d771aec4488383277238d442a938911451aee1c1817b0e821a860bd9203112e365c44a83bd1f0a229412e86a10fbe49ac512929914821efc44f8e430aa6228c35d8d9d0b922f9e30780931a7d2bfe151804a95d30d0474288ee95af281c0784ad195ca03ba55ac071146300e4a604a0d818a1e043878767232e132477f49a987e24d7243fc65d0d6120c60ac81ce8e3721b443f83e111011bde2b389a88c430d1431040d381b6112c0e8871b0dee000a013c4150b42009a065c0d301951f1e56b80dd15a1197e31488290822197a385c39d0f8d1bd637a8cb88c43194c84d460582b6072a066cbc315d20334598438582f60e149458747271e1c2a288cd430b6e18e2277c1130031122e0818018886b3314488440981461e92065d3cb15ae032c57f42e5992230ac1208c4e83ef4da478583b28273162421e876a810f021c204813919fe06ec1724139881234f40eb80870c5e122c46d809901de33fc570813900da085c38181f71c32091c95f8efc8813021c204862b086a03bc23386e51596394427744358812075c315848b010e144436c80eb10622b2c2df86050a86188c35588db0bd207dc21a8347076518162048831159618ac043845703ae122c28880eb0abe1b6467d8e510d96002c381862117ce3a4c08585f326de45d430383e314a6066ca2c860490631024315851101d6157c23183db087a1b2c310c1d7147e)) (q (ReplayFast.packedGroup 6 0x135426c850d0af23d3c7e182391b7a033205cc0d30db6219404f89930d0a01040c581b70242032c04f868501a61b6c4c98865031601040db81210172158ca3f890902120b4463789ff173e2e341ac830901ba13b47708a7f080a01c20c5c0d3013e1b6c4c9868517c502e606986db10ca027c4c98685008213ac05c85570aee3f0c04e810395da2fac06d8bca819b22cc91f40b981a61b6c432809f13261a1402081db0af606dc09080b928fe032e4848109173e2b7c06d8b8c817302e439c835905a2242205cc57f0b061a4448482d1061631ba04fc0410ac6076c25285550a0a1b5c69281b7013e032c7a780b9019a04ec27687390d1a3adc98a8f3d283e214ca4485bf1435033606986d700821b6c05c886501963d3c282809f20c234940db84a50ac622cc1ac9093019e02ec4608aef033a068406684ed06ee190c68840cd890612240d088208173032c7a78041013e41840ed80b900fe02ec57785c926d223e205cc4890c864d8c73b81db01722e6c0f580cc819f0d8457c8b4f019e312a05ccd250a0a12942b1848901720674276940701761082066cb9b0c92098a065c5050aaa010404f90611a4a06dc36d80d303b613a4273840507fa100c066853f0c1611f42218d5f1e7e39dc1b282050196172401593ad0661032e99e83590442032c10d40cd8806101427485050aaa010469284a50ac6076c066810303020dac2a281b10822120475b93410c9d040e11c8cdf0c12263424340cd87fa10142748041013e34940db85550a0a12942b181db001e01fc93388f51c463cf41b586490dbe20bc429409f9a4a076c21d90cf21a2027c47e8609082251d46958238813f10ec86881db19d23d3c5c3807f01762bbc0d087708083010421d86db013e34940e380cd001228c42028b8f174e5254325947f043d033621d818f219e43440ed8b91090e181c3248331202601e400c8cdf0226060c081409f808210ec2ab94f307be1b5c069893f11c6219449d944b245a154427a8ed88083034c0c5893b01a61b6c36b80cd126e027c02081db0aaa24fc4718865069a48b434f80a70f261efc66a87b1124e048c2658919239208d448490210cd20cbc8b78229223a0064a589156846b451c2aa850d022e4eb446c8b54844b194c94b418b8db61b5c069893f013e143436d804101a62194471869f0cce12b4a5784f5245a1de466a876d0a461334258893703160f7c66c8934819b027c28686db0dae034c692857b0a5a063c066888310ea21b41d3856c831f13a40988b910909033669280d312761b6c36b80d3127e027c28686db01a60334471417580720d72066c34d0d3e54642b6409f813e034c36d81c71a4a1b5c0208865019a01fc93191e919b61a144c98a88819b418405ec0cd017a2b3406d8b2c817b035497c409f8db6071c36b80d3148e4d3404f8b87001201fc1fe80712946192452a8881110618545ef409f948e28145d340418db61b5c020809f0c9a214a04fcd9d0fb5010636b80d3013e01045238217170e10141fe8d3916f62e442438a550c8e2204441871b0c2a326a020c18f00fe02f40208174831f027c06980cb8be6085c49b893510ca032c24d8ab682eb1b5c06981db00fe02f48f480451e9e2bbc82d85e9042a07ac47f8175095202f402291e90b66158c4789489105a196c7b683b91776394c0b781c70af505d6282850d0d0a264c0e38be281a70a342f9818f02ea034c03f82af051a192c9b285410a7e089405e80451e9e507c42985b315de010493186d723d20a1c11a85e90b1908d66aa8391077a08540f5829b03c20ee411a887911090a6e81e948913b90a36112818f055e01fc0ba80d323d20a1c1c8914f051a15541f7829b0aaa453c36b8577060e23bc47388eb11ca20147884307800e25244a8849b108d0a6e36b887110b615dc003428d831e01fc157817501a647a411280bd008a3d3c577941f0dae0a1c1c8856303b6214c327864308fe07ac0f688ff082212a4a3e8235295621c211ac29315f908960c7807f055e05d406980bd008a3d3ca0f926323d2094c6c14175850e063c03f85570876304c39e8eea81a70a1c1578391031e029436b80d30382184a069c225050e034c32682630dae147c0ba85df055e0e4411a868502420c1c10a8b93051a13cc708428d91720a6a11ac28701a608943268d3e82070ad40814225948e2e1c26d818f13ea02d414382af072202942b181db0dae184c2bb873b045905d6069851f050e063c15783bd0dae19340ba870516f6093a0bac5050aaa4d047b6807f03b6098c40a8d5524ce20bc105903d2912085407d80f9198e3ebc4ee40d38a3e063c05a828700fe076c35d80d30aaa141436b8d2509824a8450d80e90b92331c8d78175046a193c2de847f0e761fc20bac18f00fe155436b91af283e3ed41578391077a076c129862902ea427431084110a8211f441091091a320c7c10f40d3831e01fc0698a070e7a193a069c51f050e0abc1c8818f014a0ef411281db01a6094c327863b2202190c36b861301d207042268ae924c21c3c391828d03ea336c11088ff0d0a07841ac461399da1d6a069c6bb050e0abc1c8818f00fe02940ed89e91ac6098c3f780d301ea15ec296864921a2120c41484e70eb6184c87782b50d0a197a069c1c101d227a41c880a501a622241978222911351541e48d9515d1) (q (ReplayFast.packedGroup 6 0x35ca10cc08d12fe0034022809e833b1cf481d409f8192523c6968efa808b0034a4780450c9200348898c34808b17cc022800d19d6023436b86db0192155c2b1809f0c9e11a4993871f1f321f6c0bf947b03163414322819d07fe084c82d419da9be20da0c5ca2f146a0904527409f887e291c10c40459a5618bc0068ceb0a16023406485570ac617cc3cf80110216006440084ab02fa34143228c0b1ddd003604680c90aae06740cc818b0c5e34ac008800d0a1617cc3cf810b003212ac973864319c23b8466683e90e723442006c18b011a06840cc819d12fe03247b4800d013e0d1c2bc80450c96043c66d409f811a06740cc81a1031625fc064862f1ed20044695809f04c6096c05c8287043e17a42f78579063d027e04686db12fe06740cc81a1031600341ac862f03da085432785791a8a010c4c482668087155c2b18f5f0f6a14e421e8c0b09d9003602181eb0019010e046897f019218bc7b48d2b0436010c7b9400d811a1b6c4bf80c90c5e3da4008855703da003451c809f11664e941338f5f25ce0a1c8f34267811a25fc0648f690022155c2b184a50a0a01146828d450c8a1ce468c409f8616099a006c1ed0c5e34ac36b808d12fe0324006809f04a24b9c609846710420fcc81e9098801b155c1bc83730a7e1ab4357800d19764c543da426785f62acc553825104ce2a62185cc4701ba31d2022c62f0c9e17bc2f480c9002234ac36b808d0db625fc2ab856300860c7c12d8bc903d6085418583610016011446f8ee7213243241ed87f306f220b41964361819203043b8843b0906139c195832d9166513462e80dd18910c2e31780c906150c7e04680c90aae158c04f80c1008a0c7c23183f3094a346468985450c1220b218fc539087a357c46f83310cb62082021c5ef0416010c12d809f01810c2e54b830b0dde027e04f8f5e86170c2c5478aaf04da2a52185caab158a09c454942fb956e52dc536418b8192280c0c587db04bb2b9481d418b84ba03240468a03033206840c586d70db625fca33804d05f6091c6d68373143e1924151830b052a4ca217dc6d7011a1b6c4bf80c91406519c1098209007201340cc81a10316281c1ae8cfb0fc60c2c14a8c4705f61842185c89b1232512c79a425d8192023450181a10db6519c10b825d00fe281c575864e84bb032450182ea84333e64123418b894a03242ab85631406062c2a2843d043240ec5bd87a9048d0866252856312cd062e0648a03011a25fc2ab853f08ca0f9c7b49466811b1b6c046825f087603242ab86d7043214343d08041031618bc6958c130022338412d830b174e1c0c325825d19d2139c20288fb022635cc384925118560edc94189651fee2d8a12ec4a50a1a158c240907511e2313ca4492871ae5062e020825f087643442ab818b1dd6119481d87031a1a2fe428d8842831710ec12f8041031610ec86885570c821924670846904b6348c2df870304ba3432185c25f087643442ab862f1a56338412d8ba70b7e1c0c320825d97f20cc210cc5570db6086412e8eea84331b6c10c8ce909aa071c3d0421980ea1b6c12f843b0aae4d943248041038e280c10c825a84bf142c67583fd06da10c478e949484bb19240e390e4843334943da418ba6d6385a0a1c69f0a02050a091c06f20b5023636b808d12ee062c091808d0dae1b6c4ba418b8dae255c0bbc3a70c7e107c36941238dae02344bb895711de0e4431f841f273502a61a481eb00c64702046c0c901520e4450b808d0a1a1e840618f110fa21f54391874f24da34ac09188e9272618fc14988dd05162d5c0f581f50c962732091cf110faa1d3c93687d30e221f3467e869f1b2e1e4c3d881910326146409184cb02ee2064487892d123e43bc15183490a26272c4a94177832613340c88523256102a606486db015202340bb8939069a1a7c367863f083d05de286877f0f41023606486db0dae071c6928ef3011a062c9ad8a5712760d3412f408d8c5e03240e380c314e601c478d803d02ee084c10c825b0c9e181c322857f1e760fcc12e893b01522df45998b3516620234597425da952001c574417784ba07ac0bb821c84bb071c3428bb504ba2422184ca1f20750c1e16f8a1e856f2b843818a4082e7218c436886124ae05ca157c08714810a6e16882cb024203f484c428d90be24248a88914850f4b9c627423586e2511a0c7ca1d149e092c51a418b831601e47cc418b948e155c234873d0316142c28293aa8317291c2ab84690e7a020c300879103b6189c3f88563117601fca7987a10db61924326818f050e12941f3896706d61a741b8818b04690a1e03f8e770d661b6c4bf855708d2193432485630c02189c45d8083001e3e3c9d58f3b07fe10c41438359041a084c2ee82f309d61e6c79f42878d663cec73b897f0aae11a432686490ac60a1c2c592411fca08241b88f790bb90a1e15b8cfb11660b2c067885e831f291c2ab84690e7a071c0c793ab07fe01bc218418f948e155c234873d00fe1e4430094f30ac612941f3896706d60dc40c74235831e25fc73b8f3f09d617740fa948f046a4bf442a423590fa2164114c3a303a5063e2b181c7291e2dd434793a28317291c2ab84690e7a01fc3c884e909ce176c1968f3f291e2dd205cc6d7017103364a6849b135d032e4db849b136502e604f86850082034c36d89930172) (ReplayFast.packedGroup 6 0x154c02281b702b605346b985cb0cc205cc1c991211446183c0914173a64623720adc69f0e921f0c19e88dc829b0e442b186d7008a02340218553036e056c0a681730aaa041c064800d1e2244843e888dd0ece3ecc429890b239e3efc32a890f0c7a034c12341738cc2183c1c88a22829b011408993d102b606dc083808d0a1a010c0068a1b2606237409192150c9a3f143e8914f08621d9c0a64123808a06dc08380c9011a010c00688dd242a1f443b388531a724474091814d921e0fdc9074143820e010c0468553008a43b41c391211b4624443308d73022634940db93d1078e2374979945e820f010c04680450a1a050499189e110be001c95088dd0af6244409785310ada0dfc77b408d808a010c36b83bd122a0cf4046887125424d2c4ad88ef0a9e39f4992883b1291023636b8915067a0114286800d244223bc0db812f0af634942a3895b264a3a043ba40458dae041c0228915011a010c813895b244624cc6d98ae9271221c428285550682140ca618391221e0a4c1d78957243a034c3309090820f010c2a9808d008a1b5c1de8503068243ac1c8828d05121ecc9c48ae8811b011402186d7114e4c8c44a404580860114046869f0aa6041c3ef8143271222441c992150f9a1f546d7874f20921a8444c814d184a289457f86610b922f9c511414d912e27c439288be82870e440468107001a010c0a18f110f9a36bc93588530c1e51220a1c85526a60a549a68afa820f0e44982808d808a1b5c453808d0dae041c499915315d24e241498870820f1b5c2828555020e14744924107811a1b5c1a0828f05262bfc6128871020a19849c491b115d1023636b83410a0a155461e8ae9227e24cc0c0839107921d1c3a58dc7268e1b3c492869d02a1011602186d7072201140a1854f029a229c1a0808d12663a0c3e787d50ef61d3c92786612412041a046c34102e6353c046417395fe3c14612414da70e050e022839100861b5c4ad88a31e221a7c3e687cf1b5e1dec824924f0cc2041e0f58347013f266417a40458722010c36b804512b6228c49089f11e221a7c281812703a61f343e78eaf03ea36bc3bd87070e6e177c824924f05fe198414c8d57020a05340268cda808b0e4436b804513e2493436b88a7124a13d44f8810715d20d6c04f94c310e1027e04f90b312ad041e0bc8e05187a06343308299051e04146ab409f81924f0c09384f509461dec3838737099e493c4dd89d31b1222dc1fc866b020e4192022c39113e23d62021c6d7001a010c4a68951295e011444f83410722515a022c95109ea43ac48686670a1a01140db8dbb11cd011625a8105000e367c473891d025e0e342b64043808a349436b800d12a2010c44f81b711ce0e4c6cb890d26920d547d94043801a1b5c4a880450aaa0d043d988e725be010a022cd25001a250427f86d712a214142aa8045296206dc4738393242a365c3e7890d0ef6045c9a492490cc2481c48e4045801a227c1a087b311ce06ec021d15110d100360218045001a1b6c4324043808a1b5c36d893f0086027c36d8045028624ec092869f031205cc49a825f164505ce09286670aa2128c0c48503069a3d247089141081e3b620a1c09f0086049436d8e7f0d3e0114404892707762c8a04fc6db008a027c49d938911c5027e36d80450dae24fc2ab86db008a010c04f92df11c5027e0a1893480a7192432688431ed613a49d240458dae01140218053011b2ba41478c3c80a7010c36b8053008a0234859895706820f0a046ce870085014e021800d0dae3a1c4384045801a1b5c02280430282155c4388a570682140c1c890211eb2217c43685051c9e10a40b9404580861b5c46281bb2291010e36b86db0086014c0468045118a290445381bb10460e4c6cb926b11290116022808d80a634ac36d8043001a1b5c86d897f10b621c41c98d9710be1a7c3eb8d931c6a21844368133022e012c152851280a71b6c021800d0dae014c86d897f10b61f9c43840538db6010c36b8045114e014c0dd93890f42529c26c837f070e333c44c4053914e1f9c4484045801a2152021c00d1136436c432400d811a1b6c4bf80431136010c0068ef3011a1b6c4bf89351de603240298bdb1506125455a8938808700343d084d90dae02344bf809f008a010c1c88bd6808b229c97d893280870dfc36b808d12fe003469287a109b2027c02280431de6349406494a11ed24d9c1c1409f86b6333c1d794a4808b023400687a109b206a42a08a4b1de634944bf8557013e18bc231873507e5010e49786d1113100fe15083d6801b00fc10c8045001a023436d897f0192523c1288efb00e2002c02182c11ece099c13c80d517e62e2416a82cf0592316c62381e3188509e61608bfd17320b5416782c9194a31d40f18c6a84cf0b0459d8b59217e2c9c1678b6f16b6078e6978a9d0f19010e046897f008a03240068efb00e200f455a8219007e523c128856303c6099c5a289ed04e22db4303804284cf03541378c1883c700f431784470ac62d445f98a3518ae303c2d381e30e3a1b9c141861918b217d4021c57918161f2a01fc2190c5e0034021803f28be51e4554403f843218bc69580c90c6a00fc12d404384b6314c5b38c2f28be082413c8c18807f08640f58579019202340088d2b100218bc02286d712fe01c410b803f1ece193c02190592912)))) (q (q (ReplayFast.packedGroup 6 0xbfa1b0c2fd063e0d8402a436d863e0bf412d864901c20c94028912f1e3a30d21b0c3cf0dfd0c7e17e8051063d0d365738054864f07cc2c18cba863f0bf402a834d15960c9c18f82cf05223a3c51f81f30afe16042f7941f001201e4102822106c205645df436180aa2044a1e8982869b0d8417e8055059e03241a682fd00aa0f3c5734361864e0c9418f82fd00aa0b3c06483d30db2244c17f84a50a120d3402191050e7a19340048d8b0d6e27321a6d1130fb50cb6192831f120e2374781890485ff0c7c17e815f132e13c417f4327864a0b3c06481c905fa01541678291177d0c9618f8913120a0bf436c891509f60c942a688951c4236ac4834325863e241427e82fd0db23b7c48a431f85fa1b6c3f682fc861718fc2b542b3874e0aca167c2cf05fb029c48442cf90be0bf416742ff91ba38b448242fd83721b6c489805908110b3e42f86db0db20164167891301464b1ca1a87a4859f016402a8895122a241c4898503002618547e642b3a45a1e0474e85190a2e4db200bc127079234743a3874b0e9a1ccc3bd87071bd60bfc34d90bd0b3e005a12cc661198506b603c941e833b3b0c840825a832700349a6417b886e123c1c780ad141a064c42084cd253d029e0ce88dd002a029c483817b000e244c75592991d4e374c3c0854b0a9224544868911248e2254845890b09264abc487885f070a2dca053c1ad033a237415980a710be02b448780a51fae096444a8393002a0b3c3c087830f0a4d145db8cfd0ebe18ec1e48e1719ce1224243832f121a242c1fb84050886126420e80690f8e2442167c015198a24441dd81c312190ace0ce88dd0726486c3c08e9d0a32145c66b428ba17a3c442658f1e84b3067446e8007248e244a0cec19d120a001c489838d04b20a2c44a84fd262224543558985206215bc903854b05f90a2e12c8181033a24141c6800712260b3c1de81b30f924cbc976890f014a18fc726939b121a1f441578723051e0a2c0fa8069064e1b7212cc2b304b22252159c19d120a001c468891284b3067448289071b4a1f4c6f582cf04b20acc2a1890f0fa637ac3e7877b000e244c0ce8905077a13ec90386dd232e0bf63308e8d12190b3e42f819d120a001c46a8912859313ec8cb42b3825e06cc8598df712260b24485428d8d26323a0cec19d035b001c489419d835a243c1e5885f051a241c73b8dbd014a039c0578571121a021c520819d00850a360d6890f0796217c146848f121a021c520828f0c7e11da146c6a5070e06b448782b3112a13f414642b3835a243c16782b3002a06cc33141ad800e244c09d82b3035a0bf442f41ad816e06c4668817f03590bf617e890b20be4aba17ec569027600541de8195122233143c08dc71d06241c73b8dbd016e44740e741959dda0652159c13b002a0ebc48382b31216001c48982fd121e3bb474187d31bd633144888195894a141c8c681950d1a0fac2f88cd885fb0dfc1d780071226241c35290d90fa637ac21a83af120e1a941bf82b31216001c48990d90f9a36bc31f90bb121a005425285071be21bdc33082fb122a153435c42fb87ce37c480084bf0ce610f419842cf8796217a159c007075e241c352837f0276244c15982cf121e18fc86c87d10fa61d9c6f584710a2a431a167c907259e0b267e18015255e2cac42f890d016e10ec9778f5300310ace48984f9075e241c352837f0ace00540cd81a1052a243c15990bd198a2cac48a8911121a1b8c25290cf08761daa159c3af259e241a14ac493051b38fc86c42899cee53946de4287aa660aca09cc581027109e61a4890284cf003c5c242638d5614a212fc3910699096602c897884af42dc12d424f8042364211ac2fd00a908ce2a8832484332f4c02a41f9802a19920f1c65d0469074e0738794831b08cc02a41798c3e18320b9d41f00a9056e0ee86570661053612b845f0141050e2aa88ea81b34b2452d400581b20012091ce8b1191041e2558b36811b190c69e4045824a0e4c8a08cc88087093c1314007801a011404680072692010c02283550119038681d825880873ecc5aa4007811a011428686d7077a001c415810721de010c9a581c10af623bc298922680870114046810721de1b5c003882b008621c407088ef072206dc09781431495038636b800710e2010c1c9914d0dae001c438810712b602340228043138621c427a854f2442392c916832f124a1be415189cb223a022c0708948820f0ef436b80071056023402289331d061f4c388810710e2048c477817b1f6d048e022812f036e1b5c00383bd011a20ac083887112660e1c28680430e5e15ec2988ef702463b34088814391f24532091c3bd1d2d041e36b850d26960704477857b0b3614c41a48978800f0234022850d0086001c0db812f072238d440f810721de292c7be886d11f21e644a9410787223c443ea874f1c6a24bc0838e1d1241041e0218045011a001c1c88f110f9a36bc71a869f2092207c0db850d28420d24632859b10da1e644a987350e7207e2003c3910d3e023402280430dae0ef40068f110f9a36bc8248e3511d64d2c003835503d6214c326941113f502360228043011a154c0a181070246199c27a90eb120e05346dd88dc829b14340db812f1d8a0dfc2b641238aa624444978669224236ec1bf8ec511d5041e022850d0aaa15ec0838043011a) (ReplayFast.packedGroup 6 0xc2e055830a8b4f1ea4288459b880a1cea28cc44300310fb61c8839d134900ce01986e926ad0bee315808a848b1b6c49886d9014613ec4998d311cc905161228863001a156c2838509125222644988e09028a245c1a080a3124d0916006893110061b6417d8929048a13542848a1111c233d47ab892c848b1b64493800d1262200c2ad82451ab20abc29f843d11c23a3491c8a110a32245a122c00d0db218ac2ad8d37048a19f470d8a1111c2021c96442458db2249c0068931120e0cf492988e10c56200c17d8929048a0fb400689310b4e166c249892d10f623f22d3c62b0ab6169c5b9868b050211fa2d3c01505f624a40068931125a124c2cdc01505f618ac2ad8b5f0502079a122c00d1262156c5708ce108c60d2c49689db0926091217dc50705f60f9c2f392a88b1301a404e456d8b6607ca08fc0fb023d155e19e833f1135154e19e8333123114ae880810f1b7a498a294c27716d5148e17b93568a3f0e74465451d810629ea28cc6790ce60d4c19845178bfa1ac228acc47058e310a289cce307b1143630d86ca895f2dbc5b284af164d13c649f944b126e52bc8c544d185860bb416744cb86a61a1a25fc6ab15010aee1f582bb059d12d69cf887089630c042ad8ae285df0bbc16744a79362127c4d644819f1e3f92161c2c323e911fe12b847d8c0e17ec12d4477972e2e642258adc88e30e4499d44698072006200bc34109f60e2400b441f80c600620c5c18b042608548ba4357801a3e020c5c471083e12947c081d70a7212ac295835708ee062c2f9822100ce11a403c801888ef0d5c238841f094a3e040eb84770be6088223bc539095614ac03388fb08d10d5e238841f094a3e0429c852b07ea35bc20f84db09ba062c1ab8659094d11c626d84d104160824218443585461e421abc41f031617ac253418b894a28bc0c583f506ad10a60e390530395107620e89d6883f13442f984db085510768f78a3486d328bc1abc9d7047e28d2184c4a524e507163c88054825330c411f8c5481c70b4c56e408b811601541b4841d0611022e094860f06d2107421486d900aa35d407085b90c7217f404581c5037201641e88065079e038c1ab895c81c7015407083c7089610d41f88eed08e2140c07180a3091e3f3420f892c81c723b48a980e312621ddc4914471914a123c450444d924a0ce4453408b879e022a21acc51047e30b2045c055065a038436d808b014613ec1e8841f1f9a1fea045c94f011621ba214c64906d2107458a8af504d62bea20fc05506e6423c82b903d05be3b440af8f8112f50cb61968950883b180409483690fc216e42d685b5081f0154a058bff0d260f44204cbf716090fae06f953301fa0b2c167412986d2015409486010db218e42dc834c848701541d58790846b1b0c99841298db2090c1f5812904690f1e617949718a50c5618a8941093e21a218ac49d0932219a121c3d306fe0f1c5f0919304d62ee2094c05506d2090c1b480550b7226540eb831508224d4493480f501e204a4032805f18560aa440a8dcf17b5100e02a835103e50fae1b4862c878f17ec1b480550c5a16e436c8638874f1cec03e874319fe061a1b4c05506d24d340758b790c920e9c10489b8874f01549a6836901d62fd469483a707a6193436c831500a20eb48d543a7a80a0f34331805086d30da436c949d0bf601543b98f2f18690da612a8055269a01440dc8e6101410d9e16d91d285e70bcc63782ce80a3015412d80e100a21b141b48367062a3ed4223846108be0eec00983a68777045c8b543a786d20d9c12d80e100a21b1402a8fb50c9a1e8c4ef83a7133a01541508b53027e0ea61a8821d1ee6141c2ec43a781c20c542c585890f46277c3588d0f1ad10da612d80510b6a1b1402a87a301c2277c340831f0caa11844cd830086cf015412d80510d8a1e8c07089df06ce0da41d3899b04b601544ef87a300a21b1436d83670b6a198430786391a86151c1d483bb144625721ddc37f175625aa1d4c25b00a21b1402a89df01c21e8c1b38369074e16d431c8c111a8612ec2a380590cc2183c05184fb06ae1a7c51186b506fe1f145d5877b1f16441a1d3c055269a19dc02a8d2310850da62da909b1f5e35a46ba436780aa1e8c07089df0a62150c180836700aa038403b80a086cf096c02886c5133508f608d823c80a3015402883d10dfe0d44028c25b00a2038402a934d0c3a117c230864d0db21b6c3d189df06ce0bd4177830110fe0da41e981c902b24eba1b3d34d059e0e341688c0508723e6206fc2f505a20b3a028c3bb01be0bd41d3805081bf0eec02a87a301c2277c12d83c7079a0bbc36c864d01be0c546ba8367214a0c5c10e4367875246aa06fc0950c3a037c1b483671ad10f1e1dd917b01c20e9c12d80eb0c9a4f321e1c6d91335037e43f80de87770e9c167423d81c201540af83f52256524c11e883e874f016402a82c1071a0f4437f438d85820b2c6b282d08347291c422884b139e068a1c2c9770f2e21da1c1c4ab01f61ea2146cc95051a31c21b6ca0f13ee12bc50a436195021512196c08b10e10c96523836b04610c7e6ba919085ff18042dc86388463291c5348d7d04610b3e17e86db059d05ce3008172859f0cb418f832505fa015436c836d15960d841b9908f13a20b3c17f8912859f0bf402883d3064a28b416742ffa6ba)) (q (ReplayFast.packedGroup 6 0x3ba113c919074a238a0f1c1e3158232bc20c8cb283c7078c55f841b1961078e20b88aa83bb276c1b041c598b6093458b41a38ce619e4198418d8746248a0b9c26f169904d641b92850d7a261a094c129162104361d58372817b1b6409a8055017a043403c8f9913363cba09ac0bd021a04d402a410d817a0154a22808b08be111c5df93fb174a2ee45ec817315060824086417397b6292408684170042082c5ee85a10b8a0dd45f0846f1a3d02f602a8ba100aa282450581a3020202fc57385b90116180410c81c50db607742978e5320de05cc0c6807f017a29620eec36b08060f4a0e2c0550f2204020d1c0550202041e1e1808a82032f7c4668bbe81fb3e047798702817f02fc080810703ba01dc00c805501160f0c15040bf820e015404f808b01fa0c1c2308f0d08be1164816940503ba068c15182a5017e057c4fc85451a861b6468440bf81161184786845f00aa02fc00481fd0542209c0e240bf8aca159c45880bf146e25844f794bd1499068e0d1808b020e027c816940503c6192470b41e380aa2ea40ee80751406006404380e70552461a0d1c09f00aa022c0839405034601d45bc8a03010e43a40e2c64d0441068e04f8055011603f40839113060e1184786815f08be19342578649020e015404f808b01fa0c1c2308f0d08be50140d183cf051a09cc13d8285184d068e74d815e820f1b64029c053079e015404f81a30116116c08382d901fa19340e284a9055619740f18a0b046d078e1e781e2838b015404f808b01fa041c16c82df0346014c3268649038a089c1e7809f05b2078a113c3650465078e02a93e526b22f720e2c08b0c3a115422d81dd00aa0a9c0c6831706320c6c42189d906d208842ee85cf09aa37d47c84053813e041c16c808b03ba07141538052838b027c08382d907a601540d1808b08b6111c32686db0c9218741138009001e078c43f8f75057e162c32d81c513b2169c0bf807d1c2e08141108751002607220f1c09f020e068c32686db0c92089c02a808b05be0b6407e81dd0556210c0f1899b0115078e045861d08b60f4c02a845503c64f946d6822f04fa08fc5828693162108be3198c3083c7061402a81e307c637d4381818b07fe2b0ca368430844f022c30e82d907a6077411382ab0552210c00c84070402177411084eb00c6209c01c8f3f0391089e045805510fe2bac7ba89d90f5204040c381991869068e04f808b020e08bc16f805501fa057c4bd81a3086a01520d1c09f020e0b7c02a808b01fa08bc0af897b044e08cc1b28107013e0b7c02a808b01fa08bc0af897b044e08cc2fd82d90e7a0f4c02a815f12f61b6c326808b0c1e002403f823d0372215c79f88d709b213a4215807114aa215443088af0672068a11ec44700260a34a4786fa84670afc0078aea845f156c4274227820e0aac0e241a3846633144474107932a027a07ec9eb0cae0b84362868915961b3204fc055013e03f407080430492441430086c5011616d40ad8f3b03c6156c4b340fd813e195c02a80fd03461b1411383d308d6444c02883ab18ce145c08342278d8a0b7484e41a3844e03f604f83d101fa022c02a8b9d269a03ac36c81a2836323b41cf82448347077411185ef14ee34ec1b1822f1b1503f604f865703ba015407e825b147a063c03c81b106e20dbca0f843d034506c607e83dd04b5068e2c085450272156c34040fd813e0154362846108be03f46bf89df0f46068c6b487f32365068e6bf80510372026c02a40fd80aa03f42fd818100a103f622f8461013e16d436283cf1756056c3268f3b1f6a46941dd802f05c603f4260805109b206e41d44135a226013a07ecd7f06e235a204fc1350116015404f84a50ab603f41e781a30ace06e40d880e108be0c046f68a030a863c920d8c0fd03460f3c09a808b013e156c02a85fb047a37b426c81b08347027c09a8051034608f602a85fb0116156c252845f08aa44142a283710389068e02880550c26027c09a808b0ab637b4269805500a21804252896681fb04d4045809f0ab61294207805503460144300823d1bda03f426983d30c1a0d9432e8236847b117c57340fd8ab6131c07e82db0231068e045855b00aa08f412181a2847b159c045855b094a077402a80e108b2117c7868ded1aca13641c082db0f12405c1e9858b0b2219741f184b1034a23cc079864522da26e204fc40f026a015404f82d1047a0f4c1c6911300a24fb41d682b90fd60ab408d82f4847b04d404582d108be1164230809f02be103c02a823d00a235fc1b885fb1416041c2a2811b06d908f61e6813501160b4422c8461013e103c02a9069047a17ec6bf837110990b461a6809f881e1b6c09a83d10be2444c04f80550812048416887ed0fd506c657281b08be30f44207805500a203840dc838d16a6046c2f842b987560eb415c460d87a60d940c682b8881f04d4045860d08c2116c956840f0699183602a860d01c21844309c37114d1184609a860d01c2180402a91050492259a306c1352226022c22f860d00aa277c02887a30fe636ac6b486c110fd183602c80550bf6026c07045fb8a8614dc29e853106de08da09ac055026a096c1b1836f06e2010c03c8055031e28f406f8f99014201644cc855b0e8117c617a82ce8bd73cf460284388b5b2b5c327401d803a419228fc3910a3d0f1626d84a90789) (q (ReplayFast.packedGroup 6 0xcc40f69029063a2732016cc57060e015c55d8c57005a03445b58bdf000608bc10c402d836200b40018864805b315c01681bf04160c1a0dfcc57037e31e41df8c9117be015c00182210a5208be8eb9487048d06fe62b802d040e0c1a02bcc5700ae09ac6194057837e015c60d41bf841200b202bcc5704da0a0c648946316d500b60168c56806701fc0d2836b10e500c65238fa2805b010c016830704ea32448eb8bde805b2dac13b8c568043102c1af401f8b5e056a00dc6670aa23b52001c0030192315c00d8c010086007c65385ef0be60fc46508c9b0b5600b40108abb082e2f7c0738b6b006245940df86eb0eaa0f942568033041e08ba019c2c118f229147f68c6c8043006c010401f8036010c86f85df0036010c12d8abb055a007c5b5803100363004064823f1941007e00d836d0085006e18c8ca700ae006c00f82470bbe00cc07740578036007c1238c570412085c60d826f16d600ce503864e8037315c00d8abb0412306c1378b6b01d22f7a00dc1eb059e07b400f8b1318ae000c064801b052e1c9c376803318f20c6c180833f000100ce10a8207194e306c18080568037007c589801b03da015462b800301920d8463c8215040e329c60d830104de093c0198b6b19360bdc1c48d391922463c934436183d6074619e82ce803f315c0e881eb04a2007c1678c3306c20cf463c4361840e0d820e8c31906c6315c327871f186609a40e88b6a86c70a3c62b43198632315a117cc1b0c9609c4655401f8006007c7978c3318ae08bc105836184ca306a117cc5701920a5c39386ed0dc2007c0f582cf012607b40d88003194e08bc55d83010002050419f83628603102c20c83f1193508bea418bde803f315c81580030192300412d804300f208bc65385a306c23c04016801f19362aec034806d104e0394a4183ef25de3494180436184b6010c03c8003014108be62b81d1045e2daa0e8cc57000603241b082970e4e1c641ba8c01008607448698c9b157647ec65385f326c10dd61b08c5701920a5c39386ed06ea06c40018f2f03d62c4c167838101d22aec6508319194e106c0008057067e306c1038c788703000c9348d5519362c4c65080f50896085c4d58415194d0dd61b6824686c731e410383590a46306a1b0c00306c21dcc1234361940e32ac62b827118362f7c32780e70416010a001c00314820d8462b825b055a192c1b1836d81ce2f7a1b1c52919550d860018042845f192c13b8caa8043437c0214003801a021c01081eb18ae000c180402180422aec043800d088e032462b822f03620c040a08003012a326c7e3831b8632329a04ac1d7012a0d3418d8702869b17cc5328d351cda04446b0431b801a4b62117c021149e294412384671aee08bc077864f021643242ad822c8043021c00680690601000e0a08ca1088e03240108099162601a455d8319194e106c00086eb0de6000a18cc64b041632ac183c271183500860a0844701922b2c0348c9b08ce2aec7e38020860306c4a4242f586b61b7a10cc275192106c605e83cf19221cb463c86d90db6015410c81b104b6010c03c899b0141086636d86d918ae086402a8835052221ba10cc055052221c20d8c1b900b206c44ae80a3089906c634f8cf9036223b445283a5067e248c3ff82ce838b0714656410d801a0bfa029c63105f901462da89eb00a2146c0709105049218043628639021a0bd4180821900a60dac34282e907a63cec340864d0c920b8c20888bb0ca60d7c1c18bbd1ac2046c3a88d3480a70144362810d0602014c05e83cf1ca50c064f580510f220382171c21908c904364f5805101c2180436285b50c720924882810d06be390417184bb12cd0b8e4f5864d0602088c4f5805101c20b8c572873d01e205647c7410d85ea0434180c2e90fe9043608682f593d6014407086010d8a16d431c8249220a12f425d8e4112cd04364f5864d021a088c171c9eb00a2038430085b50d8a18e4006883115cd04364f5805101c21804086806b1f1e507a086c9eb00a22b4407040518d8a27ac88989df0f460c6417a85b50c7200347da82e306021b748d9810d00a10c0636285b5063218e423089eb06020c1c00686c50db90c6636285b50b2217f430e8b8309761a0217ac64d05ea00541748fc085eb1b142da863908c227ac88987a313be0cc432a830105ea0c1e02881b901790bd636285b5057e18e2140c55d26620f8c271828113bd0b7626e83c485b718ac1a280a100ee0bec81684e3269a075c312818b0be6411403690af12e62b4c1ff8622835b046c7f240218ada2b2c64c902d194e315464f82db035a039c0758b69192e2ae40108bad0eb2459216dd02d0ada329c62a824128fe30c20d6c1f30b0206b437f42d18fb64d34006947f05a2073ca2242d1a69a003416d87db14063e6403b903f269a003416e883100f6159c0eb8acb0b7e045c1f985f31a6a062c1ff82d085bb04bc9a687db05ba2b2c22e85bf1cda3a241f942dda69a003416dc3db1d1a1b72168c76b0db90afe00686dc85730b2c17742ad8e3e193a155c1db0906388c202835c854f1e1c595428d9002292a142c5d3239909f603a8468804b009437a427b8396021c0e74245926e26d449d42438b16160c31189bc847f007ca4d423d89ae3e9a11bc007127d08ce0f083308307003c5238231139e060c2a2422f940e) (ReplayFast.packedGroup 6 0x4f9400380130196199c066402f8aba330a016c1d703b609b2011c3b100270c6400980590116014401186db005e028c8bd831b00aa0d440f7803f0ffe06e441083730db2075c15480c308da281c20891db0baa121401680651b9e063202cc6db005e0144045864b0551014601780511e5e004e36c84470026008a028c051005e008c05e80e700b2193c1058b4880b3015401786db007e0c641b986d9207a1cb4325813480a31b6c01f80bf02b900be36d831900a2010c02a818f04b6057c03c803f005e008c02c80550e5a027c729882105da028423190e30306046a028c0550e5a027c26880510571057e18c803f059e008c02c80550e5a027c729882105f60b2c1618043024212f423189e280470154011872d013e134415c80510fb5057618c837280470c6401186db007d008e02a802328fe0dcc0ae89d103de075c4b4841100aa0dcc05f872d0bd204d20aec02300aa2b2c8168a3f28fe3e649a692850bd60f54390815e80471b6c011410785de3282011c0a303de00fc06186ad0a8606e41b987ff05820d6c36c81ab017a01540ae89eb0d0212b40e481410046192451d8107291e1bec6494023817a1cb402a83bd27ee0c6c0d681b5036231140118b8a836b2bdc14f8ada83630d8c57d8b8900470be401141ad80aa0ef40d8824d06c60a7c56e415d814607bc01f81d7018610442f481b90a6a14ec0d580bd0e5a0bc40e4815382ba4a1c0a985d8835702f402a81bd036a00fc0dc909506e628ec05e81bd007e030c35681b906e6028c3ff81ef036a425439681d700aa421c46d8f3f09b206ac23685a90442524405e81bd007e06e472986d9014606d43968055035a19241a583e727ee0c6c1918291089906ae05e81bd007e3cfc27584e9014606d40eb81ef018610443ff872d0552041c32685dd04122954430885506723214626827316c1041e01f81b906e6015406185431476041c0d591f903e9041e08382a883eb0aa401f81b906e6028c0f780550db2394c04582e30c9a030c304941f0012150c51d81d708221ab41a887ff035636ac79f848109d60f9c2ee807103ea29544308855045221c20d5c03f03720dcc05180550186150c51d835107a61ffca4786fb16c609dc0d542a9814607bc01f81d701861044071c5e90c9d030e0dc803f06e601541bb8185140a028c1a88055007e06e41bb818506e61cf407193f703ae1cec6a8906f10421ffc36c82ab055201640318a5901862952154c44d0c7e0e64983895481c7038c65541b98db2028c16c803f017e091c1b8836f00aa4fdc20e8319017a0a8c1628a4305520b1c16f81b9148e15142ad832316160a4602a83a310c224741488b0086474d4c19c87e485bf0b1415482c70146290c01f80bf048e0dc41b780bd0392015420e8247148e15142ad80650c2a06c2163c0a305b2015405f93f705c214241cb85f3038a0c8c0d842a9858a02fc12380a305c20b6416f803f0552015416380591b5614241cb8df5223a340c196838506ba2b52163c0a305b200fc05f805527ee0a8c22642c580aa028c16c80bf27ee091c16f803f05460db42df83f3021617cc236822100de113405182e1067d038e02a8c59049a2c52051c9950db20b1407180a312ba015436c82cf207a19a40e240e3932a06c416280550e5a4fdc4e88327059e071416980e3049a2e22162c99500aa1cb49fb81b106c60b3c16382c513d62e241268adc86db01540af8aa510210d86126800281c7038c0e2431d8d26033a016c02d05df53b4587403f863200fc02a82ef063a0d82177c2ef017a0c641b0803f07ba0c6c051896a86471a4c588824d18a900fe1b080a305de40ac18c80bd00aa091c191805515e606e409d803e86c301541778361063234c4172436180aa28ac1b0436396060934621436185de02f418c8d3106350cfe02a946903890c8e4b582e4863b04ec6b8431b80aa06c40d5824d16150b1e9fb81c50a2a0b1c1268b0285df015417782c10e5a02fc50f82fb8586014416542ef85f6022c02a872d063202fc177861d0c920c6c1e1831d28ea0c8c6988dac863b183c104946710de20d4438431b9afe022c22380550026280c61a42ef817e1cb402a82ef00a2134218cc3cf01790c1e21d90d103461032136c62b17e209b2180cef917290b762bf858b09950ab6186831709a109f621d840501761212136c63704b5093e0ec81ff101908fe16e8544845f1b6c00388648433188c36e416598f628cc6234057a1de107a001c057000606c44328007005b06c45ef8c57005a015c00180d1851e2192016c02d00ae000c068886910de328418a848f0a1e01bc678886a81a3000c0e7402d805a034400181cf00ae000c43781410816111c0378abb1f8e000464d86eb07ce1c5c43691fb198a30043c181eb19fa217c3368fac805b00b40b28caa837f12d443740d198ae00b465580d102cb192c65340d180ae000c0688b6b10ce073c0e68865034232441df8ca118f2106c0b18aba81a302948158057005a32ac0018867039e07344378ca10836124c1378abb10d6306c4e3883100c63b8c10491a709a1015e02b8c571942036c58980d516d6037455d800d21a5015e0168cab18ae328406d8b1301aa2dac06e8abb17be34cc648902b04fa06c40018a4f14a220c44e38b53039e073463c8efd077e192c0378d45094e059432086430cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x302406b85ab1e01036e0068011229e006c06d86d70c7216dc11440db802e18040bb80e0803700448a7801727b6325a008c00d0036192401f80db21a64f240088e2281b7064c01fc0e501d6528a015c0a109aa257a00dc02b007e094c32486290036003408680db200e01c47b484050911036e00685550a0a036c417933c81b7004c28d8d25038e3dbc400822f032a084c0f588b318ea2c1406d8c46821b00fc28d864900560d14006810d1a4a15540b1815502b252c46b98d031f4640f42a084430915043601f802b0c520d1400d860f000e146c109822f021a06dc0098209160e089c1bf873923d5043600981eb13261a14081403f8a361924015862900360034070803f1a4a528c80380391a422e4405c807121de23e201fc0e10a36192401586290c3e006c2bb803f007229ac4608d2106ba1fc429f8d51017100fe6738489090e10146af807126260102015c02b0c921b5c2bc85770a3600fc0e7903a807f146c00685630b72287c109810d0c720da42ff8eed1e9e350c243882f080a066418f83a680571924a51802b0b720972015c649003608bc36b800d1a4a0c7c08186390c0203840948213007e1a4c63a401b8026003485986490dae006c2dc802b0c7204342ff8eed00d20fc42438b7b01d20c7c9f2811d104620f2015c01b0b72146c324860f0c3e001c00986d721660a54a6e811d01d21b8c244848704120cc427484e7088600ac1db870b03d6084c19582cf04620a3a14ac0132166238a00dc0130a361b5c32490b30c1e003407080d30c02073c314829501d2349408e896f200e23ac4b6801709e6006a14ac0e101a6146c36b80f10dc6121c0e08331010a357c015c4870a7e122420284e71c461dc415a837f00560b3c13dc1dd0463004c4c7889a83bb004c49f402b802600ac58341cf8c02507c572800f1c4506fe0098477119d026e00981bf10c9014600980510c560afa028c051013635da0c7c71f04b5026e00980510a82026c04a825b0a6e14f4298800d031e073c0d9871f0c9e1b7408581dd0ea6400c1b583b506be297a0eec013012a22a404d818f001a01440e781b304bd073e009825b0a6e14f429881cb030208c20c7c095009d026e04d8050812b004c56580510a861504006809b031e4154a2280eb012a09ea0c7c013001a193c36e810b1ca2400a028c013001a366c028413fa802359a028c013031e2b2c271829f03ae04fc00686e5039e021c028824703963634034807f069a1c0c728855b1d12045c3c581dd207a44c43ec41cf802604fc00681cf039a04020e7c013027e1b940c78acb09c60a7c0eb800d052a3a349d98139101a394417389eb05c210fc2f487031dfa200400c8e6d00ce08040e7823d06510a5600982be839f004c0e781ab179d063e021813f827e117422f8d37031e0a544e7825a852b004c22f813f08ba34dc0c7800d010e1b7435584bf076e1c2c172421980261afc36e413f831e003414a81d70b7e04fc0e4c623013d04fe009800d08be063c14a947f03922b2c2f482190baa174c30b8b5305420aa41a3835505ce0b4409f42a980261b7435f8134843317a422f864e83930a54a3f82950b7e075c0c7800d0392004c2f482188393004c14a84d90b7e2b2c0eb818f08be115c006864f043218ec86886dd0d561afc09a834706aa0ecc0e482e525a60fb428f80a5072221942b5801313460e544cf429588be1f6a0c7c45f052a063c14fc4a503161c0a14ac01308be115c22e854509c62b2c51e429197c62e9416a8b80851f004c469427397ca26a212cc0131e1d01ae0358016835b0d1c0f5821d03fe16340d64229992e07d621780168393004c4b283b505c9070e3d583b8837b01bc00b41b989f2124c14a901f0ae505460c08150836b004c08e41b183d6088a0d5c01313e206aa06fc22302b2037a0d6c1eb1052096a0d5c9190672226a0c6c013127105de69c8c968187004c1d9405380260ecc88840178186001c061801302ee005c4948949070e3a0c3ea874f00a624a474187d31bd6251c97d889d1c3633144a24177802e251c2a693011251057e1c8808c805f0e441499338802f005c0c4802e802f23944a3801710ce0e4446a829324964c1c1e4891b12920cf40f280a6805f005c4a388e50566219a00bc94702be005c017408d868240c492583c9249e0a3c12c402f8026251c4728393260e252491c891b023a00bc04680a501ce398c0b0878103862502046cf530d5623944078565128e121c31d89810e764cc44a2402f80260e4c04693071292203c296843b08822504380854b05fa3a7419e8781176e016200bc7c9016e39dc27d889d1236005c1c88edf20620a3c4a4924f0ed21984017894482bf251c4a181770312057c4a4818d1c9a25020c6c6ab1d1a021c157866104da063448d8e771b7a039c5238160831b4cd44a3417792862394056c0ad02ed057e003894311ca057c4a3889d273a458a0afc9470a9a04bc1be80a702be246c1a49301260e24a41bf8f3f1bbe4f3c3778d0a82bf251c27d937882bb004c0e740cda686193a065cc531552105c62840c3802624d205fc0130d561b7205ec65d0caa0bca051d0a50575027e00986dc8117056c1e040659abe091a02cc3931fae0f22028c04300a2091a02ac013126d014607a82170b5900fe11786d7001a091c81d85e50c723bb469c8b7b235a) (ReplayFast.packedGroup 6 0x3410f85750af20424020852b149502eea578667017502e608a80b9080a136c2748cf3002e18ec038803701a6006c2b186d70c96087c27f8e032526088c0e6832f211a08da05cc0110036045401b80b92166050c32193630dae190403881db0ac6192c10f810f02da1a142e0823282db192c949410f8076043c1028485008e14e4410828509d902e6008801b008604543218037001a02e4211864b043e4a4c102414399e601c400683ee822b01c40068115002e142c9068db10bda352208ac0370dae01c4069893b002200340ee94af0cce3d1c05d410d8d5625c206bd1dd003102ee7de83e100a901c600d8011001a349428280711b62192c67381d3008501c600d80110086155436b85051a4a00dc06981db001a01e48e580a103a6027437192a100e2192c9a092350912388c6af8405022a1dc4167837f04f501c600b8555001a13fc01b80792396027495086d7094a034c0ed801b0022158c327821f0c76337c038836b1ea6172411182cf23720cbc34e8e310cd20772038c07919be003469291cb013a4a8485981d30dc6028429f847b00e2286c05d86770cfe163205dc119237203e401d83211a3101c623d853f00f2337c00691cb013a4a8485981db00360fc4784858300e20b3c8dc8231053501c628284a50ac610840238d19252e0c4c75040378036004412d401b80e200dc00d857701ea006c2bb80370022091c05c810103d501c601b801b0a6214b40088071090a13a42bb81a9048e03c40204071806e006c29690d10aaa15640eb80110072085c327802b048e19040f681eb00fe440419880b90d0a1dc485981e1007500de006801b0aaa3e0429680371e56434c9064037801a006c2968559002e00dc86984870c7601c485980eb036a239c47788ad028501c600d852d001a00dc8698485080a13a426a8555269a027403881eb042610e42bb816c806f00dc85980bb01ce06d40038102817700dc00d857701e500de006809d00ea006c117857714e5006e006801b03de1e5406b80110c9e07bc00d8011021a02ec123800d0036299c321864103de00dc2b1910103e202e2086c011021907be01b801b01ae075c008800d0ac602d432786d70c7619043218a670212039c123910103da07ba0f8c1d703e207be39d87f8821342cc6928d1b036a005c47388ef115a23aa02dc76f1e8900de00d800d006e02c4050801b01ae004401540378036035c008800d1a8e00ae3278a07048d006e00d802b032600ac00d80d70022193c08481d70ac6091c20e8b9b148e0dac274840507ae0102015c01b01ae004432786410dae04240eb800d0056091c07780f101a6507c523806900da15e40c287f11a720d2c0f78036805700ac8a7805a805703ac015857a80b734e464b80168037042400d81812166035c008864f0c8619040eb800d0ac607b40f587f90172110c02d401380261c52122c01304890afe00984f081a3004c068428180260a0215dc01313f908de0098236856b004c2ab42af8026154a155c01308510aa600988648513004c14442a18026516a0fbc01303ed0a560098604851f004c17542678026279a12fc01304bd09760098a108473004c8d042318026442a116c01312dd089e009944c83f3004c41e41e3802627020e6c0131325072e00984e2838f004c0e641c3802620220dfc013039506de00981c68343004c1ac41958026249a0c1c013127905de009891882c7004c44d41598026202a098c013100d047600983b68207004c471403b80260ee200dc0d70022193c320810903ae07b400d84850b361fc200dc013023a042406b80110c9e190c0eb88ff095207b420881eb0c821b5c00685630a82110c23d801b01a641540ac8685132607841dc83770ee20ad432d803b09da15e4a098103045d00ee009803b008e04c43dd41598026075c7b6948902b634640e18820823b004c06b914f00da346c9f481c6821b0104123410981ae004400685630c9e1b5c32086430212091c9b182391abe1b7c26a84db080a0ff4041857b0a8a46cc8ea8f6d021a42cc0db822f00e22952086c00d1a72004412380d3008207040f580368213035c0068109229e01b46c3410981ae37e400680171a72325c1048b4881af003406b9235088604241178217013a2952084c01301ae48d422085410a7e00342f98d39002e16cc0eb90b30dc6085c0778f2f0662006c1db870b2586032a06bc64b01ae042403f810d0af613547a7941f03d602e2086c10901ae158c02080b9033202ec0d0810d0a7e291c6af8d5111ed043624184db045a07aa084c1090022091a084c0d701b700343ca40d7802642cc36b80d701ce496c08e882311c5035e00980110dae02d485981d70be6082c0068d390b66158c12380d301ae085c07a81c10bd2085401b8f6d23960d740fc9489235e056c3a1826722122bba01bc013059e003411b893b0212048401b81be81af34fc20e8a4703060aaa008c64d0021006e009837b06f20ac41dc40118022453c00b800d02ee192406d8629003600448a78017001a05641f880e101a6453c00b80d7021905661ef8c96821b2bc45648a71155a2b1c54685e32431035e07080d3229e005c7bf810d02b2178c20d8c5f1632301c06b8f0082b3004c8a7801701c2034c7bf810d1636318465b80d704e208bc61090b30446442c13a81e2821b105c20c8c63163e)) (q (ReplayFast.packedGroup 6 0x7c62c584a90ed5079e02a849d0305042e364855d0abe079c7c0810b044a08b40f88017045e1054118cb0d06c23142117cc5506c22c420f8c0cb00da07c2116c6c90abe079c06581f11e5e03aca22422583ce07e610b80ca83e31b242ae855f03ce042c2ac805903de005c2f9805903de005c9a68f8101b601bc21741ef893e126c4a741e78d92059a085c55f02161b24083410b8d92042a0eec1dd039b001c04f41c18382016200ec4fd0712049c19a9277249638a401a859f0f9e1f4c38387371bd63ca44e988b70ae6106c00e418f8132063c5f78251181a09a45a380e71761063e54981df043e17cc2f7801707e2307420b8c1e82db143c00b403d82ce010c04c803d216a05b4869825b00f2520c815825d20ee209c108801725de239c476852709322cc41378bb2807b010c0b3809921a6096c03c94832056193c01e8801051a381a01ec04302da0974327847d02ce0264869825b00f2520c0c78b31178609bc5d9803d19be3b6c3f4824f013d063e476816700860264473847d04b601e48158499091e005c47486e31e56027c296880d01b105b60b380430132096c03c858882cf010c12d816d1b4201e40b38f9882db0134065416781d6013a0a1c4fb09ea256209fc26904d629f206ec68f0f79032e06e80cb027e117c9ed85b707ea12942838bf5014201dc03d814309c20ffc0e68ad3266207c20a1c0dd019604fc22f934d27b60fd42838bec827f032c09ac64d0451032e06580591df6280c06e410b8006314c0f382411e5e30ba065c10b00a24114065410b827e042c06e818f027e03740c590451f022b2c2df91990a0e17cc0e580870c9e359c103871f026a072c05080770c8a027c8578d04826b40ac36b8555014232fc09a8603082246ca09fc0dd019634e40a140cb802e037400182290196192c125813f0006092c00b8167082e328c0f3820b04e230620b3cc9d17f6082c1388c16827f2a2c105816d01ce2a0a06ec13f002e07bc0b3800301ba041c0658417049a2c32018ca07006107be0f7813f82ce04fc07785f3005507be0b3804300a234e20d0c5e7002d059e326813f01de059c07085b906d2276428d82291596068469c8f81047a141c6b38de7039a07bc6a687430b92020414041ef82ce03842dc81a104523e0469c850706d2276409f80ef047a379c6d880f50c7207bc6a181f18aaa027a0f7c07d0332031a0e6c52f0bfa188c6c741a180a208a20b3cad1027d05360e38100827f519c02c41179552045c62a40dd9552093453740db82ba0402043c22901b603740a6851b01ea03bc0438167005619242db81a101c234e47c08acb027e141c11083550f3e0b6411c81c918560a3a0d0c0ef15ca00aa0b3c22901b603740a6808701de03d428d821f0b7e34e47c090a30a0e359c3cf81670c9e091c03f9101276e1dc20b3c0db068a027a043c051111a18bc12380ef00fe290404380f50442059c15b81bf1f364304443416780a22904043829f1fc2156c6ac85331a8a06fc14a834f1c8e08940b3414d845205340288098829b087c7978b49043e039c7978bbf175e09945dc40dd8452016477d946700ea087c0eb80dd1a723e04851850725ce4dba06ec22928ce3bec03a814d0006111c02882510342037462a8c0f18a61df461140dd81ba30641328c2e83432aa454882651535036e114800d01b634e410f40db801a08a406d821f01a206840738f2f169106d61739452834308a406d821f01a215dc0e081bb001a3e042df8ead0a1610c420084db1ace1b5c008856301de064c12380c7001e01f404085110a8a350c0f584112366425a0c9c01113a9036e02c8efb01b6519a0b6ca91157a0a0c53c40ed81da1d7402c415f8b4a11243ab8bac82a306d447541439a52096a08bc41918a104564ef87a30d8232fa087cbdb17b210545ee410998e631d420a8c7681fb314c62a841518a1037e977885081a3349407e40bb8a7621ca05cc0e1220a092468a40a783d6068204dcd35002d0236335801c80e30ff400b4059845e026c154886f09f601c4053839100b221540ae9247011a216c2a38dbd0ade2614430405985520e4443784fb00e21f5c02c886124720cdc42d80b910d602ec23890311c52034490385df06aa07ac33080de817704bc87788f914950166154886f1c3621b42a4839100e21aac3eb815106920a8c42d81c7198a26043c087830f0a18fc6e38bb719fa1d7c4359009116a1b3c02c88c3002e0c542928e0f10d1029e03882a910de029c05d88551fde21b42ae815e81770aa4053833d10de13ec03886ab0fae0e4405d90311cce1a64436866117d2034e2ae83530a1902ee15480a7067a02e443580710d5621bc430923910b60604445911d10d2005c18a8e7d1b9621b4330855d04e502e6154886f09f601c43558e4d273621a43e793811d1901c61548071014e488c431407190c60aa4437807126fe21b2038c2a91c364bec42a405b8a16005a01fc117249100de8cb848f08a21e0a00dc0ad11cd00460068011003600dc038822f04b6034c02180e5007e03ac31d86d700b61214296810880b7349485983fd002e08b40da88e711d607e402d923680e3032400d8011001a214c00d80110326010a020c35b04ad00de679801700e200dc069800d12761b5c02085df01760772020c115006e02e426a864326c61b5c26c863b0036) (q (ReplayFast.packedGroup 6 0x1542be908b0bc2005a01bc02b0c4601ea000c03d1f0216fc10a80011a72141c0eb80310056029c01b8be900ae0c441318537030a1cec3d591c680af00ac6b3858c806f00f47c082151a72141c018803709c210c201bc03d1f02085469c85070f3e00c40eb829f1f0234e42df90af000200f40da82150056029c36b806f0c46015c93c81a30ce60e6c28383df20fe0ff403e8089197e020c00c825d00fe23b444888e711d213f42a5803680ff05f4682864e80fb091c03b851d0c160d742cc8efd018d01be7c085bf215e015c93c803d042a000469c8507053e075c01883ff1ed61bdc91782ab0f5604f409b807f01da01bc533807d046901fe2df90af053e1afc65f40579f0216fc857803d036a000469c8507053e075c0158d071e7a3d9402b922f0c46165c03dc39b0d9500f669c85f303ae16fc7c090af1a72141c14f8031007a19f436286bf0442359c218823d0f3e068c270807b197e4dbc32784e109d2341439d8d8502fa078c219407b9aa6091a01ecf810b7e42bc69c803100560d1401e407794aa019e0778058807b075c28386cb1ace188a000c031053e3e0469c85bf215e00f403392790a0e075c000816f1a061394096801900ee01fc1234001813a3e0469c8507000213845f68266800300c40eb85bf053e3e0469c90af007a49e4033809d0002091c3398507245602e4303929700f502e62df8f81215e00f403382150c9d01ee9cc81a28003074c015825102ae081c93c821500ce141c91581410816075c894807b0172068c9e480c91d6234d4270864f1a0a1cec01d903714ea0004378874510ba02ec5a5818f03f609940b940bb9872099460f40b98a0e359a03dc02b00321f0498f807b04ce1afc998409d80623e0469c85bf215e00f4033850724f2075c87e8ef102d601bc03fc6bf0ec501be123835d01d9019e3629278807b34e42f9803d1a0e16fc857829f03ae00ac1a286cb0a6a054c311403d9f02044c69c850703ae00c401e80090dfa08549b7403d9f02075c018802b09de00f4049879514e6016201ec02b01da01fc1a28246806300c401e806f1a7100f6018803d00de3c2201ec031007a386c03783ee807b00ac1a2803100de00c41f7855d2812130c28982b8806300ac0188063007a019c6a483ef0b0616ec090809d0242096c3c782f2813b01b404e82610172057414882ce81733acc2b185590e56338c05d409580c6010a033c063006200ac0338852810718f49e486bf212d01de35f851c80cf157401e801500c600c4015806d00be0fc47848d550f82160c67180eb059e0fac80d8367052100f603180310056072c03383f11e120fbc2c3858f1d6612942ae86ab00ee096c69f805f00f2108401e4077a6665244439826080cf018c018802b00da214a031c02b068900c601583450061015ea189278806334e403680570b7e42bc7c0803100c61afc39f863c80c700c47c080570b7e42bc35f8a0b0c7900c669c84250b7e42bc7c081d7216a00ac36592790a6a188c01885071ab603e40f5909680af34e40368d39084a16fc8578f81053e42d402b821300ce018c33e82b5059d018e02c8247019e05d4086824700fe193c5c88a2902fa349a02bc50703ae00ac36592790c4607ac08c80f90c2e00c62e9864e805700c403b80430196020c10993f703e6072c10b822f083a091c815802b02161b5c06d80630d26071435f89eb13a2147402b8a131dfa0532041c03100ee010c2de803102ce01de03b807900563e6203bc0310056096c9a68f99012a10fc800403180ee00c43c84077826a0f1c065802b0c561b5c02c81ef037a02e2018c0770196287c09a851b005600c436b808300ae02e2041c031026a00ac36293e50196045c094836900ee287c0e582130d56016408581850a8a020418e4031819601dc50f81cb04121aac08b81350a36042c39e80830061045e09a80cb0216045a05cc15d174101de315810b00ee02e209ac62b00ef4d34015c02b0c9a01da08bc21701710286550841508362a7a042cc41187e105c551407780ee02840424115885e045c00b4085810a042c05c802a810b021403686d7010a062c015851b00ee042c36086c50c5610bc11e80ef143e3e040e581152932141c2a2808126dd04560e58199037e143c1aa8de7074d021600b811500561b1404293e50196084c09a8693021105460cb822c826b00ac0288fc4810b00ac360851b00ee042c36b8084822b1b5c08580770056146c3608129010b2b4450f80690412072c0df873d02fe00c62dc8601010a192411f402b822a0544018802b00da03ba018c6d7022a0544021803115964112018c1150086085c112810b02a21afc4f58135048e107403b81cb05ce19f47c080ef00623b0c2a28199037e143c9da4151822a010c09a80171a7208c40a881f9045d089608a8167844a091a0a8c415020d04d608a805108cd045603b80a181d6032a03bc077288a01dc11b80a11e5e013a050c0a100ee08dc0b3810b148e025423140a1a88a01de3158237026a028412a81150b7201b41f8902d039601a403b807b173a30445bc823302161b043628cbf0502137c08d80df13f2054208ac10b022908ce0168bf4826b08dc11993db026908ce11b8233046e0b6c9fe423782022b9c08582371742282468a42378396287a119c0790e7908b60cc819b07ad08960858d7b0d95) (ReplayFast.packedGroup 6 0x6045298139199a115c00f80cd075e0abc34b87b71bd64abc4aa803f124500e6096855f02a600ac00a864f03f2068c3228565200a3bac21d80db0232056c0778097036a047c0ca8099007207ea0cacefd032907ee0c3800b28b900e60a981f90c9e00e432241f98abe054c0fc906a8073005444580db0e762e3c01c808683f304c47ad41f782ba2f6a0bdc1bd02f507c6167812103db05745e641e382da14240a641db840e021a07fc01501fe1eac86a41d58a8a3d0c9ea41c78daa06320aac4e902aa005a0d8c12d037a06c20d7c06d025a06c20cac8f901b506462968f708313127c4aa417b81f2005a019c55d0d9619cc0d1858d0c1600cc08e414580da01620a0c0b701e502ae08587cb002d020e096864e80cb29cc079404f8c9a013a018c1370062005a017c065126202ac483802f1fde24bc0ed855d00c600ac0ca833b0106200c1c88f570e6a08ec496866110f61b2a055c02f00ca24c427e80ab03ba42f43c08dc726fa0652055c02f032a0d0403281c7122e0d1c49884fd028200ac0f580ab0ade1e0c3c28cfd0ef605144978e9f054a046c7158188828b00ac0f5809500c6096c03c867d0aba0362055c02b03d602540418065126200bc2a58549125624bc0a280990cfa3ff41ef81d4810706540328931005e02ac49683910616393431f892b0da61f4c6f58cc522c624bc0ee8131010502ae03880ab032a0194498802f072205ec495868b0c761b4c3e98deb198a458c49781dd026240120bdc0a5032a00bc032893109fa05042a5856f0f02486c47080b702ba0a4c24e8bc2815706540178065126213f4055892d00e21224242863b08760e44495854b1c3d02ae0328195005e24c40a080ab00da032c03380991c9a24aa089c06d01e502ae0ae80ab092e2cc206dc43b0191020e015809902e501960038194807f2074798402f913200bc4988065044e0034008892b223e24b2017c89900ca00bc15988e0805f036c06588030ad201940ca81c7122e044c113802f260e0cbc19e81dd120e508401f81eb125e33143c087831b8e1d8404a808326f6088c044892b0a423304096411380ca0f2c49640db81b624bc0328195044e00bc983833d03ba386c48340db80ca06540898cc50f021e0c3c28dc719fa1dec4be92b9120e07741a4802b07964dec496869d037a07ac06d81af1255044e2b48113122d05c603884888227071c0ca406580ca044c08881e3032a071c48b80690196200c41c81eb03fa07c40fb411380d2078c0ca81c7122e019401f892f0692032c498924902da33143c18cfd03d607dc0d78099125501960ca81e3038e245c1a7890703c606540e3891700d224c40f68113125e019449581710366238466280670f02029490d4171826605c48c2816c80cb06540f1893100d2019c02c80a5036633144708781071e03140c885250cde07740a9806502c1044e0f680690196044c495855b1471044e03481e3032a071c48b85091f4a06cc470922b022607b40998931100605ec496811d23ce07f400c80b100cd07b60fc890700d2032c04c892b012607b40f18195038e245c498880303f608840fe821b125e35240fa8f1507c20b341698c7284371424277922a83f7078c498806901960264495854b032a177c0968499067a382a0fcc0690196241c0f18195038e245c49888030436088c0fe85df03ee0264049892b00320a1c330812d16560cf46cc41f780d2032c0f9cd6300cd00fe284803e83e3024c00c41e38382496c2ac81db839a06520e9c49917b5073e2dd814c82d705b4035816a838f0bdc49883371a62477a0e2c017224e04d2064c0710909030606480c0836f03240e3415d8192057207ac0c9036d016607a805881e303c402c40f381e60162036c06d00b10186030805880d701ac02c409981320162073c0e700b106ee0dd805880bf017c02c40e581ca0162059c0b300b102d605a8058816f02dc02c40af815e0162049c09300b103ae075805880bb017402c41b383660162058c0b100b103a60748058837318fc0dc40838876020a0dac02d03e1067e0ed81ce833305f40fb4197805631a20c7c2dd1f6904e62ca8138831700ac65e418980562c220c2c2ff04a505fe015824282eb004c15d4173805632e20b3c02b19850566015858482af00ac6774153805618da0a6c40b07e504f620583ee802f10c400b41378856005a09ac42d002d04c61f38016825b17cc00b406d80da005a08cc3e9002d045e213801680c3018400b410d8a0e005a085c401002d03e61ff801681df005419840ed805a230a06dc02b186d033e015809e819b394c3d340c7842602ee1038215010d02e629f85411d860de2053c13704fd02761a9802b0d562fa42c781790661020e015834504fa23ec9d9406980d2016203ec69f00f901fe248905c80fb1b5c0ee407b8d66027a037c003013e015e70d802b038624ec75e8549198a05dc7538781032a09e4877837f007a478c731863b0ca1000e0018ebd02ed000e04f82cf000600ac1a284fb031224ec12f866d198a40c434a87810bbe0332001c09f005600541a980030d562fa42c7833102f200f6056818c8007027c1a985090aba00ac1a282cf002a000c3308ffd09861b2c1ec86230b7e13dc80d4003813e00ac1a286b3059e005427d8003032a05640988edd033e2804753859d0bf2334c14e854b0f3a)))) (q (q (ReplayFast.packedGroup 6 0xb042af802d009e193c0f5847d01b2062433e86750176203407681910b8602441aa82e903ee05745bf80db178a00a45d1405386b6014a05cc35b03e500be05c802e813b02740174033806600ba0c9c35b236d028e1ad80a2832306b4017401386b6004a0c5c35b10e506261ad847e830f0a24017418195fe00ba053c0a7005d059e0b3802e82f305e4017417fa9d600ba0abc157005d05f62c6802e82f70d6c39a417591ee00ba0b9c35b1a8105be1ad8d3082d30d6c1134165831600ba0b0c197005d03b6076802e82ab080c0174151a7fe00ba09cc35b15dd04de1ad910082631ff4017412397d200ba08fc35b1abd04761ad8790823343bc01741178e7600ba087c1e5005d03fe762802e81fb39dc01740f986b6337a07ac6ab005d03be1ad818681c7060401740dd86ee00ba068c2b1005d0336151802e818f0d6c08e40c386b6030a060c3af005d008e1ad8022817719ec00a404f809e003406780ba817f03f45858c8f191a009c64540bb8c5e001204cc1bf02890146115802e809f026402780eb0195013e0288099017603cc10b804e817702645bc80ca80a3026402880cb01d6043c03640ab82da01ac09a4005800a119a050c405016a1212043cef1003102062db85b10c9d01de4768923004336f4017401f861e46a415c40058086000600f81eb00ee02ec0109099001e001400082cf056a00340ee82cf0cd228640508c890426269a010c0770176034400f800501ea15dc2df80210ac607ac000829f03ae12f4a1c9489235e3ebc77e80870262004409680ab02a2006422285450102523a043c00d28c101de1ab80ba800b02ec1ab81eb059e007c15a80bb01a216fc002825101d6039c04c9461025a021c1038c291af2311a002c0c7017e07ac00081dd059e19a400f82b5017603440dd85bf0042158c14f81d718fa311c63a8b05291234ec7d7800d28c201b40558ab100ee00140c9872918560a5c6808d97104502fe0f58001003e02ec2df81dd059e19a415a81df0bbe082c34b87af0e6202fc6b98d3b27c63054138864b18f502fe167810505ad02ee0f58001013d007e0f5801f0b7e518405f81bd017502fe2df9461025a3e0405f855503d616fca3081bd0002077416781e324b6005c0e08f830cd202846838ca4817f02fc0f585bf28c206f400081dd059e078c33480c1067a04b40aa81db18fa341c0b740c183d600040ee82cf0b7e51840de81e303ae060c7678bd1005e05dc1a7922b1a0e0784060812d044103060fe81ff0e7616341e08317024502fe0f585bf03c651840de91190002077416782af017619a40b48d0717a9000600a8000807b004401e40a18022001c02a84910319023e0b191530205022e0e6803d020502160fa80a10109000e167833d0306000c081406580aa079c24880110319014e061811d0276150c29a853b0a5e1824577887300a606a403c948f0375014e29a852f0a8614ec43980790c122bbc03b85350a5e14ec08e813b064a022c29a852f0a8614ec43980790e6a0194029408b8a6a14bc2a1853b10e6003c19283051aba19c40f5821c80cb14d429d851b0c92010c1098209237a03740e440538c9e00e6031809e806f3b0c8408246806702fc1bb402180b614140a6401f801a027c00ac01f0bd200840b9815302c2064400f9039096e10fc2998539002a091c3278cdf0ba6175446f84ed01fe1eac01d88208043007c9ee800d059e157c0a9802b0132025c01081a101f2193c2eb803308c604c481c80d9006e05ec00b812102ba084c5da4037822e021a019c01f27ba008407c81a102a6064422b9039021a04da010c01f02a600ac04c857f001a157c00a80db004240e4184821903ee1d8c28480e30ba6175401984ec80430034015809901b6025c00f857f02a600544c58e8d07b617a432785d3004224040f181f68043089c4e28a17023a2dc200fc55f02a6005400f817f13163a3401b86a907b616fc12b401f802a00e400f817302c210f40d181ce803f00e400682cf02a600ac04c801f0c9e00842c0843d08fa190418480db006604e401f8a53005e089c0e3833d18ea323410981a51df500fe0db8bda8067159c4e28a1713e500860a9801f0c9e00e400a81a3039e4014322401f802a16bc311864b061200e4015809701320b3c0a9803f0066097c00f811d0042068c1838257138a285c10a9281055e2d72010c55f023a00ac12f8097059e054c21e92b508c60944010830102ea075200fc0150b5e188c32581530056007c11592b4803f00cc01f80150b5e188c325800d007200ac04b809902a6007c0d1830701de05344e286531e6e0334045803b04a207c41a7808f04220192019c03f002a16bc311800d061200ac04b80990072157c16781530ace20040298181199e0a3409c8ccd01160d94060803304a22eeca3980db892a0622029c03f002a16bc311864b061200e401580970132054c01780db03460c1c12b81c7042a4a0402940db8ace00ac04c800d059e157c0a9801520d610f495a81390b32118c128817d004212dc47d8f9f03d900fe00a85af0c46192c00683090056026401c855f059e054c0db8567007e089c06d843d256a04e42cc846304a2066c010830081b70b3c00680390b5e0c2400a8623007e00bc01580990c96054c1838257038e0854105833d02c900fe0158099036e159c2ef86610abe) (ReplayFast.packedGroup 6 0x6142dc806d0252518420a8848803b002c004801d0366097c98381dd005603d4011803b004a04640ba805d06aa07ac41c8d6b040205940be8158804b008c005801d0366097c98381dd206200241678e0112fa08ec33081670aba248491c88ea80470014005801d0366097c98381dd00c640ac00480f520620094167833d12fa008c11d894d0cc2048c0694025803a002c0d9825f260e0774031902b0056002408c80cd02ae02a400c4023803a06cc12f800b09f6152c2b787811b8e1b4c31d930703ba018c19e8f471c51007600580250356008c00e854b165612643c08e0b1b8e177c1c8800b260e1b4c01481dc804b00140118009001615a40df80e301fa061c06080a5016e02bc0598025129600b61c881b8804b2cac3c087850eca371c3bd8f2711424dec4dd869d0bbe04c406e40238046002c0128e4d003b001444f801d12390096011846f0012002c2b481bf01c603f40bf81870182039c0678025005e010c01680010c8a06840fa402f80c648ea016c64f008616cc0d0803301a20cc2011c005001615a40df84fb0012008c07e80b7129622842a5856f0f021e146e3877b07223c444dd86d303ba177c014c63b00c6193a011c00b0046247c00e88a08047002c2b481bf0356002405b807102e2121431d852d004607740b38661072208ea011cdc91065002e005800700450096028861f048d008e005802311da0094491802787160cdc78c896304de09c47ed92f4804b027c01181bf001200941a480cd023204cc476882500561a9c45a815702aa0064056815112aa15040504025804606fc476882500160024167833d071e3ea40ee80ad12aa02744ac81431c7219b43d6804f28524872011c00b036622941a085030012027c1c880231246049c01282cf02c2256425183fb0ef61c1c39b84cf199650b44e98f290606104c046402587223dea011c005001203d40d988a501c6159c4a780fd021e030405b82cf005e409c998895880170364081803d0305002600480cb01d6002c021811d01c1002e00480cb01d603a410b800b048e192461a400b823a0bd432740098012177c011802502d200a40058027000a488c9808e29059e4b942a583411c36227a013c09103d60b3a005c169004600a400485df0016009c98688a480170024326804301d6008c0058839005a0b3a013c00502d2177c0138e69113d009e2a59300804b027c011c1bb00221b5c045400b8012193400280090416083c108812d02f61744021825b0082024c08f85910c125184013800b009207f4023935f0146134402580230d8e164a011c0410b224d7c26880a302de0024012804304b618242fa811f0126014c0d980ef004601cc8bf8a611392297451086b30bed01ce0c58a270051014e0df81ab0942159c55885450336320c640815f18fd012e2b181c1037615dc2bc84a101de344a013c20f041605ec2e881d9040a00641f5804b0dae15dc01386828097082c10781d900320fac2e8820502d2027c01486c7004e488c16740278956072c152854501f6012a012c6470311002605d808501d6010c324800880270154007c48f0319002600280bb010a03ac0218629001251840364009810a004c05d80eb01c2010c0c9800f012a002410e89cd004a3cf408d87dd013d009600280bb010a03ac021861f0c52038408f80e9090e004c00480270952064c0398095017a0bcc02982c1039614742bb8561098a009406a810c80a7087402180e10326003c9758169017e01b2013c58b01d6010c0708193001e02540ad805327a2009a029c0050caa12a40e586770a3a15dc2b04027800a077416786851d9e51cc03685cb226a253a009c0bb010a03ac02180e10326003c04a851b004e20a415e82cf27a23ed46374009808603840c980090b1612a4102806900da08340098169017d004e00780531aba004c156851d057212ec08d40858176025c2c8858b0b06010405c80e70c9200140209113043e088c756808512e65184274810b040a0d3c949830d059e0f5c047802c810b07d408a813f010902ee00080bb045100a60028028817701b40f582cf01d600040b480bf018e06cc0008213056a042204bcead04520004061861f1052025c09c80ba8187062432740978452000410f80e10bb625ca013c02701d607ac070402782e6025c01386070662175c0f580eb02e6030a06cc1bb0305030e002821d02d201b41a39461018602fa013c005012e03a407581730c9e018c0c9818500e60364012c2c1004a009c2d181e915f609dc56a402797e6001413b827104ea2d0459e8acf167208346ae802709a20ae46838b3e804b05cc002806d28c2300c2d18025163a105459040d9858201b406ac00528c2035462a8277195103565a18b7715b216ac0f44097812e193c8fe80bba226019a04bc0f9026e024c0334091a446060a047c007011d013e8f187ac805b0014911839d005301544f28182802b00140218415046216fca30400d800a00ac1e387f7030a041a002c00d013e00ac0a98005012e0054160855f005a013c006819503d609b406c867d0cea02ec0a6864f031203b40be819121e6170c048821f06aa0ba497881f702ba035406d8b33165200a45924195805600540f5802b02a600140ca80970abe03640a6c0bb002a19f40a9855f005a17a4096880d029a3d6a0cac00d0056054c0028097002a)) (q (ReplayFast.packedGroup 6 0xe00289bf067a0b3c0008391260e0774015806303d6010c12d807914310006002800b0006003c00480a5002a253c00088ed0726004c0068019114a498438987d50da62f6c31d801b17b2112420b8415150e1934542401b800a0204a304019800a0034009800b001e005400088ed072620944a780090006006c05880b500323bc44ac813d07c22f6200dc005129e255489a83f90c7e006a006c0690012039402680130016003c00a800111da0e4c0528003114a04942809261001a1c343838149029e041419788c70676444416780c70301004e0078015000223b400980ad12a9004e005800f002a00044768393104a00240528003016202d40098019114a498438680c50e261c1c3a387d521ea45f401a8105022e029c4914001801e00544128009000602bc059801920d2002c00081d1000a00041978009001e0054001800b072202dc4aa863f0da61f44052894f0ece3c9c0a28773035d00060028009016602bc0078015104a00640d3800300160e4405b89550c7e1b4c3e787d1014a253c3b38f27086e11e426684c9028a434c1fb87370f9a33f400e8001033217244ac854f09660f7c0fa85df2065000600280030016003c00a8009072202dc4aa863f0da61f3c39b80a5129e1f443b38f27086e11e41fb84cd034e02cc0578825003200742558707099205143b981a521a6009400081c502da0482000c0050ace043446f8135002e173400084b91a0e067400f8d12804b05ac0a588a4803b12ac2b3810502d6066477e8343053225644c8810d2352248a00ac007001500260078025000a002c0038825129e000c00e937312aa002402f8014804b002c003800f000623b4079804d00d20114452401b9a2e1b4a007c0050036003c012894b001600b400e401b800a003c012894b0036001400583910c7e1b4c3e98deb016602bc2b38813000606e4662806d025a253402c81f5094a04343b98019100200048348223043e0c34974401b800a003c012801b12950096002800f1026002c01280a5016e239c1c8921b0f023314145894d03ba15740158793004e369c0b0816702f2247444f818f03450096002800f1026002c00180f3009a01a402f889f002a01144734015a112037a007c003001e0052009c005016a02c4038806b02da02ac00b8087224d003e0058013001e0e44052854b00062f6c24c807100da04b400b8e9d004a05b43c0921b1121003e009800f0a96002c4748029014a486c6c04029800600560e9801c8027000c00981d300da0022009c015001e152c005800310320e44009801d00ea02cc01288a1025e05ac277801912a6044483c82ce804b15a427e856f0f02371c369863b0072020a00ec0030225004e24c8012802b152c0018015004239540018144802b00140078015016e002c1c880af006e000c48f8145102e206c2b3854b093213e459593bd20e640bc0a387830f0a148434e86a301c607743b0877b266200ac4a983e1285a352c2274015800603c2007ce4d0017002c007401380062f6a005c005001600940c1805500062f6c24c8069025a01c404d400b800a015401281830a96002c0bb800302c6004c0818db90f021e1406287071e52013407980a50029003e01281830006003a009c005004a060c0b184fd003a02240e180550016000c0148013031a02dc844825880272cac3c2875f0f061d843c087650932152c21b80131f2a114c052863b0c1e03cc752864e805300940c18003001e070c00180b70012032497780610a310096005817700061b5c69281dd127600940d59506804b001400580030dae0774692893b295e00440c6801d01120154246805b004a0b3c0e1806b01e601d4014825f1eb20afc19781b0805302cc06b4025800a13d402a82af204e4034810816306fe008e07f825e803b002c001805901e2007400880b70306008c0358098803b001400180f1014a01640268055031a0074692893b08e601b200ec183001f003c5ed4013854e3c9a006c005005604045d0818515cd002e002800300aa002c010813b001a060c36b80111a4a07740c694af127639cc3e687cf1b5e1dec8c08e5f13421ee4167832f035d003600280550a96460c0078499016e06a42a080c88017001408180550016060c2a58e9d0f02371c8ae806f02c5002e01e810280130504001c005003a004c004800b001a15a407380fd037e040c02a854b1d3a1e046e3800300ae48040ee400d803a05dc005800d1d7a040a006c005003a00340098177001601542a581c30126039c00481b301c6058c46d84fd024e0dfc2b78e990f021e14399877b0e0e06ac7bb8f2d1e52432c095859f0826171a011c005014a01540bb8b2b0f0203143b28f27031a02dc081801587424bd2009c005002a004c00e800b00ce01540bb854b1d3a3af43c081031b8e02dc798818c802b000c0048013003a002c2b48067002a043c0df806f0205005600280a500aa07742b89307031a02dc12f40038012007416780030cc219a433681dd127615740b34003800a007400580550a9615a427d856f0f0a1dec1678699056a06cc001401380d2001403680e9009a00740058569001201540df8163165603f43c281770e0e3ca2007c0050025003600780cb01d600340218217045e0054036400f800a007400580cb01d603a4006802301c2192402a819f001d008e002802b042e) (q (ReplayFast.packedGroup 3 0xcbc1998165059d002e00280030022060c02a8b2b0f0633f40e1809d021e09141674009802201c404f8005001a001e002800300aa00040fb86d703ba00443cc818c800700140038001000607bc1498c52800700140018007129e0004004849112aa01c4007800b025a06f400b400b800e000c0008293114a002c61e88ec8017001c00188a50016248c000815d05264cfc010400b800a003c0038003129e0004004849112aa01c4149889300160772007c003000e0004149816d02ba229461e933f01ee01da004c005000e000c004895500e2000404f81f7001b05b4005c12d006100260028003000e0e444a7911f0001) (ReplayFast.packedGroup 2 0x38005000601940004007800a000c02a8001000e00240c682a10c7e11d43c0800b0592060a005c00500060154000807f0ece1f4403e90d906fe0e740114009800a000c0088183001213e402a854b000200fc00381c3230601ec0ee802b00c605e40058177074640bc31d864f0bbe17bc2f48e0b0662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34070 : (runProg 6 (evenMask 217) (s34070,get4 s34070 0) p34070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h66 h78 h84 h87 h88 h94 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s34070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4144 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z972 84),(R Z6236 u16 16),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1819 107),(R (R Z7457 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z233 65),Z4860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1166 23),(R (R Z6767 u16 16) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2041,(R Z7742 u104 104),Z2041,Z2041⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z449 65),(R (R Z5097 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1384 u59 59),(R Z6978 u88 88),(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R u43 Z2251 43),Z3417⟩,⟨⟨(R u109 Z660 109),Z5475,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1573,Z1573⟩,(R u113 Z2507 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6318,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1862,Z7547,Z1862,Z1862⟩,Z2768⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z4914 u14 14) u78 78),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1279,(R Z6812 u104 104),Z1279,Z1279⟩,⟨(R Z2072 u56 56),(R (R (R Z7783 u30 30) u94 94) u104 104),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R Z5132 u14 14) u78 78),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1404,(R Z7024 u104 104),Z1404,Z1404⟩,(R u45 Z2309 45),Z3501⟩,⟨⟨Z758,Z5670,Z758,Z758⟩,⟨(R u23 Z1589 23),(R Z7294 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2525 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1099,(R (R Z6534 u30 30) u94 94),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z7618 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z349 u87 87),Z4989,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,(R Z6857 u104 104),Z1307,Z1307⟩,Z2203,(R u128 Z3186 128)⟩,⟨⟨Z565,(R (R Z5157 u14 14) u78 78),Z565,Z565⟩,⟨(R u60 Z1432 60),(R Z7076 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨Z821,Z5976,Z821,Z821⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z7336 u16 16) u88 88),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2574,Z3874⟩⟩,⟨⟨⟨Z174,(R (R Z4756 u14 14) u78 78),Z174,Z174⟩,⟨(R Z1146 u94 94),Z6618,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1989,(R Z7668 u88 88),Z1989,Z1989⟩,Z2946⟩,⟨⟨(R Z377 u16 16),(R (R Z5062 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R Z6917 u16 16),Z1342,Z1342⟩,(R u107 Z2235 107),Z3322⟩,⟨⟨Z606,Z5211,Z606,Z606⟩,⟨(R Z1489 u30 30),Z7134,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R Z2381 u78 78),Z3672⟩,⟨⟨(R Z904 u20 20),Z6092,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1742,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1742,Z1742⟩,(R u60 Z2636 60),(R (R Z4052 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4150 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1833,(R Z7474 u104 104),Z1833,Z1833⟩,(R u113 Z2725 113)⟩,⟨⟨Z247,Z4881,Z247,Z247⟩,⟨(R u23 Z1172 23),(R Z6777 u16 16),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z2047 u104 104),(R Z7757 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2997⟩,⟨⟨Z475,(R (R Z5117 u14 14) u78 78),Z475,Z475⟩,⟨Z1389,(R Z6995 u104 104),Z1389,Z1389⟩,(R u107 Z2272 107),Z3437⟩,⟨⟨Z724,Z5592,Z724,Z724⟩,⟨(R u23 Z1577 23),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2511 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4172 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z6356 u88 88),Z1076,Z1076⟩,⟨Z1879,(R (R Z7588 u30 30) u94 94),Z1879,Z1879⟩,(R u120 Z2773 120)⟩,⟨⟨Z309,Z4924,Z309,Z309⟩,⟨Z1286,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7788 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z5139 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1410,(R Z7053 u16 16),Z1410,Z1410⟩,(R u109 Z2313 109),Z3550⟩,⟨⟨Z772,Z5741,Z772,Z772⟩,⟨Z1599,(R Z7303 u16 16),Z1599,Z1599⟩,(R u49 Z2531 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z6574 u30 30) u94 94),Z1107,Z1107⟩,⟨Z1955,(R Z7644 u88 88),Z1955,Z1955⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z353,Z5000,Z353,Z353⟩,⟨Z1315,Z6864,Z1315,Z1315⟩,(R u43 Z2212 43),(R u128 Z3198 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5163 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1442,(R (R Z7098 u30 30) u94 94),Z1442,Z1442⟩,(R u45 Z2330 45),Z3615⟩,⟨⟨(R Z825 u78 78),Z5998,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7340 u16 16) u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2579 49),Z3880⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4760 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 Z1151 23),Z6696,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1993 u104 104),(R (R Z7697 u30 30) u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u60 Z2959 60)⟩,⟨⟨Z384,(R (R Z5066 u14 14) u78 78),Z384,Z384⟩,⟨Z1349,(R (R Z6926 u16 16) u104 104),Z1349,Z1349⟩,(R u107 Z2239 107),Z3351⟩,⟨⟨Z612,Z5258,Z612,Z612⟩,⟨Z1505,(R (R Z7140 u30 30) u94 94),Z1505,Z1505⟩,Z2435,Z3688⟩,⟨⟨Z908,Z6120,Z908,Z908⟩,⟨Z1769,(R (R Z7384 u16 16) u104 104),Z1769,Z1769⟩,(R u120 (R u84 Z2661 84) 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4156 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),(R (R Z6269 u16 16) u104 104),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1843,(R Z7504 u88 88),Z1843,Z1843⟩,Z2742⟩,⟨⟨(R Z273 u14 14),(R (R Z4904 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1204 23),(R (R Z6797 u30 30) u94 94),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2053,(R (R Z7772 u30 30) u94 94),Z2053,Z2053⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z488,(R (R Z5121 u14 14) u78 78),Z488,Z488⟩,⟨Z1393,(R (R Z7004 u30 30) u94 94),Z1393,Z1393⟩,(R Z2294 u124 124),Z3465⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5611,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R (R Z7248 u30 30) u94 94),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R u113 Z2515 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4422,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1089 u87 87),(R (R Z6416 u30 30) u94 94),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1888 u104 104),(R (R Z7600 u30 30) u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2777⟩,⟨⟨Z330,Z4964,Z330,Z330⟩,⟨Z1293,(R (R Z6839 u30 30) u94 94),Z1293,Z1293⟩,⟨Z2176,Z7798,Z2176,Z2176⟩,(R Z3153 u127 127)⟩,⟨⟨(R u107 Z547 107),(R (R Z5143 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1416,(R (R Z7062 u16 16) u104 104),Z1416,Z1416⟩,(R u109 Z2317 109),Z3564⟩,⟨⟨Z776,Z5756,Z776,Z776⟩,⟨(R Z1619 u87 87),(R Z7312 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2551 113),Z3860⟩⟩,⟨⟨⟨Z152,Z4644,Z152,Z152⟩,⟨Z1127,(R (R Z6588 u30 30) u94 94),Z1127,Z1127⟩,⟨Z1965,(R (R (R Z7653 u30 30) u88 88) u94 94),Z1965,Z1965⟩,(R u49 Z2902 49)⟩,⟨⟨Z359,Z5015,Z359,Z359⟩,⟨Z1322,(R Z6889 u88 88),Z1322,Z1322⟩,(R u107 Z2226 107),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5170 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1450 84),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2335 45),Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6040 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 Z1670 128),(R Z7354 u16 16),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u113 Z2605 113),Z3884⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4766 u14 14) u78 78),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u23 Z1155 23),Z6724,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2017 u47 47),(R (R Z7733 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2971⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5089 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1356 u94 94),Z6939,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2243 43),Z3359⟩,⟨⟨Z616,Z5270,Z616,Z616⟩,⟨Z1510,(R Z7146 u104 104),Z1510,Z1510⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3712⟩,⟨⟨Z927,Z6140,Z927,Z927⟩,⟨(R Z1780 u66 66),(R (R Z7414 u30 30) u94 94),(R Z1780 u66 66),(R Z1780 u66 66)⟩,(R u84 Z2670 84),(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4162 u14 14) u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1035 84),Z6300,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,(R (R (R Z7533 u30 30) u94 94) u104 104),Z1853,Z1853⟩,(R Z2757 u56 56)⟩,⟨⟨Z289,(R (R Z4910 u14 14) u78 78),Z289,Z289⟩,⟨Z1254,Z6808,Z1254,Z1254⟩,⟨Z2060,(R (R Z7777 u30 30) u94 94),Z2060,Z2060⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R (R Z506 u66 66) u78 78),(R (R Z5128 u14 14) u78 78),(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1398,(R Z7016 u104 104),Z1398,Z1398⟩,(R u45 Z2301 45),Z3491⟩,⟨⟨Z752,Z5653,Z752,Z752⟩,⟨(R u63 Z1585 63),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2519 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4476,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1094 u87 87),(R Z6462 u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1898 45),(R Z7606 u104 104),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2785⟩,⟨⟨Z341,Z4982,Z341,Z341⟩,⟨Z1302,(R (R Z6851 u30 30) u94 94),Z1302,Z1302⟩,Z2199,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5150 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1423 60),Z7068,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2322 109),Z3578⟩,⟨⟨Z811,Z5769,Z811,Z811⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2555 113),Z3864⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4741,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6608 u104 104),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1979,(R (R (R Z7657 u30 30) u88 88) u94 94),Z1979,Z1979⟩,(R u113 Z2930 113)⟩,⟨⟨Z366,Z5045,Z366,Z366⟩,⟨Z1335,Z6896,Z1335,Z1335⟩,(R u107 Z2230 107),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z602,(R (R Z5178 u14 14) u78 78),Z602,Z602⟩,⟨(R Z1462 u124 124),(R (R Z7119 u30 30) u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2358 109),Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6068 u30 30) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2616 113),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R (R Z6739 u30 30) u94 94),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2022 u47 47),(R (R Z7737 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2989⟩,⟨⟨(R u65 Z434 65),(R (R Z5093 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R Z6972 u88 88),Z1361,Z1361⟩,(R u43 Z2247 43),Z3392⟩,⟨⟨(R u45 Z633 45),Z5434,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),Z7155,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u128 Z2480 128),Z3719⟩,⟨⟨(R u23 Z954 23),(R (R Z6198 u30 30) u94 94),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u43 Z1789 43),(R (R Z7453 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),(R (R Z4138 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4146 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z6240 u16 16),Z982,Z982⟩,⟨(R u107 Z1827 107),(R (R Z7458 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z237 65),Z4866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2043 u104 104),Z7744,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z455,(R (R Z5100 u14 14) u78 78),Z455,Z455⟩,⟨(R Z1385 u59 59),(R (R Z6983 u30 30) u94 94),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u60 (R u43 Z2252 43) 60),Z3418⟩,⟨⟨(R u109 Z663 109),Z5479,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1574 23),(R Z7185 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2508 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4169 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6320,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1863,(R (R (R Z7569 u30 30) u88 88) u94 94),Z1863,Z1863⟩,Z2769⟩,⟨⟨(R (R Z299 u66 66) u78 78),(R (R Z4915 u14 14) u78 78),(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨Z1281,Z6813,Z1281,Z1281⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z512,(R (R Z5133 u14 14) u78 78),Z512,Z512⟩,⟨Z1407,(R Z7025 u104 104),Z1407,Z1407⟩,(R u45 Z2310 45),Z3540⟩,⟨⟨Z761,Z5710,Z761,Z761⟩,⟨(R u63 (R u23 Z1590 23) 63),(R (R Z7295 u16 16) u88 88),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u49 Z2526 49),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,(R (R Z6536 u30 30) u94 94),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z350 u87 87),Z4992,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1309,Z6858,Z1309,Z1309⟩,Z2204,Z3189⟩,⟨⟨Z568,(R (R Z5158 u14 14) u78 78),Z568,Z568⟩,⟨(R Z1434 u20 20),Z7077,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2327 109),Z3591⟩,⟨⟨Z822,Z5980,Z822,Z822⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z7337 u16 16) u88 88) u104 104),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2575,Z3875⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4757 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6620,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1990 u104 104),(R (R Z7673 u88 88) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z378 u16 16),(R (R Z5063 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1343,(R Z6919 u16 16),Z1343,Z1343⟩,(R u107 Z2236 107),Z3323⟩,⟨⟨Z608,Z5213,Z608,Z608⟩,⟨(R Z1490 u30 30),(R (R Z7137 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3675⟩,⟨⟨(R Z905 u20 20),(R Z6108 u16 16),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1754,Z1754⟩,(R u60 Z2642 60),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4151 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,(R (R Z7492 u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2726 113)⟩,⟨⟨Z263,Z4887,Z263,Z263⟩,⟨(R u23 Z1173 23),(R (R Z6784 u30 30) u94 94),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2048,(R (R Z7769 u30 30) u94 94),Z2048,Z2048⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z480 u14 14),(R (R Z5118 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1390,(R (R Z7001 u30 30) u94 94),Z1390,Z1390⟩,(R u107 Z2273 107),Z3460⟩,⟨⟨Z736,Z5593,Z736,Z736⟩,⟨Z1578,(R Z7234 u88 88),Z1578,Z1578⟩,(R u113 Z2512 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4182 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z6368 u30 30) u94 94),Z1077,Z1077⟩,⟨(R Z1884 u104 104),(R (R Z7597 u30 30) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u120 Z2774 120)⟩,⟨⟨(R u23 Z310 23),Z4957,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1287,(R Z6821 u88 88),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7791 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z532 43),(R (R Z5140 u14 14) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1411,(R Z7054 u16 16),Z1411,Z1411⟩,(R u109 Z2314 109),Z3553⟩,⟨⟨Z773,Z5753,Z773,Z773⟩,⟨Z1601,(R Z7305 u16 16),Z1601,Z1601⟩,(R u49 Z2532 49),Z3854⟩⟩,⟨⟨⟨Z139,Z4616,Z139,Z139⟩,⟨Z1108,(R (R Z6576 u30 30) u94 94),Z1108,Z1108⟩,⟨Z1956,(R (R Z7646 u88 88) u104 104),Z1956,Z1956⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z354,Z5002,Z354,Z354⟩,⟨Z1316,(R Z6872 u104 104),Z1316,Z1316⟩,(R u43 Z2214 43),(R Z3209 u94 94)⟩,⟨⟨(R Z588 u16 16),(R (R Z5165 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1444 84),Z7102,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2331 45),Z3616⟩,⟨⟨(R Z826 u78 78),Z6000,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7341 u16 16) u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2602 113),Z3881⟩⟩,⟨⟨⟨Z185,(R (R Z4761 u14 14) u78 78),Z185,Z185⟩,⟨(R u23 Z1152 23),(R Z6715 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1994,(R (R (R Z7699 u30 30) u94 94) u104 104),Z1994,Z1994⟩,(R u60 Z2960 60)⟩,⟨⟨Z390,(R (R Z5067 u14 14) u78 78),Z390,Z390⟩,⟨Z1353,(R Z6928 u16 16),Z1353,Z1353⟩,(R u107 Z2240 107),Z3352⟩,⟨⟨Z613,Z5263,Z613,Z613⟩,⟨Z1506,(R (R Z7141 u30 30) u94 94),Z1506,Z1506⟩,(R (R Z2456 u47 47) u64 64),Z3690⟩,⟨⟨(R u84 Z920 84),(R Z6124 u88 88),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1771,(R (R Z7386 u16 16) u104 104),Z1771,Z1771⟩,(R u84 Z2664 84),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4158 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),(R Z6284 u16 16),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,(R (R Z7513 u30 30) u94 94),Z1847,Z1847⟩,Z2743⟩,⟨⟨Z276,(R (R Z4906 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1209 23),Z6798,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2054,(R (R Z7773 u30 30) u94 94),Z2054,Z2054⟩,(R u60 Z3067 60)⟩,⟨⟨Z489,(R (R Z5122 u14 14) u78 78),Z489,Z489⟩,⟨Z1394,(R (R Z7005 u30 30) u94 94),Z1394,Z1394⟩,(R u45 Z2298 45),Z3467⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5615,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),Z7255,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u113 Z2516 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4445,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1090 u87 87),Z6440,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1889 u104 104),(R (R Z7601 u30 30) u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2778⟩,⟨⟨Z331,Z4979,Z331,Z331⟩,⟨Z1296,Z6840,Z1296,Z1296⟩,⟨Z2177,(R Z7803 u104 104),Z2177,Z2177⟩,Z3158⟩,⟨⟨(R u107 Z548 107),(R (R Z5146 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1417 60),(R Z7063 u16 16),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2319 109),Z3572⟩,⟨⟨Z808,Z5759,Z808,Z808⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z7314 u16 16) u104 104),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2552 113),Z3861⟩⟩,⟨⟨⟨Z159,Z4688,Z159,Z159⟩,⟨Z1128,(R (R Z6592 u30 30) u94 94),Z1128,Z1128⟩,⟨Z1967,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z1967,Z1967⟩,(R u113 Z2921 113)⟩,⟨⟨Z360,Z5019,Z360,Z360⟩,⟨Z1323,Z6891,Z1323,Z1323⟩,(R u107 Z2227 107),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z592,(R (R Z5172 u14 14) u78 78),Z592,Z592⟩,⟨Z1451,(R Z7110 u88 88),Z1451,Z1451⟩,(R u45 Z2337 45),Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6044,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z7355 u16 16),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u113 Z2612 113),Z3885⟩⟩,⟨⟨⟨Z194,Z4772,Z194,Z194⟩,⟨(R u23 Z1156 23),(R Z6732 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2018 u47 47),(R (R Z7734 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2978⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5090 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1358 u94 94),(R Z6940 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2244 43),Z3373⟩,⟨⟨Z617,Z5271,Z617,Z617⟩,⟨(R Z1513 u94 94),Z7147,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3713⟩,⟨⟨(R Z934 u66 66),(R Z6148 u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1781 u66 66),(R (R (R Z7425 u30 30) u88 88) u94 94),(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u120 (R u84 Z2673 84) 120),(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4163 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z6304 u88 88),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1856,(R (R Z7535 u30 30) u94 94),Z1856,Z1856⟩,(R u120 Z2762 120)⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4911 u14 14) u78 78),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1255,(R (R Z6809 u30 30) u94 94),Z1255,Z1255⟩,⟨Z2062,(R (R Z7778 u30 30) u94 94),Z2062,Z2062⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R (R Z507 u66 66) u78 78),(R (R Z5129 u14 14) u78 78),(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1399,Z7017,Z1399,Z1399⟩,(R u45 Z2306 45),Z3495⟩,⟨⟨Z753,Z5658,Z753,Z753⟩,⟨(R u23 Z1586 23),(R (R Z7261 u30 30) u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2521 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z6464 u88 88),Z1095,Z1095⟩,⟨(R u109 Z1918 109),Z7607,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2787⟩,⟨⟨Z344,Z4983,Z344,Z344⟩,⟨Z1304,(R (R Z6852 u30 30) u94 94),Z1304,Z1304⟩,Z2200,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5151 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,(R (R Z7073 u30 30) u94 94),Z1425,Z1425⟩,(R u109 Z2323 109),Z3579⟩,⟨⟨Z812,Z5777,Z812,Z812⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z7328 u16 16),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2556 113),Z3866⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4751 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1143 u88 88) u94 94),Z6612,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1986,(R (R (R Z7658 u30 30) u88 88) u94 94),Z1986,Z1986⟩,(R u113 Z2934 113)⟩,⟨⟨Z369,(R (R Z5058 u14 14) u78 78),Z369,Z369⟩,⟨Z1336,(R Z6905 u88 88),Z1336,Z1336⟩,(R u107 Z2232 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z603,(R (R Z5181 u14 14) u78 78),Z603,Z603⟩,⟨Z1466,(R (R Z7128 u30 30) u94 94),Z1466,Z1466⟩,(R u109 Z2360 109),Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6072,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2617 113),Z4020⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1162 23),Z6740,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2034,(R (R Z7738 u30 30) u94 94),Z2034,Z2034⟩,Z2990⟩,⟨⟨(R u65 Z437 65),(R (R Z5094 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1365,Z1365⟩,(R u60 (R u43 Z2248 43) 60),Z3395⟩,⟨⟨(R u45 Z634 45),Z5445,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z7164,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2483 u104 104),Z3722⟩,⟨⟨(R Z960 u20 20),(R (R Z6200 u30 30) u94 94),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1807,(R (R Z7454 u30 30) u94 94),Z1807,Z1807⟩,(R u113 Z2708 113),(R (R Z4139 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4148 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),(R Z6244 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),(R (R Z7459 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z239 65),Z4868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),(R Z6774 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2044 u104 104),Z7745,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2995 u124 124)⟩,⟨⟨Z459,(R (R Z5115 u14 14) u78 78),Z459,Z459⟩,⟨Z1387,(R (R Z6992 u30 30) u94 94),Z1387,Z1387⟩,(R u107 Z2269 107),Z3432⟩,⟨⟨(R u109 Z664 109),Z5494,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R (R Z7193 u30 30) u94 94),Z1575,Z1575⟩,(R u113 Z2509 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4170 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z6340,Z1042,Z1042⟩,⟨Z1867,(R Z7570 u88 88),Z1867,Z1867⟩,(R u120 Z2771 120)⟩,⟨⟨Z300,(R (R Z4916 u14 14) u78 78),Z300,Z300⟩,⟨Z1283,Z6815,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u43 Z519 43),(R (R Z5136 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1408,(R Z7037 u16 16),Z1408,Z1408⟩,(R u45 Z2311 45),Z3546⟩,⟨⟨Z764,Z5712,Z764,Z764⟩,⟨(R u63 Z1591 63),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u49 Z2528 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4584,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z6540,Z1102,Z1102⟩,⟨Z1939,(R Z7639 u88 88),Z1939,Z1939⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z351 u87 87),Z4996,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1310,Z6860,Z1310,Z1310⟩,Z2205,(R u128 Z3195 128)⟩,⟨⟨Z573,(R (R Z5159 u14 14) u78 78),Z573,Z573⟩,⟨Z1440,(R (R Z7086 u30 30) u94 94),Z1440,Z1440⟩,(R u109 Z2328 109),Z3613⟩,⟨⟨Z823,(R (R Z5996 u30 30) u94 94),Z823,Z823⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7338 u16 16) u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2576 49),Z3876⟩⟩,⟨⟨⟨Z176,(R (R Z4758 u14 14) u78 78),Z176,Z176⟩,⟨(R u23 Z1149 23),Z6640,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z1991 u104 104),(R (R Z7676 u88 88) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u60 Z2957 60)⟩,⟨⟨Z380,(R (R Z5064 u14 14) u78 78),Z380,Z380⟩,⟨Z1347,(R (R Z6920 u16 16) u88 88),Z1347,Z1347⟩,(R u107 Z2237 107),Z3326⟩,⟨⟨Z609,Z5247,Z609,Z609⟩,⟨Z1503,(R (R Z7138 u30 30) u94 94),Z1503,Z1503⟩,(R u109 (R u107 Z2419 107) 109),Z3680⟩,⟨⟨(R Z906 u20 20),Z6112,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,(R (R Z7377 u16 16) u104 104),Z1755,Z1755⟩,(R (R Z2651 u20 20) u56 56),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4152 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),(R Z6264 u16 16),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1838,Z7493,Z1838,Z1838⟩,Z2731⟩,⟨⟨(R Z268 u14 14),Z4892,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1174 23),Z6786,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2050,(R (R (R Z7770 u30 30) u94 94) u104 104),Z2050,Z2050⟩,(R u107 Z3041 107)⟩,⟨⟨Z483,(R (R Z5119 u14 14) u78 78),Z483,Z483⟩,⟨Z1391,(R (R Z7002 u30 30) u94 94),Z1391,Z1391⟩,(R u107 Z2275 107),Z3463⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5596,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),(R Z7236 u88 88),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2513 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4184 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,Z6372,Z1078,Z1078⟩,⟨(R Z1885 u104 104),(R (R Z7598 u30 30) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u23 Z320 23),Z4960,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1290,(R Z6822 u88 88),Z1290,Z1290⟩,⟨Z2155,(R (R Z7792 u30 30) u94 94),Z2155,Z2155⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z5141 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,(R (R Z7056 u16 16) u88 88),Z1412,Z1412⟩,(R u109 Z2315 109),Z3560⟩,⟨⟨Z774,Z5754,Z774,Z774⟩,⟨Z1604,(R (R Z7308 u16 16) u88 88),Z1604,Z1604⟩,(R u113 Z2549 113),Z3858⟩⟩,⟨⟨⟨Z141,Z4624,Z141,Z141⟩,⟨Z1111,(R (R (R Z6580 u30 30) u94 94) u104 104),Z1111,Z1111⟩,⟨Z1962,(R Z7649 u88 88),Z1962,Z1962⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z356,Z5006,Z356,Z356⟩,⟨Z1317,(R Z6885 u16 16),Z1317,Z1317⟩,(R u43 Z2223 43),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z589,(R (R Z5166 u14 14) u78 78),Z589,Z589⟩,⟨Z1445,Z7103,Z1445,Z1445⟩,(R u45 Z2332 45),Z3618⟩,⟨⟨(R Z827 u78 78),Z6016,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 Z1658 128),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2603 113),Z3882⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4762 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1153 23),Z6721,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1995 u104 104),(R (R Z7701 u30 30) u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z400 u88 88),(R (R Z5068 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1354 u94 94),(R Z6930 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2241 107),Z3353⟩,⟨⟨Z614,Z5268,Z614,Z614⟩,⟨Z1507,(R (R Z7142 u30 30) u94 94),Z1507,Z1507⟩,(R (R Z2457 u16 16) u47 47),Z3707⟩,⟨⟨(R u84 Z922 84),(R (R Z6134 u30 30) u94 94),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1774,(R Z7395 u16 16),Z1774,Z1774⟩,(R u120 Z2666 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4160 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),(R Z6286 u16 16),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1849,(R (R Z7522 u30 30) u94 94),Z1849,Z1849⟩,Z2754⟩,⟨⟨Z277,(R (R Z4908 u14 14) u78 78),Z277,Z277⟩,⟨Z1215,Z6803,Z1215,Z1215⟩,⟨Z2056,(R (R Z7774 u30 30) u94 94),Z2056,Z2056⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z495,(R (R Z5125 u14 14) u78 78),Z495,Z495⟩,⟨Z1395,(R (R Z7006 u30 30) u94 94),Z1395,Z1395⟩,(R u45 Z2299 45),Z3488⟩,⟨⟨(R Z750 u47 47),Z5630,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1583 23),(R (R Z7257 u30 30) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2517 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z6458 u30 30) u88 88) u94 94),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R (R Z7602 u30 30) u94 94),Z1890,Z1890⟩,Z2779⟩,⟨⟨Z333,Z4980,Z333,Z333⟩,⟨Z1299,(R (R Z6849 u30 30) u94 94),Z1299,Z1299⟩,⟨Z2178,(R Z7805 u104 104),Z2178,Z2178⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5148 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,(R Z7064 u16 16),Z1419,Z1419⟩,(R u109 Z2320 109),Z3574⟩,⟨⟨Z809,Z5762,Z809,Z809⟩,⟨(R Z1621 u127 127),(R Z7317 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2553 113),Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4733 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1131,(R (R Z6594 u30 30) u94 94),Z1131,Z1131⟩,⟨Z1975,(R (R (R Z7655 u30 30) u88 88) u94 94),Z1975,Z1975⟩,(R u113 Z2924 113)⟩,⟨⟨Z363,Z5024,Z363,Z363⟩,⟨Z1327,(R (R Z6892 u30 30) u94 94),Z1327,Z1327⟩,(R u107 Z2228 107),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z596,(R (R Z5173 u14 14) u78 78),Z596,Z596⟩,⟨(R u84 Z1453 84),(R (R Z7112 u88 88) u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2356 109),Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6048,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7360 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2613 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1157 23),Z6735,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2020 u47 47),(R (R (R Z7735 u30 30) u94 94) u104 104),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2979⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5091 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1359 u94 94),(R (R Z6962 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u60 (R u43 Z2245 43) 60),Z3375⟩,⟨⟨Z618,Z5275,Z618,Z618⟩,⟨(R Z1514 u94 94),Z7149,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u128 Z2473 128),Z3716⟩,⟨⟨Z936,Z6160,Z936,Z936⟩,⟨(R Z1782 u66 66),(R (R Z7435 u30 30) u94 94),(R Z1782 u66 66),(R Z1782 u66 66)⟩,Z2681,(R (R Z4132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4164 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z6314 u30 30) u94 94),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1858,Z7539,Z1858,Z1858⟩,(R u120 Z2763 120)⟩,⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z4912 u14 14) u78 78),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1261,Z6810,Z1261,Z1261⟩,⟨Z2064,(R (R Z7779 u30 30) u94 94),Z2064,Z2064⟩,Z3105⟩,⟨⟨(R Z509 u66 66),(R (R Z5130 u14 14) u78 78),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1401,Z7019,Z1401,Z1401⟩,(R u45 Z2307 45),Z3496⟩,⟨⟨Z755,Z5664,Z755,Z755⟩,⟨(R u63 (R u23 Z1587 23) 63),(R (R Z7263 u30 30) u94 94),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u49 Z2523 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R Z6484 u88 88),Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R Z7612 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u63 (R u23 Z2805 23) 63)⟩,⟨⟨(R Z347 u87 87),Z4985,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1305,(R (R Z6853 u30 30) u94 94),Z1305,Z1305⟩,Z2201,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5152 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1426 60),Z7074,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2324 109),Z3581⟩,⟨⟨Z813,Z5855,Z813,Z813⟩,⟨Z1625,(R (R Z7333 u16 16) u88 88),Z1625,Z1625⟩,(R u113 Z2557 113),Z3868⟩⟩,⟨⟨⟨Z172,(R (R Z4753 u14 14) u78 78),Z172,Z172⟩,⟨(R Z1144 u88 88),Z6614,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,(R (R Z7661 u88 88) u104 104),Z1987,Z1987⟩,(R u113 Z2937 113)⟩,⟨⟨Z372,(R (R Z5060 u14 14) u78 78),Z372,Z372⟩,⟨Z1337,(R (R Z6908 u30 30) u94 94),Z1337,Z1337⟩,(R u107 Z2233 107),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z604,(R (R Z5185 u14 14) u78 78),Z604,Z604⟩,⟨(R Z1487 u30 30),Z7129,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 Z2361 109),Z3652⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6080 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2626,Z4044⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4839,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1163 23),Z6745,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2035,(R (R Z7739 u30 30) u94 94),Z2035,Z2035⟩,Z2991⟩,⟨⟨(R u65 Z440 65),(R (R Z5095 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z6974 u88 88),Z1371,Z1371⟩,(R u43 Z2249 43),Z3399⟩,⟨⟨(R u109 Z657 109),Z5455,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z7173 u16 16),Z1518,Z1518⟩,(R u49 Z2505 49),Z3733⟩,⟨⟨(R u84 Z970 84),Z6220,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1815 107),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),(R (R Z4140 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4149 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R (R Z6248 u16 16) u88 88),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1830 107),(R Z7468 u104 104),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2720 113)⟩,⟨⟨Z244,Z4874,Z244,Z244⟩,⟨(R u23 Z1170 23),(R Z6775 u16 16),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R Z2046 u104 104),(R Z7748 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2996 u124 124)⟩,⟨⟨Z474,(R (R Z5116 u14 14) u78 78),Z474,Z474⟩,⟨Z1388,Z6993,Z1388,Z1388⟩,(R u107 Z2270 107),Z3434⟩,⟨⟨(R Z665 u78 78),Z5588,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u63 Z1576 63),(R (R Z7218 u30 30) u94 94),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2510 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4171 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1044 23),Z6352,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1878,(R Z7575 u88 88),Z1878,Z1878⟩,(R u120 Z2772 120)⟩,⟨⟨(R u23 Z308 23),(R (R Z4919 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1284,(R Z6819 u88 88),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7787 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z522 43),(R (R Z5138 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1409,(R (R Z7044 u30 30) u94 94),Z1409,Z1409⟩,(R (R u45 Z2312 45) u47 47),Z3547⟩,⟨⟨Z767,Z5715,Z767,Z767⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z7300 u16 16),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u49 Z2529 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4592,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R Z6572 u30 30) u94 94),Z1105,Z1105⟩,⟨Z1943,(R (R (R Z7643 u30 30) u88 88) u94 94),Z1943,Z1943⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z352 u87 87),Z4997,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1311,(R Z6863 u104 104),Z1311,Z1311⟩,Z2206,(R u128 Z3196 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z5160 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u84 Z1441 84),Z7087,(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2329,Z3614⟩,⟨⟨(R Z824 u78 78),Z5997,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7339 u16 16) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2578 49),Z3878⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4759 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1150 23),Z6676,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1992 u104 104),(R (R Z7688 u30 30) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u60 Z2958 60)⟩,⟨⟨Z381,(R (R Z5065 u14 14) u78 78),Z381,Z381⟩,⟨Z1348,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1348,Z1348⟩,(R u107 Z2238 107),Z3328⟩,⟨⟨Z610,Z5248,Z610,Z610⟩,⟨Z1504,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1504,Z1504⟩,(R u109 (R u107 Z2421 107) 109),Z3684⟩,⟨⟨(R Z907 u20 20),Z6116,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1768,(R Z7380 u16 16),Z1768,Z1768⟩,(R u120 Z2660 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),(R Z6266 u16 16),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1840,(R (R (R Z7503 u30 30) u88 88) u94 94),Z1840,Z1840⟩,Z2734⟩,⟨⟨(R Z271 u14 14),Z4896,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1203 23),(R Z6794 u88 88),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2051,(R (R Z7771 u30 30) u94 94),Z2051,Z2051⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z484 u14 14),(R (R Z5120 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1392,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1392,Z1392⟩,(R u107 Z2277 107),Z3464⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5609,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u23 Z1580 23),(R (R Z7239 u30 30) u94 94),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2514 113),Z3765⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z1088,(R (R Z6414 u30 30) u94 94),Z1088,Z1088⟩,⟨(R Z1886 u104 104),(R (R (R Z7599 u30 30) u94 94) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 Z2776 120)⟩,⟨⟨Z328,Z4961,Z328,Z328⟩,⟨Z1292,(R Z6826 u88 88),Z1292,Z1292⟩,⟨Z2175,(R Z7797 u104 104),Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z545 107),(R (R Z5142 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1413,(R Z7061 u16 16),Z1413,Z1413⟩,(R u109 Z2316 109),Z3561⟩,⟨⟨Z775,Z5755,Z775,Z775⟩,⟨Z1610,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1610,Z1610⟩,(R u113 Z2550 113),Z3859⟩⟩,⟨⟨⟨Z146,Z4628,Z146,Z146⟩,⟨Z1114,(R (R Z6586 u30 30) u94 94),Z1114,Z1114⟩,⟨Z1964,(R (R (R Z7652 u30 30) u88 88) u94 94),Z1964,Z1964⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z357,Z5013,Z357,Z357⟩,⟨Z1321,Z6886,Z1321,Z1321⟩,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5167 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1447 84),(R Z7108 u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2334 45),Z3619⟩,⟨⟨(R Z829 u78 78),Z6032,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u128 Z1661 128),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u113 Z2604 113),Z3883⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4763 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1154 23),(R (R Z6722 u30 30) u94 94),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R (R Z7703 u30 30) u94 94),Z1996,Z1996⟩,Z2965⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5071 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1355 u94 94),(R (R Z6937 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2242,Z3357⟩,⟨⟨Z615,Z5269,Z615,Z615⟩,⟨Z1509,(R (R Z7143 u30 30) u94 94),Z1509,Z1509⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3708⟩,⟨⟨(R u84 Z924 84),(R (R Z6136 u30 30) u94 94),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1779 u66 66),Z7403,(R Z1779 u66 66),(R Z1779 u66 66)⟩,(R u120 (R u84 Z2667 84) 120),(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4161 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),Z6296,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,(R (R Z7532 u30 30) u94 94),Z1850,Z1850⟩,(R Z2756 u56 56)⟩,⟨⟨Z283,(R (R Z4909 u14 14) u78 78),Z283,Z283⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6806 u88 88),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2058,(R (R (R Z7776 u30 30) u94 94) u104 104),Z2058,Z2058⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z501,(R (R Z5127 u14 14) u78 78),Z501,Z501⟩,⟨Z1397,(R (R Z7007 u30 30) u94 94),Z1397,Z1397⟩,(R u45 Z2300 45),Z3489⟩,⟨⟨Z751,Z5641,Z751,Z751⟩,⟨Z1584,(R (R Z7258 u30 30) u94 94),Z1584,Z1584⟩,(R u113 Z2518 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4462,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1093,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R (R Z7603 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2780⟩,⟨⟨Z335,Z4981,Z335,Z335⟩,⟨Z1301,(R (R (R Z6850 u30 30) u94 94) u104 104),Z1301,Z1301⟩,⟨Z2195,Z7824,Z2195,Z2195⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5149 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1420 60),(R Z7065 u16 16),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2321 109),Z3575⟩,⟨⟨Z810,Z5766,Z810,Z810⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z7320 u16 16) u88 88),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2554 113),Z3863⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4738,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(R (R Z6596 u30 30) u94 94),Z1140,Z1140⟩,⟨Z1976,(R (R (R Z7656 u30 30) u88 88) u94 94),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨Z365,Z5042,Z365,Z365⟩,⟨(R Z1333 u30 30),(R Z6895 u104 104),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u107 Z2229 107),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z597,(R (R Z5176 u14 14) u78 78),Z597,Z597⟩,⟨(R u84 Z1456 84),(R Z7115 u88 88),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2357 109),Z3635⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6066 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2614 113),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4782,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),(R Z6736 u88 88),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2021 u47 47),(R (R Z7736 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2982⟩,⟨⟨(R u1 Z414 1),(R (R Z5092 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z6971 u88 88),Z1360,Z1360⟩,(R u43 Z2246 43),Z3378⟩,⟨⟨(R u45 Z631 45),Z5296,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z7153,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u128 Z2477 128),Z3718⟩,⟨⟨(R u23 Z953 23),(R Z6170 u16 16),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1784,(R (R Z7444 u30 30) u94 94),Z1784,Z1784⟩,(R u49 Z2682 49),(R (R Z4137 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z6316 u30 30) u94 94),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1859,(R Z7540 u104 104),Z1859,Z1859⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z296 u66 66),(R (R Z4913 u14 14) u78 78),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1275,Z6811,Z1275,Z1275⟩,⟨Z2067,(R (R (R Z7782 u30 30) u94 94) u104 104),Z2067,Z2067⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R Z5131 u14 14) u78 78),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1403,(R Z7022 u104 104),Z1403,Z1403⟩,(R u45 Z2308 45),Z3498⟩,⟨⟨Z756,Z5665,Z756,Z756⟩,⟨(R u63 Z1588 63),(R Z7281 u104 104),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u49 Z2524 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,(R (R Z6533 u30 30) u94 94),Z1098,Z1098⟩,⟨(R u109 Z1925 109),Z7613,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u63 (R u23 Z2807 23) 63)⟩,⟨⟨Z348,Z4986,Z348,Z348⟩,⟨Z1306,Z6856,Z1306,Z1306⟩,Z2202,(R u128 Z3185 128)⟩,⟨⟨Z559,(R (R Z5155 u14 14) u78 78),Z559,Z559⟩,⟨(R u60 Z1429 60),Z7075,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2325 109),Z3582⟩,⟨⟨Z820,Z5956,Z820,Z820⟩,⟨Z1630,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1630,Z1630⟩,(R u113 Z2558 113),Z3873⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4755 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6616,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1988,(R (R Z7667 u88 88) u104 104),Z1988,Z1988⟩,Z2942⟩,⟨⟨(R Z374 u16 16),(R (R Z5061 u14 14) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1341,Z6915,Z1341,Z1341⟩,(R u107 Z2234 107),Z3317⟩,⟨⟨Z605,Z5210,Z605,Z605⟩,⟨(R Z1488 u30 30),(R Z7131 u104 104),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2363 109),Z3654⟩,⟨⟨Z883,Z6084,Z883,Z883⟩,⟨Z1731,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1731,Z1731⟩,Z2628,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1164 23),Z6762,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2038,Z7741,Z2038,Z2038⟩,Z2992⟩,⟨⟨(R u65 Z446 65),(R (R Z5096 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1383 u59 59),(R (R Z6976 u88 88) u104 104),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u60 (R u43 Z2250 43) 60),Z3412⟩,⟨⟨(R u109 Z659 109),Z5473,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R (R Z7176 u16 16) u88 88),Z1572,Z1572⟩,(R u113 Z2506 113),Z3756⟩,⟨⟨(R u84 Z971 84),Z6226,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1818 107),(R (R Z7456 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),(R (R Z4142 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34070 ok34070)
