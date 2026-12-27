import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s33431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1035920284480454790) (lf 954842292282884112) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 828755793683021866) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605869320014209028) (lf 107214866432024) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130853293572238) (lf 1144026463994478616) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412305) (lf 116010825220144) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852564565) (lf 8781505964177399201848) (lf 7852564565) (lf 7852564565))) (node (node (lf 13892837519) (lf 954870334661230632) (lf 13892837519) (lf 13892837519)) (node (lf 3825541145) (lf 113256140750876) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 93467615510536) (lf 5973286937) (lf 5973286937)) (lf 1720444884832075870)) (node (node (lf 31337759285257) (lf 116561319559252) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559295) (lf 7822347321140702724136) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 101164599672846) (lf 1925351) (lf 1925351)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 810734797835190296) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 927853679867445324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 12348489776) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 139651063988248) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 86867861291036) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912791199888) (lf 14966784056) (lf 114912791199888) (lf 114912791199888)) (node (lf 9298262528114529304756) (lf 17181474884) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731956877) (lf 954870335466537012) (lf 9731956877) (lf 9731956877)) (node (lf 34638576115755) (lf 6862999530218191224862) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 639588116121894924) (lf 1827037) (lf 1827037)) (lf 17249059008)) (node (node (lf 12550660251) (lf 900799095143333904) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 7231952420594004721684) (lf 7852564549) (lf 7852564549)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 1144006672784883736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306960629957) (lf 14966390792) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1071961172301299760) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167521805) (lf 116559171977244) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864357) (lf 927840484519739420) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 15973736558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 8781713133058793504830) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403111059) (lf 102265520914490) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 9298023791147809767454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 828739301008605196) (lf 6510321741) (lf 6510321741)) (lf 3293449)) (node (node (lf 12819095707) (lf 79171279880208) (lf 12819095707) (lf 12819095707)) (node (lf 13893181639) (lf 9371864822732938641460) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 828752495148138532) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 810737552788455440) (lf 13356032135) (lf 13356032135)) (node (lf 3288637453) (lf 1135009369000722456) (lf 3288637453) (lf 3288637453)) (node (lf 100948774286038799349235726) (lf 1004393987374891044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385142991847472) (lf 7231952437086679138354) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 43432789794823) (lf 927848736225869854) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098977826827436180) (lf 954868679756480540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 1099008065611399276) (lf 2023635) (lf 2023635)) (node (lf 1711436586065690716) (lf 1153055660998295662) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 116560313360530) (lf 927851487487967304) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575583) (lf 7084387486198430908456) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 1466531) (lf 7527082309176361648144) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 9298059835337991585850) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860233) (lf 17181212708) (lf 860233) (lf 860233)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 92361661317144) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 9298113881832055013440) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 97867943788586) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 107215269134360) (lf 92918464454789) (lf 92918464454789)) (node (lf 401449) (lf 116554675683352) (lf 401449) (lf 401449)) (node (lf 6510223437) (lf 116011630624816) (lf 6510223437) (lf 6510223437)) (node (lf 112434676543674628493180980) (lf 8707800052675719594040) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 26939175854093) (lf 1134999473395925027) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543157) (lf 1144030862041055260) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 140746615554056) (lf 761939) (lf 761939)) (lf 141304358985975)) (node (node (lf 10330573028832560988168) (lf 1144030862041055299) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 9371900844932887904296) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891)) (lf 3162419))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 918821190502694936) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 1135019264605683788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833233612) (lf 1044936275599491120) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10403045515) (lf 98959536447516) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376486105250) (lf 837761893560287260) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 679955) (lf 14161526846) (lf 679955) (lf 679955)) (node (lf 139654554599654) (lf 17181573200) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 14026940559) (lf 1135014320561684532) (lf 14026940559) (lf 14026940559)) (node (lf 11585104749883086422042) (lf 810734800788160542) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 7674512144379207122956) (lf 1810587) (lf 1810587)) (lf 3227907)) (node (node (lf 1279038238836817932) (lf 79171279847440) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 864790090944610356) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 918833285130780696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132676) (lf 950360685840629772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 1098986069003108400) (lf 7449976937) (lf 7449976937))) (node (node (lf 112709673787531) (lf 13087014940) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 1144013269854748700) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 2097363) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 9003074065242245660740) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 1135014320964337722) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823350956091) (lf 9298077834343338311710) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 936825693676109836) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 12953313425) (lf 6862900443329807499280) (lf 12953313425) (lf 12953313425)) (node (lf 13893165191) (lf 9371873829932193398836) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863)) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 864780748316999696) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351139265060618252) (lf 927847081589604376) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 127555295051826) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1135014319085289502) (lf 9731956875) (lf 9731956875)) (node (lf 4228325415) (lf 918844280247222300) (lf 4228325415) (lf 4228325415)) (node (lf 1630359) (lf 8707493781512778776584) (lf 1630359) (lf 1630359)) (lf 139105067245805)) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 7822257249148155150376) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 17181016076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)) (node (node (lf 125906229436549) (lf 9371756716550672252944) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013061) (lf 9298113878533520130106) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 828753594659766310) (lf 128108608430249) (lf 128108608430249)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 109955994845208) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 7600977402648716738632) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 114360618450986) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 116559171977240) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670225) (lf 139646433230872) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 134154579509296) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461525) (lf 129755123646526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398543) (lf 864790095440904244) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825541145) (lf 6641584558137745408030) (lf 3825541145) (lf 3825541145)) (node (lf 778315) (lf 114358336749576) (lf 778315) (lf 778315)) (lf 141304358887615)) (node (node (lf 1946378259) (lf 139651063988320) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 7084387492795500675124) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9932505108) (lf 1990819) (lf 1990819)) (lf 3309875))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1134993975837704216) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1135023662652194900) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 13959299120) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 102265520603164) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 954855485616750620) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 14161674320) (lf 1728659) (lf 1728659)) (node (lf 206715971371064) (lf 17181769832) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 14026940553) (lf 1144021519816441908) (lf 14026940553) (lf 14026940553)) (node (lf 138001528610987) (lf 7600896314765679738910) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 90169349013516) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 10478164980977407000588) (lf 756683904920027152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 7600959377255090946100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9002866873271107174420) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 13086515224) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 1135006070465789976) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 1098994316951322636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1099005860212703280) (lf 7449944113) (lf 7449944113))) (node (node (lf 918813498284261508) (lf 139651063988252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 927843783054671900) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 1044949469739245648) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 9003074071839315427408) (lf 17114816699) (lf 17114816699))) (node (node (lf 29138736029701) (lf 927848738507571264) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228341791) (lf 1134993975838244894) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 140746883989516) (lf 8389369885) (lf 8389369885)) (lf 3293455)) (node (node (lf 1573008) (lf 7084306408210998558736) (lf 1573008) (lf 1573008)) (node (lf 57729259986953) (lf 1135006070466150452) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8707691955289546227748) (lf 16040911015) (lf 16040911015)) (lf 3375437))) (node (node (node (lf 40133852274697) (lf 107212048171024) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819193999) (lf 1144019866924613656) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 140752454975524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 104465953177656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671497359) (lf 837761894164414504) (lf 10671497359) (lf 10671497359)) (node (lf 1396146674166186006) (lf 1135017065582231580) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 6510288981) (lf 738665108900970504) (lf 6510288981) (lf 6510288981)) (lf 139104664527069)) (node (node (lf 253975) (lf 112163273048140) (lf 253975) (lf 253975)) (node (lf 1441187619047669808) (lf 7600923341861002149928) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1153035863212032012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359007)) (node (node (lf 8412526037914533249156) (lf 7822284257551779889168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668971721) (lf 9372080998813587701818) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 97867675353126) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 6442680344) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 927851480844189768) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 134151828045866) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 138546786885656) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 837756396002066460) (lf 3557187603) (lf 3557187603)) (node (lf 114912858316945) (lf 828760193541537842) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135041812513980628) (lf 114362363281476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398537) (lf 927848737702264884) (lf 44533509398537) (lf 44533509398537)) (node (lf 12886417588) (lf 7822176178857304195102) (lf 12886417588) (lf 12886417588)) (node (lf 1007691) (lf 17180983304) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054)) (node (node (lf 2080595979) (lf 756683904919994384) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 7822257255745224917044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 97866467393556) (lf 7852597349) (lf 7852597349)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 900812289282998296) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 1004392885984198664) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 16375513136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1946263563) (lf 109964249595932) (lf 1946263563) (lf 1946263563)) (node (lf 29140480991253) (lf 837768490630152220) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 15838576723) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615723) (lf 17181818990) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422724115) (lf 927848738104918074) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078634) (lf 9371783745845017919518) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 91268860657676) (lf 2056347) (lf 2056347)) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 900799095143366672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 9371846808334429126708) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 107212047581200) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 918836583665713176) (lf 7315267627) (lf 7315267627)) (node (lf 44535523106831) (lf 14966489108) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315529777) (lf 140753461166128) (lf 7315529777) (lf 7315529777))) (node (node (lf 1171471) (lf 864780749256523806) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1144016568389681180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 1071984262045827155) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 1153051262549065832) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 107215269396544) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732696719620923932702) (lf 7527082322370501181480) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 138553297895628) (lf 8707691942095406694412) (lf 138553297895628) (lf 138553297895628)) (lf 3293461)) (node (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 860263) (lf 114360215797796) (lf 860263) (lf 860263)) (lf 3440975))) (node (node (node (lf 79791760533807327459983364) (lf 98959536447512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040386703) (lf 1144024264971190296) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 140752454991910) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679221) (lf 129754720993336) (lf 7852679221) (lf 7852679221))) (node (node (lf 113810124955787) (lf 918841537642201128) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639449) (lf 112156629106716) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 747672308155727880) (lf 6510288969) (lf 6510288969)) (lf 1153060609606910172)) (node (node (lf 86871553228934) (lf 113262784675918) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047669808) (lf 900812290893873192) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 936826793187737614) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 11342766215) (lf 9371846788543219826704) (lf 11342766215) (lf 11342766215)) (node (lf 8560226109437932765320) (lf 900825485033406528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939)) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1134986279256850448) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 7822347334334842257472) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 11408900138) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454791) (lf 105557411520536) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635782286) (lf 954876376337989656) (lf 130854635782286) (lf 130854635782286)) (node (lf 5436465169) (lf 122607894986800) (lf 5436465169) (lf 5436465169)) (node (lf 7852564533) (lf 7674728341350577111096) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600770206283894702214) (lf 92365419511843) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 466985) (lf 1144027563506122780) (lf 466985) (lf 466985)) (node (lf 729113) (lf 828737101985349640) (lf 729113) (lf 729113)) (lf 1720444884831944766)) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559289) (lf 927833888658145320) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 129751902421006) (lf 1990887) (lf 1990887)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 837756396002066456) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 954875277631717452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 855785088431358000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403029131) (lf 89620801110044) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 1134993975837704220) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912791167120) (lf 1044936275599712312) (lf 114912791167120) (lf 114912791167120)) (node (lf 1135041811574325428) (lf 127557308317776) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114908697059469) (lf 98966986031156) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924949035) (lf 7379508364282998194206) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810643) (lf 7674485122781442850828) (lf 1810643) (lf 1810643)) (lf 17249042624)) (node (node (lf 12550627475) (lf 918813493921251344) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 7527136372163099492404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 837768490630152216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121509793800333) (lf 140752454746120) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 140750239547440) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 116553870237724) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325255864341) (lf 954862082686615580) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 16376291444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255266875) (lf 8560226106682844512324) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013756563) (lf 107214866743354) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 900806793335734302) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9395634188) (lf 8389402717) (lf 8389402717)) (lf 3326217)) (node (node (lf 10671546511) (lf 1134986279256293392) (lf 10671546511) (lf 10671546511)) (node (lf 15503794375) (lf 7822347327737772490804) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 11006246948) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 878300893047848976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267621) (lf 1144016568389681176) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644900102929465358) (lf 122606552743972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 9002839868166017318962) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9961376916589078724614) (lf 954870333990141982) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098979476296204436) (lf 105559559241756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728663) (lf 5239505895649074839560) (lf 1728663) (lf 1728663)) (lf 1711436585663037532)) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 7379535391378320605224) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 129751768203276) (lf 1827023) (lf 1827023)) (lf 3522841)) (node (node (lf 88255274414891845003001860) (lf 7822230214356251344912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 9371846811632964010042) (lf 114912455614661) (lf 114912455614661)) (node (lf 860201) (lf 8707800041680603316260) (lf 860201) (lf 860201)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 98959536390168) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 9371900858127027437632) (lf 5302214667) (lf 5302214667)) (node (lf 16846250155) (lf 101166478721066) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499205) (lf 109964249595928) (lf 110510650499205) (lf 110510650499205)) (node (lf 532529) (lf 1135023662652096536) (lf 532529) (lf 532529)) (node (lf 53331750395921) (lf 122608700391472) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 8707908139066776682552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898509) (lf 1134999473396146216) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 138546787385372) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 101164197019656) (lf 761931) (lf 761931)) (lf 141304358985967)) (node (node (lf 10330573028832560971784) (lf 1144030866671910996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1134999473396383784) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1153011674492731412) (lf 1925315) (lf 1925315)) (lf 3195187))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 927828389891653656) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 1144026463994642508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554371817676) (lf 1062950674377408560) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 11476787339) (lf 98966985670684) (lf 11476787339) (lf 11476787339)) (node (lf 1089970077883973778) (lf 864783491727163420) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1745107) (lf 14966833214) (lf 1745107) (lf 1745107)) (node (lf 7852597305) (lf 129757942218856) (lf 7852597305) (lf 7852597305))) (node (node (lf 9731940489) (lf 1144013269854748707) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 9297969747952281223198) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 8707529812508821061644) (lf 2056415) (lf 2056415)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 1134986279256260624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 130851816718356) (lf 15638241477) (lf 15638241477)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 927840484519739416) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 14161117196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 1044949469739221040) (lf 7449976913) (lf 7449976913))) (node (node (lf 112709673787525) (lf 138549404860444) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025331) (lf 864793387331960860) (lf 134702591025331) (lf 134702591025331)) (node (lf 729159) (lf 2097247) (lf 729159) (lf 729159)) (node (lf 16980598971) (lf 8707908152260916215888) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 1144021520219095098) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362592287) (lf 954849988864278558) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 1044912086343614476) (lf 6241820701) (lf 6241820701)) (lf 3162383)) (node (node (lf 1294480) (lf 711647912404434960) (lf 1294480) (lf 1294480)) (node (lf 1646665) (lf 954862083492184116) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1153019372147982372) (lf 15638257831) (lf 15638257831)) (lf 3424585))) (node (node (node (lf 13745036271621) (lf 878307490117713936) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819194023) (lf 954868679756480536) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 1044957720103157796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 129754318340146) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365063) (lf 1144021518340046878) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228325399) (lf 927851479636181020) (lf 4228325399) (lf 4228325399)) (node (lf 2023575) (lf 639585917098639368) (lf 2023575) (lf 2023575)) (lf 141304224719085)) (node (node (lf 1677910035) (lf 927853686511222860) (lf 1677910035) (lf 1677910035)) (node (lf 140200551866527) (lf 837761896110571560) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 8707745985290935238668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473693)) (node (node (lf 810740302977712260) (lf 7527109330774125920272) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035269) (lf 9371900854828492554298) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 11140464678) (lf 128108474212521) (lf 128108474212521)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 112155286536216) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 918844281589432392) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 127554758180906) (lf 8389501035) (lf 8389501035))) (node (node (lf 900799099506311300) (lf 116561319460888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 1144052852273938456) (lf 4362477585) (lf 4362477585)) (node (lf 5436416017) (lf 17180549168) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 130854635290686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175837705) (lf 900818892459933748) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288703145) (lf 6862945487022662680606) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (lf 9445881521099733975230)) (node (node (lf 1946378251) (lf 1144052856904466556) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 7379535397975390371892) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1044916484390125588) (lf 1597603) (lf 1597603)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 1144001175226662936) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 1144030862041153620) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 15570108464) (lf 8523735147) (lf 8523735147))) (node (node (lf 7453250302387237781643) (lf 107214866432028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 92365419511836) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 14966980688) (lf 1744981) (lf 1744981)) (node (lf 206715166064696) (lf 130857722298476) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 936828446616682632) (lf 878307492936286266) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816351084699) (lf 7822257243650597011486) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 1279072873654419468) (lf 810727101253779472) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1153035863748902932) (lf 15906676901) (lf 15906676901)) (lf 3506497))) (node (node (node (lf 4764852231) (lf 13086515228) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578863022218) (lf 1144013269854748696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898083468) (lf 14161133582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 140753058463792) (lf 7449747505) (lf 7449747505))) (node (node (lf 112159850864778) (lf 810737553727979550) (lf 112159850864778) (lf 112159850864778)) (node (lf 101716973625493) (lf 954865381221548060) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996333166321254422) (lf 1062965524495695952) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16846315707) (lf 1153051260938453072) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 954868685058244672) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 1144001175227203614) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 97865930522636) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 303139) (lf 7379454313390888255504) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1144013269855109172) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1153022670682914852) (lf 15503777959) (lf 15503777959)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 13086457880) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583339) (lf 954873077803057176) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 122606686961702) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 878304193193394216) (lf 113810124972175) (lf 113810124972175)) (node (lf 1396149973103722518) (lf 1144024264971190300) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289)) (lf 9445872513900345131228)) (node (node (lf 188423) (lf 1135019269370642508) (lf 188423) (lf 188423)) (node (lf 1441187619047669808) (lf 7822284270745919422504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 1153055654421626892) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 1026919682161262724) (lf 864770299735310352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 7527172407557188288576) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 8560118003799113007142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 138546786828312) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 954873078608461896) (lf 59928820162629) (lf 59928820162629)) (node (lf 1024109) (lf 17181261866) (lf 1024109) (lf 1024109))) (node (node (lf 2885787659) (lf 138546787147800) (lf 2885787659) (lf 2885787659)) (node (lf 3959840787) (lf 900806791724777500) (lf 3959840787) (lf 3959840787)) (node (lf 114912858284177) (lf 14161428530) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135041812513980596) (lf 127556503011396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035389090457605750796) (lf 954862082686615587) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416614568) (lf 756691605259616286) (lf 12416614568) (lf 12416614568)) (node (lf 614427) (lf 1153029265873731592) (lf 614427) (lf 614427)) (lf 141304359002305)) (node (node (lf 3959676955) (lf 810727101253746704) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 837768493180338228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 954855485616750616) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960662733) (lf 122604673695752) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773485263) (lf 2097200) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42333143932939) (lf 112163272884252) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 864790088797028380) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 15839420524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 17181868148) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 954865381221548067) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 7379562407478526738462) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 6789167508031340363788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 10551960982613777367054) (lf 918813493921284112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 7822338320538517733428) (lf 6912811079) (lf 6912811079)) (node (lf 9003074085041038983332) (lf 91270471270436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 107212047613968) (lf 10134610055) (lf 10134610055)) (node (lf 2885984269) (lf 927843783054671896) (lf 2885984269) (lf 2885984269)) (node (lf 61028197556239) (lf 1044951121959649300) (lf 61028197556239) (lf 61028197556239)) (node (lf 7047094321) (lf 140753863868464) (lf 7047094321) (lf 7047094321))) (node (node (lf 43431850270731) (lf 878307491057238046) (lf 43431850270731) (lf 43431850270731)) (node (lf 828761849185206420) (lf 900825483422728220) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023641) (lf 140753058463827) (lf 2023641) (lf 2023641)) (node (lf 68727732084845) (lf 1153052362060709992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117110136283269) (lf 1135014321366990912) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575611) (lf 7822230227550390878248) (lf 12953575611) (lf 12953575611)) (node (lf 794719) (lf 104463000387596) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 864793389479493690) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274569) (lf 127554355527716) (lf 7047274569) (lf 7047274569)) (lf 3457359))) (node (node (node (lf 79791760605864921497911300) (lf 98966985670680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583311) (lf 954875276826345496) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 93464058789930) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566565) (lf 130854232637496) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892706443) (lf 927848736896958504) (lf 13892706443) (lf 13892706443)) (node (lf 466997) (lf 1135019264605519900) (lf 466997) (lf 466997)) (node (lf 794713) (lf 6789149491433807593480) (lf 794713) (lf 794713)) (lf 1139548161054703836)) (node (node (lf 13745439023113) (lf 1135020368882270286) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222979120) (lf 9298059825442386935848) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990885) (lf 1044913185855242254) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 15503532199) (lf 7600977371862391160848) (lf 15503532199) (lf 15503532199)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 130853024677926) (lf 7315742763) (lf 7315742763)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1143993478645809168) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181279307) (lf 927847082797678656) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 1044928579018031146) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499207) (lf 105564055535640) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635749518) (lf 113256140750872) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750395977) (lf 1728560) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 9002893914660080746552) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 92365419733032) (lf 1187857) (lf 1187857)) (node (lf 466969) (lf 116554675683356) (lf 466969) (lf 466969)) (node (lf 14564368585) (lf 9127198728) (lf 14564368585) (lf 14564368585)) (lf 1720444884026638398)) (node (node (lf 10330573011789929414664) (lf 1144030862041055267) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441922744) (lf 954855486422417448) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 17181032462) (lf 1892547) (lf 1892547)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 864777994168942616) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827885064449117683724) (lf 9298113888429124780108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 882806686598234160) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 133602810945683) (lf 1144001175226662940) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912656949392) (lf 1044957721445335096) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783987) (lf 129756331606096) (lf 17114783987) (lf 17114783987))) (node (node (lf 9731956873) (lf 107214464090164) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909018) (lf 7527082316872943042590) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 666609713886167052) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 12550627467) (lf 927820693310210064) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 7600923348458071916596) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1153022669609173012) (lf 6778560549) (lf 6778560549)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 864790088797028376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 950340894631034892) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 1044942872669356080) (lf 17114718415) (lf 17114718415))) (node (node (lf 5167620109) (lf 116561319460892) (lf 5167620109) (lf 5167620109)) (node (lf 64324987297813) (lf 98962489376796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 16376389748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114833147) (lf 8707908145663846449220) (lf 17114833147) (lf 17114833147))) (node (node (lf 7748434236364146507923) (lf 1135009369000722467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592315) (lf 9298059819944828796958) (lf 4362592315) (lf 4362592315)) (node (lf 6510321693) (lf 855760899175481356) (lf 6510321693) (lf 6510321693)) (lf 3178765)) (node (node (lf 12819095695) (lf 1143993478645252112) (lf 12819095695) (lf 12819095695)) (node (lf 13490512007) (lf 927840485727911988) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1044925280483147812) (lf 16040927463) (lf 16040927463)) (lf 3162439))) (node (node (node (lf 1122313) (lf 837759150552727568) (lf 1122313) (lf 1122313)) (node (lf 7315267597) (lf 900825483422728216) (lf 7315267597) (lf 7315267597)) (node (lf 131405666967695) (lf 1004403882979688484) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 1153022671622438962) (lf 7852679219) (lf 7852679219))) (node (node (lf 9961593089371192508422) (lf 107212987695134) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228325427) (lf 1135012667535654940) (lf 4228325427) (lf 4228325427)) (node (lf 1827015) (lf 630578717843881992) (lf 1827015) (lf 1827015)) (lf 141304224768245)) (node (node (lf 954862087049461892) (lf 109964249792584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117023) (lf 7527109343968265453608) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 130851279847436) (lf 2089183) (lf 2089183)) (lf 3375389)) (node (node (lf 99517145063557) (lf 810727104206766096) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147973) (lf 7822338323837052616762) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 1153035864822644772) (lf 7047028777) (lf 7047028777)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 102258473926680) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1135012667535917120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 104465013653546) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111941) (lf 112163272884248) (lf 110512261111941) (lf 110512261111941)) (node (lf 401425) (lf 1144030862041055256) (lf 401425) (lf 401425)) (node (lf 5436448785) (lf 114354779979824) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 114361960628286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26939175854089) (lf 1135014319756378152) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543145) (lf 139646433230876) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 8560117987306438590472) (lf 1007709) (lf 1007709)) (lf 141304358985919)) (node (node (lf 1269787) (lf 138546787385379) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 1144006672785342504) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 93468420816916) (lf 1925283) (lf 1925283)) (lf 3227955))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 954849988058529816) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323595) (lf 9372081008709192351820) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 12751192112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624270987) (lf 98960543219740) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 900812289282998300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 14161576004) (lf 1728707) (lf 1728707)) (node (lf 206715971502168) (lf 130857453863016) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 114908697043081) (lf 1144013272338382900) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276699) (lf 9371756724247253647390) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 1153002877862707212) (lf 1826971) (lf 1826971)) (lf 3260675)) (node (node (lf 1279072873654468628) (lf 1143993478645219344) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 954862082686615576) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 14966423564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 1098992666072973360) (lf 7449976881) (lf 7449976881))) (node (node (lf 79174300680324) (lf 138551552344092) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 900822184887795740) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 2097375) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 9003056057440805912656) (lf 17114816755) (lf 17114816755))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523358271) (lf 9298113863140357341214) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 1062926485121531916) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 1573022) (lf 9371657637358869921808) (lf 1573022) (lf 1573022)) (node (lf 44535120453701) (lf 9298113875234985246772) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527)) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 900827137522073616) (lf 40133852209157) (lf 40133852209157)) (node (lf 11476983951) (lf 105559559241752) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 1062965521542905892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 134152364916786) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 837761893560287267) (lf 9731956871) (lf 9731956871)) (node (lf 4228276263) (lf 954873077803057180) (lf 4228276263) (lf 4228276263)) (node (lf 9076798002143725928598) (lf 1153002877594271752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304224719069)) (node (node (lf 2080579607) (lf 954875282128011340) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1153029266142167052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490077)) (node (node (lf 1026919682362613922) (lf 837748701971038224) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455598217) (lf 1135009369001033786) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1044926379994775590) (lf 128108541542600) (lf 128108541542600)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 113254932381720) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 9298077857433082495048) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478797) (lf 129753781469226) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900812293645844612) (lf 10939531288) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 756691601501437980) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 17181597744) (lf 6510223377) (lf 6510223377)) (node (lf 139104664330421) (lf 134153170223166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 900827139937992756) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532881064) (lf 7084306415907579953182) (lf 105565532881064) (lf 105565532881064)) (node (lf 1007699) (lf 129751499767816) (lf 1007699) (lf 1007699)) (lf 9445881521099197104318)) (node (node (lf 3959660571) (lf 79166716444688) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 7527109350565335220276) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1062930883168043028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 837761893560287256) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 9372081013107238862932) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735143) (lf 15838576688) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 105564055535644) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 1134999473395925020) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 15570985064) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 134156257230956) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 900827140340645946) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 837756398552432670) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 1153011673955860492) (lf 2056395) (lf 2056395)) (lf 3326211)) (node (node (lf 1302559) (lf 837748699420655632) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 900818887963639860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 8707908119275567382548) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 107214866432035) (lf 4765048839) (lf 4765048839)) (node (lf 3288686629) (lf 864793387331960856) (lf 3288686629) (lf 3288686629)) (node (lf 1695823) (lf 116008409235476) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 1099008059235991600) (lf 7315726417) (lf 7315726417))) (node (node (lf 112159649513604) (lf 878300893987373086) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702591025317) (lf 102261024309276) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 1071972723750453328) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 1153052360450097232) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 954870336271843392) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705567) (lf 9372080983420424912926) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353237) (lf 101164465455116) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 9372080995515052818484) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 104464611000356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 107212987154456) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419471) (lf 109957605818392) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 1004403883113906214) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 114361557975096) (lf 8389566579) (lf 8389566579))) (node (node (lf 13892722831) (lf 878307491728326696) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 927853678659469340) (lf 1515577) (lf 1515577)) (node (lf 729173) (lf 8560027915313891016712) (lf 729173) (lf 729173)) (lf 1153060609606975724)) (node (node (lf 10671546515) (lf 1144026468625399884) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 864783493874843688) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 7600959383852160712768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 104464745218086) (lf 128108541313192) (lf 128108541313192)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 139646432673816) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 1135017065582428232) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 11945787440) (lf 893005) (lf 893005))) (node (node (lf 2885804043) (lf 138551552344088) (lf 2885804043) (lf 2885804043)) (node (lf 7718002739) (lf 918821190502694940) (lf 7718002739) (lf 7718002739)) (node (lf 114912724066449) (lf 14966734898) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041812513849524) (lf 129755526299716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10035389090457605734408) (lf 954862087988478004) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12886417576) (lf 9297915704756752678942) (lf 12886417576) (lf 12886417576)) (node (lf 1007643) (lf 1153049057083326472) (lf 1007643) (lf 1007643)) (lf 17249059068)) (node (node (lf 10671579283) (lf 837748699420622864) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 9297996781644673400884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1153019371074240532) (lf 7852630117) (lf 7852630117)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 92365419511832) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 1004403881100640264) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 1044939574134423600) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946296333) (lf 113262784528412) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 900818886352863260) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 15839518828) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523833459) (lf 8707908142365311565886) (lf 8523833459) (lf 8523833459))) (node (node (lf 10403094675) (lf 954865381221621818) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 7527136360068471586846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 93467883945996) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 10671579287) (lf 927820693310242832) (lf 10671579287) (lf 10671579287)) (node (lf 5302181895) (lf 918833286473154612) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 878294295977984016) (lf 11208351879) (lf 11208351879)) (node (lf 7315218469) (lf 954865381221548056) (lf 7315218469) (lf 7315218469)) (node (lf 61028197523471) (lf 1062965520469164052) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657385143260479568) (lf 101167015591986) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319140) (lf 918839882200645660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777815) (lf 140753059438696) (lf 1777815) (lf 1777815)) (node (lf 1711436586065756268) (lf 1153055660595642472) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 98966046916740) (lf 1144021520621748288) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691405471) (lf 810740298346299432) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 107761535320076) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 1368227) (lf 6862999522521609830416) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 9298023806540972556346) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860261) (lf 129753378816036) (lf 860261) (lf 860261)) (lf 3391829))) (node (node (node (lf 79791760605869319544422404) (lf 98960543219736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 104465014505614) (lf 112156629106712) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436465225) (lf 14161362986) (lf 5436465225) (lf 5436465225)) (node (lf 8389566549) (lf 134152767569976) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671480967) (lf 954855485616750627) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 1144026463994478620) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 91268592222216) (lf 6510288921) (lf 6510288921)) (lf 1153060609204256988)) (node (node (lf 31337759301653) (lf 1144027568137027662) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575609) (lf 7822338313941447966760) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 1062927584633159694) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 127004935774343) (lf 918813495263854608) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 7822338327135587500096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 17181229094) (lf 16040960235) (lf 16040960235)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3228003) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 86863432089624) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 954868680561950784) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 1098971775351783466) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 105557613084696) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288670225) (lf 1135020364117164056) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 1826864) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8560226100085774745656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 107213658783784) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542169) (lf 1135023662652096540) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564360392) (lf 1044909887320358920) (lf 14564360392) (lf 14564360392)) (lf 14093884496544365527102)) (node (node (lf 10330573028832560988180) (lf 1144030864524427348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 9298113868637915480104) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 90169885884436) (lf 1892515) (lf 1892515)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 900806791724777496) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 9371900864724097204300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554371817700) (lf 936849882931986480) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 107213658325020) (lf 13624254603) (lf 13624254603)) (node (lf 837768498751226002) (lf 810740295393411100) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 696403) (lf 1062965522885083192) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 130855843250256) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059465) (lf 1135006073083625524) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751532957843482) (lf 7822230222052832739358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 81373255860236) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 837756402512576650) (lf 954842291477086224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 900818886352863256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629901) (lf 116007872364556) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983758) (lf 1062957271447273520) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81000833945388945089052676) (lf 10939531292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716797751741530132) (lf 1135006070465789980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9002984002601856041108) (lf 2097235) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599027) (lf 9003056050843736145988) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1135009369000796218) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 7822338308443889827870) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 882782497342357516) (lf 6241820749) (lf 6241820749)) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 6198817656675055681552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 9298086853637220974644) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1062939679261065252) (lf 16577798375) (lf 16577798375)) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 878304191582781456) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315169293) (lf 918839882200645656) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 14161313828) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 104465550524466) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593097067773902854) (lf 1134996726899245086) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825623079) (lf 1144019866924613660) (lf 3825623079) (lf 3825623079)) (node (lf 2023623) (lf 76974940848136) (lf 2023623) (lf 2023623)) (lf 141304224768237)) (node (node (lf 116560313360516) (lf 1135017070347386952) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819325087) (lf 7600896320263237877800) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 134149814779916) (lf 1826975) (lf 1826975)) (lf 3391773)) (node (node (lf 125906229469349) (lf 9297969740255699828752) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 954865382027067450) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 93469628776486) (lf 7047028777) (lf 7047028777)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 105557411463192) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 1144019866924875840) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 107763548586026) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 113262784528408) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477609) (lf 138546787385368) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 127558314950704) (lf 6510223433) (lf 6510223433)) (node (lf 134706483601589) (lf 127556100358206) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361898505) (lf 837768497676632116) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543129) (lf 1144052852273938460) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (lf 141304358953199)) (node (node (lf 2080612379) (lf 138551552344160) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 9372080988917983051816) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 9002776801278559600660) (lf 1990851) (lf 1990851)) (lf 3277107))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 86867861291032) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 954876377143345230) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554371768524) (lf 13153894448) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 11476885643) (lf 107214463729692) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 918826688060915740) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 14966882372) (lf 1990867) (lf 1990867)) (node (lf 206715971502136) (lf 134155988795496) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 14026940557) (lf 1144013269854871604) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 7379535385880762466334) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 738667307924226060) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 1279072873654468620) (lf 711647907975233552) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182341) (lf 7527172400960118521908) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 98962489376792) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 950367282910494732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 140751447654448) (lf 7449944145) (lf 7449944145))) (node (node (lf 918813498284261508) (lf 139648916504604) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 918836583665713180) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 936856480203276356) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 1153049061915164752) (lf 17114816747) (lf 17114816747))) (node (node (lf 46731190542357) (lf 918841539252813888) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 9371900839435329765406) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 1098955282677366796) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 12886196368) (lf 6862945479326081286160) (lf 12886196368) (lf 12886196368)) (node (lf 40136939708425) (lf 9371900851529957670964) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8560118002699601379364) (lf 16040911047) (lf 16040911047)) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 918841536031588368) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040419495) (lf 1135012667535654936) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 1071972720797663268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 17181327410) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431687) (lf 837761900606865448) (lf 113809185431687) (lf 113809185431687)) (node (lf 1396149973103820822) (lf 109957605818396) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1777753) (lf 6125057697579801018376) (lf 1777753) (lf 1777753)) (lf 141304224653533)) (node (node (lf 204823) (lf 954875284275494988) (lf 204823) (lf 204823)) (node (lf 1581121) (lf 9371783751342576058408) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 8707800028486463782924) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522845)) (node (node (lf 1026913085091496068) (lf 9371783738148436525072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 1144016568389992506) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542568) (lf 1062940778772693030) (lf 128108541542568) (lf 128108541542568)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 116553869918232) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 7822347338732888768584) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893029) (lf 130853293113386) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 13087014936) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 810734797835190300) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 17181696048) (lf 114912858317001) (lf 114912858317001)) (node (lf 134705544077493) (lf 17181425726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44533509398541) (lf 918833290969448500) (lf 44533509398541) (lf 44533509398541)) (node (lf 105565532881064) (lf 7379454321087469649950) (lf 105565532881064) (lf 105565532881064)) (node (lf 679963) (lf 130851011411976) (lf 679963) (lf 679963)) (lf 9445881518900173848766)) (node (node (lf 2080595987) (lf 711647907975200784) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 7600896326860307644468) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 6789203541226405904404) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 864783491727163416) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 1144052852273938528) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 15972810800) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944059559947) (lf 107215269134364) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864371) (lf 1144006672784883740) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 15571083368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523849851) (lf 17181802604) (lf 8523849851) (lf 8523849851))) (node (node (lf 1812111379) (lf 918841538850160698) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 9297996769550045495326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 747674507178983436) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 864770297587531792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 747687701318516772) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 89619861536784) (lf 9597689991) (lf 9597689991)) (node (lf 3288686605) (lf 900822184887795736) (lf 3288686605) (lf 3288686605)) (node (lf 44535523139599) (lf 14161182740) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315726385) (lf 140753326932016) (lf 7315726385) (lf 7315726385))) (node (node (lf 112159850864772) (lf 878304192522305566) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702591025301) (lf 1135009369000722460) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 140751447679056) (lf 1827033) (lf 1827033)) (node (lf 9372081034555501134010) (lf 9003074085033454960744) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 83418980840616371454885892) (lf 105564055797824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8523341855) (lf 7379508369780556333096) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7231952416195958210572) (lf 16980353229) (lf 16980353229)) (lf 3178773)) (node (node (lf 352291) (lf 756683908678221840) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 79790579942186610048679940) (lf 107213658325016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583335) (lf 1135017065582231576) (lf 16040583335) (lf 16040583335)) (node (lf 5436465229) (lf 14161330214) (lf 5436465229) (lf 5436465229)) (node (lf 7852679253) (lf 127555697705016) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671480971) (lf 900827139132686376) (lf 10671480971) (lf 10671480971)) (node (lf 4362543157) (lf 954875276826345500) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 8707601867903835865096) (lf 5973385241) (lf 5973385241)) (lf 1153060609606975708)) (node (node (lf 10671546503) (lf 954876383787122766) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 7822320299542938452008) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 9529851918) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 10847144904496058220550) (lf 900799096754339856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 7822320312737077985344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108407095464) (lf 127554489745446) (lf 128108407095464) (lf 128108407095464)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 756691601501437976) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1044932977064558640) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033287691) (lf 139648916504600) (lf 5033287691) (lf 5033287691)) (node (lf 92487031319405306755432466) (lf 954849988058529820) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912791199944) (lf 14161477688) (lf 114912791199944) (lf 114912791199944)) (node (lf 1103514964915290292) (lf 130855037943876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 79724190736521) (lf 954862082686738484) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 9371702681051725103134) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 1153055654153191432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291885248)) (node (node (lf 10671579275) (lf 864770297587499024) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 9371783757939645825076) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 101165002326036) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 1134999473395925016) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 14161084424) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 1062953972912341040) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42333143965709) (lf 116553869975580) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 918833285130780700) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 15973638254) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833451) (lf 8781695118660283990078) (lf 8523833451) (lf 8523833451))) (node (node (lf 12013707411) (lf 954870335869190202) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 7822284265248361283614) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 801717702841729036) (lf 6510321749) (lf 6510321749)) (lf 3227913)) (node (node (lf 10671579279) (lf 954842291477118992) (lf 10671579279) (lf 10671579279)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 93469494558756) (lf 7047274535) (lf 7047274535)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 810727101253836816) (lf 11208417415) (lf 11208417415)) (node (lf 7315218445) (lf 102261024309272) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929465414) (lf 1098994317488193556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260282928) (lf 7010591508201761865778) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 43432789794827) (lf 918841536971112478) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319124) (lf 927847081589604380) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728711) (lf 1071986467847127148) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756252) (lf 1153055660864077932) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 116558232961156) (lf 918844288233209928) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117051) (lf 9371756729744811786280) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 114358605185036) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 900822186498523194) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258185) (lf 134151425392676) (lf 7047258185) (lf 7047258185)) (lf 3424597))) (node (node (node (lf 79791760605869320014209030) (lf 107214463729688) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130854635782310) (lf 1135019264605519896) (lf 130854635782310) (lf 130854635782310)) (node (lf 6510223439) (lf 14966669354) (lf 6510223439) (lf 6510223439)) (node (lf 8389566517) (lf 17181376568) (lf 8389566517) (lf 8389566517))) (node (node (lf 13892706439) (lf 954855485616971816) (lf 13892706439) (lf 13892706439)) (node (lf 532537) (lf 954876376337989660) (lf 532537) (lf 532537)) (node (lf 729161) (lf 8560036922513145774088) (lf 729161) (lf 729161)) (lf 2089087)) (node (node (lf 31337759301641) (lf 116559172075604) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197744825) (lf 918826689403387944) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 140747018207246) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 15503515783) (lf 927820694518611984) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443753096) (lf 918839883542921280) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1153049059096592422) (lf 16846266603) (lf 16846266603)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p33431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9a3cbc2ef064a1e5c3d0c83b0f411e564228794a0e318f4835506f9fa22092836c3b90fcb21143f284d2a0d71a943538594a0171bdc37c85fd0b5e18a27cbc34b1f2e402a834c51d1f91419e33986b08f6b1edc3da506590961f6e40b87da9dd70e5405f8eeb0a3606ba831c6c50e25418634a85550ded417e7a482e2a0bb053c0c3502d8ac20d5c816505b8cfe1ac277cc2fb1df13e6617f8f98a0b313ec2a2856ca0af157c82350558ab61b041a98fdca0a70d141ba4fff85fe0d342af84fb0a8a3ffa828c4ff209f1784359504d858606122b4c4f9091e15a2825c0f31e2d41260a681aca08f0d4c38150458b5a07b2816c6b7205a3bb2821c4f9092215aa820c0f51e2d40fe2a28fc4a07b03c40e8503b8c620a0a3bccfc502da20040dc87b70ef140e629c86f68f3320ac3cc50378a8a13f47e29035830e40ce3fc903190561d7a817c6191dbd40b67828fc8a05720ec41c86e0a0531b0481150278d961bda3b8c7ab0f6621143ff87710ffa06e4287856ca04b3e5c0dc5023869a3f0e7e18fca9f273e4c4214fdf9fbe1dc2810c6cf0d9a165280fc03d02ba407600b80d4a03712bc3668670a03321143b88ef2a02f1594368836b0e314056079846aa02712ac2a984c4a02312ac262500f873e1302806c499081e112a805c1711f7540262d38626a00f02d40d7500589561302801c7ff0ff93e062fe8f80a00304fc1534fff9fae15b27fec16f030d3fee0ca81ac9ff33e843ae4ff7831e05b47c781b89e133c240c34ff5878a13b27f9c5c50b4e17c27f8c6310cc13fbe31e85949fdb0a5c7374feb8c7a19042ca4fe9829e3ea62538fa89fcf1aec36f4fe5852e399a7f1c55b1dde1fd442287711dd93f862af8fdc9fbf21143fa4fdd8ada1fd442288430e053f6e14b83389f5b13dc2538fac8f3b1edc3ce4fd99dde3f5e1ba8fd58ffa1ffc3d94fd38fea3f4642288429f9f21144218fc89f9b1adc7e5c55f069a1c0a7e4c55f06ae1c0a7e3c24f0b293f1627e856c9f87210c42287ab06e93f060cd86bb1f7f15840b8829706a20c943d0883b0ee606e27dec83b10713eee2b08347033606e27dcc83d0fbe12ea7dbc7e10ffe20fc36f4fb58dbe3ece78e8eee8fbf20ac3ef4fb1894e13c425d8faf9e563bba7d6c4bb030e1f763ee883b0eb93eae1b487129f5312ec3ef882b0ed206b27d3c6df0ada3c7678e88389f4b19cc36f47778ffe1dda7d1cf1f03593e8641d87669f3f1ae43704f9d8d623e6e3fe87ff105d3e661a58ef31f2f0dd47cac7711f2721143d54f918d6e1b7a7c7c1ad0ee221143b24f8d8aa60e7c2614f8b861e140c0c4477f80f61dfc419873a9ecf3df4335801f0b29174e0ee85d31ecd3e2601e80d49f0f20bc7c2c7ff0ec13e0e2e58f689f03169c3144f7f8c06029412940d7815e14ea069c0d3000e035a20fc1e1083d3d2e2da869a883f04fc1688f4a873b0e2420f839c886714ec772843301a93df60f082cb0cd60aaa3e0c7f30f813dee2bd85890c513de606a8f77886a111c29d4f7587860ff27b9c13f1ee300f40ae4f6f878a00827b6c389096a0e6a771c1e11dc53dae28284ec9ed3169c2f74f6780c208027b2c5fd0c4d3d8e0d281a300413d861ad83368e8f20d43a34f5f8aae1bda392c72500053d760d1833a8e4f1c9c0014f5b8b66189a1dac38f088a0ed27acc3890b4212d41ce48218a0a131240fc441086214ea3c4c8330f111d8e0c487398e721d8a37ec68902ae1ccc41046f58dea149c37e480f871e0ed23dfc389073a1a243df880f103d3d160ed8f448c5f076c3174f5790661dfa406c1db008e16e40f847838b8a17ba395c72b0f051cde2ba873710193d562ff86010a751e3e0ed866b0b6e07cc00482aa8e5f1cbc3c74f53871e011c2dc83b09ea31c443904759871e011c2dc83b28e671ccc3ac4f4f8c0618a27a6c7810f1720d43c544538aa61122226c4530a4a11323dec8230f793d2e33582ac9e93076c02385b903dd3d1e30680b104a53d162db866b055a00240f948078e56201c2ba462f854e0aa4004857b03e518ae31585790c5d3d0e42287709e8317142f64f3f8b5617b279ec5b10de53cee33582cf0d3d305660a867f175d3ce624385e11d953cde02685bf03ed3cd612382410b5a17b2799c0b10a753cc633585a90d313cbe414882b0f5d3c562f085e3162d3a2e41687cd902e1f322fbc5e1164517d62fb85770be933d6108820519e90fbe2b18f1487cb0fbc1f284ec9c5738ac32d86591d1538ae71486551c553cb630286468c0f1b54369859487ff3c0c0e3819f00410fe61ff84d907f1181630386050a753cae3fb8f2990761f72793c19f01653c960d58f238fbe20ac3b44f218a8a06ac2b58f1f8ece3c7641d87f69e37100c2114f19882a11c278bc5630782103c24b846a9e2b0f042374f138da21c52788c6cb0df53c3e1b38a549e1b09d419e4f0b99f2340c10a8d069e131dc4422875a9e0f1c0c782c7770ffe213219cc19506490cde19c8539066d3c0e0ba819d038d3c062d485ec9dff0c241ba4efd8c423bee31185949de715840c78ef29df30a5c17742c7852e0b1a77bc389091e12241cc4ef58a060c143584ef386963bb2778c64f0c963aaa777c55b09e214fc2b64eed82e206e2775c5410916108a774c55b092a13f42b84ee789fa15a2772c0a3014e14ea771c13f0555) (ReplayFast.packedGroup 6 0x20ee3398147098d20d618090b0898312ac26048338a86441a415c5431f6920a62ad90368ee3156c3b845618ac23fda411c54b1fd11efe2d087be87ff159c1ff481d8ab63c8240bc53f1f61202e17f8fd4901313ec82a48058aa24122401c1e11ecd1ffe2ad90428fe7156c82c439d8b3e0e723f8c20f19e91c1e10b8f368ae3156c2b8429f83b20a7a0fbc1d503ed0e661c4839887370e241cd44618aba118225dc4a7097512de25384b68adf156c2b747038abe1c0a0dbc561036d06ee2b081ba8e03157c38044638abe1c1a22fc55d08bd078e2ae846283a7074c0f1451f8ffe147a3e2c7ff0f891db63ff876c8e53208c394473f90461cfa3f4c8350fd11c9e41a87268fdf20d440e47bb906a1eea3eac8170fa91f2641587c88fcf20ac41447cf90761f3a3e9c83b0fa51e1e41d87868f8721143f3479f908a1e7a3d4c7a90f851f1e3f987c68ea31fcc3a847418fe61d023f6c8330fd90efe41983be8e4b20cc392474b90661d2a2bac8090ae91fb640185748fd7202c2ba47e9900a15d228fc7f10a3d1f9e3f6851e8f9f1fbc28f44d38fd2134a3e4c7e709a51f163f584d2881b1f3c20643bf8f8a0efa3e3c7c9077d1cd63e383be80071cd4001472d8e5a000a394c7290005428e360819b214515a62ad8568a26305c40dcc561037144be27e856b8ab615aa896c0170559403e2828553201d1c162af8704a177155485d500183c240027acc0311eb13cee2db8f3a9e8b0b3c7a2478f859e1e3a789c5651e253c662b18f1883e7076c0f941f183b607c21d9c38f076519c62578670828b12c40a241ed83b607b20f7c1db03dd07ae0ed81ea8403077410044c989561322261c4ab0985131e25584c6882f0e4c20b43b1871e0ec2235c56308d5094e0ef825288db158c23644698ac611a2237c56308dd11c62b184708e33159438c47158aca1c52156c1e105590abe0f082ae8557078415542a783c20a9a154c1e105511c4e2b287128e2f159438b501b8d4a406a7bfc1df1efd3d1e0ef8f469e07159c78141c78ace071a895c3c109360ff2894c16f1dcf13f42ad818920663b9a3b1c4fd1dde1d8c4005127a0de1ac2892c49d07ed448e2c185eea24305bc17950bb89561a4485d511f8c56186473c4fab8aca3eaa88ec2c3058a37327d6c16f1f59446e25a8c909f731a1c7dc51198522198288bc5511ff53ea63438fa8a05b063c8164fb9894e15447dc51158fc220fa889c18f035944462d685f0a21f1adc2a886de9f731b7c0aa8fb89f8b15943688faa8ffb156c7e287fd0ffe20bc87d503f8ab640fa83ec5030aa241f287dc503062243ea7d4c5511f51439e27d85e321ce15b62ad856ca21b156c7ce856ca20f13ec883510b8d763e9a2f3c503062201d42f387610311442635b85510cfe441e3588827107320ec41c86dea20b209c35651038a061aca880c56102da06e2865c54b029e3fea186c47b21b50a3e18685e3051e432a87fc48f0cc141160ed9044a1fb051c80850cb86f61ebc415882921953e4e7c98372a1f7179c35950f98d921b1c2ca50f78932112287ac5290a721bea3e5c82b0f951ede81981828edf1edc3b750f3831e3bb23c6c8230f19210e2ad903f0fea211442190578d82415a878c5450d8206541aa8fe19fc243be2668f06a1db1b041a98fdaa08f157c36086b3104a21144219046a1d7156c18885030bc640fc85bd0b70ff943a60978448a02b159c1e0849b2029439e3fe87ff105e432a872c0cb0041430627d854520a912e625384b88983130480783a50c5142e6860837a8ebf42e43af50e3829a152c3428faca1c3053c7d6407380e6047286fcfa10f5943762fe906a8ec342dc3b050db87720f7a86cc1db05b9435e021815ea19b0b7486682de9f5305547d444c589561312398c0030fe61cc286ac545031e1de62b08778a1a705b40c350198ac2416480c87f4a1a301bc0c444c58aaa1312776c56106ae3bb2262c1ad028e1312867c4a7028e12ea3b3c7f710761d9c0d750cd808607ba865c3030d6543263598829217320ac85c47e18ffe1f823aac7b70ea91f5e42287d6a18f1714323418b806a03320c1c18b099a060a862c51d0a1a06b2861c2ef057a06b2860c18720621eba85fc4a709ea0554342854b0975403e255900e9f1b12ac7c64fd5869a0dd277fc55b20b23f5477f4815902e205285ec5570de542ee1d284c0a1731ebc1bd48218956155434a8820a16f1ffc41786b2a07b159c81e81c6a0bb13dc82e4f0b9bda08ac78550b58c6e1982859c5570df142c60b782f1042e0622857c3030bc61aca856c5570df542ae0a781aca04b15848124f919f2242263588fbba11220e27cac34702da0dd47ca8fbaa1531544853c14d209242967fc8186a1470d54783c55f1e0d4286185814d0cfe4236281908ca13f140c2a884a7029e19f425d9073a0e61ac284ec6b7213141f6253814f20f9426e0ad81590041426633f8fa6a12f17841ef5095832a4122849c5550df54246207853aa11f13ec77786851f393f762ad85430d6e3f72846c1871f0e1ac2845c1550a961a147d450899076209a843c76d0ffe20fa842c6bb210719fc36f4f079e0e06e2831c5650e36418a840c5270a520cea83fc4a720fb19f425d507b8bc2198283cc5510a0619f47f45077817e06ba83ac55b1f464162839cf29104d3e9e2ad84fb0a86)) (q (ReplayFast.packedGroup 6 0x1b1437b47c58f8a1aca954c3650e2549862819260a0db157483644d38aba0ee42695047a08e294a953c5e1177143862a5816f21c14a8e30c92a2a54b02fc2a781aea5471aec37051bb8a0646ea94dc17125354a863bb879aa53f0c4c0b0529d8cfe442a94dc3511df1147e28f883ea533094c13a92978d9e1c623c9c61f0dc10b1e3c982c6a10b19fc84252958cfe19f45e5528fa51e4a5c94a8e02a52f09541308d3ca52b096c6a1528f9b864a3c6df529384aa098c70a529184ba38d2947c2571a614a36021928b8b6e07ca1f8c4fb07e13c260b68f0922014a260388ee6a50f14342b643f189ea140c54443e787e20f9c27645c78b92171c27652858c8611b2941c7d3084d49262d49248a5033aec73782bb1bc149fe2d981f2a4fb1a144f34fc98d6e19fc7e4527ba00615aa93cc6b124ef3e6c2b552638a06498a7d6cc31151e1a147d6484f8a1e1434783479d8f3a213a93ac16f21191e4e3f08792a4e70d4c77c52718d0a19fc5455089a0de415a842d0892109449e8939056a4df19f427a86b0a4db055c05d8730a4d706542a881aea4d312542b7526789f62072932c4fb23dd444e2a291128ee30d2c0b8877106e9498e2a1867f240b48142b65261a06245ba92fc2f9215149760a68828a4b70d5c86a5237829a48da92cc1952115059e79590be82c3059c0048160a4af05bc92ac14f1051494e0808f16a4a305bc414523d8a9648f4777520b8d8a0d7c9059026a0171b141be900b20c61bdc37c86210b5e41aa927d129249b3ef43b9513f8ce644fa41cc673107118d60a682f9105118ce2af8fd10fca1c0431b86350c65492e01f80cc900f02ac010440d900e10328dbd1b71ddd49262d386f4a48f103c080847080cf1cdc0338002a48b186421352438c063d6a7d1c14f0a963e8a920d117247f3c7c81f523d8fee3e848894fa39f4640fa91dc30b211d48e6335869ea46f0be40c350d186224342906c673241948d68c887f4a4671e543ad5231872614ea917c67d1f4d48b61898246a43b48742b6522b86b60e12914c53f0ad5489e7ef8eeea44b19cc8134f059e0a1c12805c6c506fa402c38a52239e864712910c4eb038d487e777921d86a2066c3fa8f432261486e2d883faa4331e6c3cc8777242f21248345215807e07ca909c5e90bd61652908c1f90481483e9028eeea41b1f9c77a520b8df216bc83190dd0e2948262d7869ea40f17f42ca52059f363bd27cecf9d1ddd480e03783111dcd4806368833aa3ff18242ca51fd849e0cf28fdc1b50395463e3fc90310fea1e540b781870312051c032918ea3f33bbc3fc87e72085463e16f8247052a07d4178484582de463a31fc06f108918ee31f863b0b290ec62d883b0a3ef05c48515105896e3ca488251f58d0e05546d647c58f8a20ba8f9c41308a147c688991ef9e3e15b28f6d0030ad919a6334869aa3d7028406651e98fce1ac28f3c6d10e31479627383fca3c70f0423451e185f61ac28a5c7f71f423ef48a551df8ce61ab28eec519084d476e78681c6a3b3400c2b751d788061f0a8aed15d097547561d985b1089d474e0e380f781ee03f401051d18ff2473e3f386aca39b07e403151cb8b72203a798c2db1e620b8a8e4c7db0ff5471e137824d0482079401051c586a2066c89851c38c8a11a28e0c3c1094146fe2fe8628a37b40cc7da51bb80e245ba8dcc4e708e146de3fc9031227705bc89d517d80e245f28dac6310e0146ce02083b0a363157c0b787c5109a1c02832c45f20ca1c028bfc0a101a10f76280867309920e541f0917f07b946be29a8450a35b02d422847d581b2071a3b5c7d50ed546ae35b919ea35300440ae51a786da3fd6368871280b7016c7fa51a5a1f214ea8d1c43f01a1433e33990cea3430c2c358519f8c6e1c028cec03d0199466e2088594a0e742fc3429072a3333bf42088448a32f117c8cac5190e01464e126833ca3233d0c7e89069a0d23bb2269c4d30f9a0f7a8c7c30b0d0a054c846518d8a0646327dbc6b70aa219f47db907ca31b0c2c884518b8d6e1c027e4cfc920de3bd28c4c0710a0217847c3d16f1f0e45d28c3c1a1038d461601b8092a307005c0ae5181a2de3e1c77a517f89a21aac0c4517d8bc245e28bdc00f012545e61f083df072a13440c286ad028e41628bbc6c10e0543f633990fc88cf18142338416a2eb0c143595173878211aa8b1c39722c545c6209844aa2df05bc1828188a2db19f42f086aca2d713740e351698b5e189a8b3c0a101a93c962a8814f1e4a41f28b2c16d031e06da8b1c53f0cfa3bbc79584b6a2c315142b6818f0fea3d0c0db515f9fa21c028aecf290fee15b28adc7951df145660fa8244a2af1fdc2b55155860a061a8a9c3b9212d45460ba8020a29f1adc381514d8a6e11c28a5d0c50dbd452634a84c88d47103c234469d8d4615ec34e5147a0e612ea8a2c56b1e5612ea8a1c175028945062648f5305c544fe30886f4a27b1cc43f546338c661f1c3f5513b860a417289cc3d10fc944de2d583b0a26b14148085133860a440e3f39102a25315447f35107814a0352858c6731de9416633984c8a0931c943ab50438cfa3bd281bc0470b7207ca7fbc6c50e253fa67cd85709fab3e844024fb58a8a44ba7d8c4210a321b827b3c40f08d53cde216853a9e431c9c39e4cf5828e404a422c301225100ee01b803b0985) (ReplayFast.packedGroup 6 0x1e0445f87e5009e1cd403d847f026e40ac28e86db108b04e442246db82ae1cc405b81ae826f1b6c32487cf03c604dc06d8730917f0c4c0a8841d179a145426786e10c92195432b845f1786125c64648458e0e0bc23e3c31302a210745e68fbd0a861ae430986e08737009c7de87d30a86156c30c8489080a10841cd87b91f3e1fb2202c513080610143f287eb009e1f1a40ec4fd0ad91e76242854309fa156c7738187004e0f4403483d70fca144c2548423084218543f5873324d91e6e0b79255158d18e6189841d02a20bd45278a4d14a20fc433e8f9c88b315a4244849508fe291c524879b133510760a8831305ea11645278a4d10f621fc1f8855b094e282c20e8a2102e2063c77787f50ff23d0c3f287e7238a44c477683b7209e1ac43598a430686294c52386730bae1b2c831871b0e2a1bd426d86a70d4a18f40e58595011e486a20ec31302a211645278a0b149a0fc41c1831305ea18e452986c506ca1c5431881c91336125477787f90ff61f9c40a86b10ce61074308828d0cbd18e618982f50c7207244cd479ba096292a31cc53f092a3bbc40487f70ff2290c3e987e70d961ac433986f70dea155c3088a49017e207425a842a837305c40c78357244e06e222cc1510626116431c8ac48ec714d4224468386ba068419d468189ba13a41fd4639862611640a88bcb253e053c1c18dae88b31164339831302a218e456186779dea3e6c81f445987060c4c0a8863902de247c48d84fd05ea080c22c8ac30a8a40fc41487f50fee1fe40a581490f2a1f4c3f390310d6606240328677179e20245cc835d204e420437a8557052a18445dd82f10b7e01340fb87810e4e0724062840713c6034c6a88119084d19de17a86b30bae247449086c506ca4aa420e871509b6139c2fe906b209e16c41fd8bb288b30c4c0a88639164e0c4c31c815102de2b0c92d8bcf0d8a0e0c48e892109fa0bd481f90d50ff20d0c1a887e72062418c38a8b990d660624905863d0bae019437a852920d60cf42d9826f0489107638d86f4879b05b492a405382de14fc25384fd0ab6053c89d818f0eb61d748188f430fca3e8479487f9036e06ac25c922908b2014c04c802f02160f3420e80e507321eec3a6463982de483c34086770ce6054418982f504064954341863881df0f24077846a8c731e6c17a816f24aa14fc25384fd0ab6202477787630fea1fe47a187951fa21f943f390690716013c35985bd07a222a455c8a970d9606841ae833b052a0bc40fb87810f0a1fa43e386bf0c721c023cdc2f502de495456446838a7e1e6c1b2835f152e489c341479b915e22ac362871b09fa0bd4831871509b6139c35386a50c621bd430885fd1df641ac55f92490b6212242b587f90ff61f9c40a904f0cbe2af414683f507f604c44d94683a38a2ae2284c00905550546422815105ea423a0a8c37d21860fc4422855b1f5a0bd410188c3117e285c0b781511fda2c243ce8ad30d96068419d82950f360bc43418849109a1f9c81890030d6645bc0c3856d0ae216fc0138707009a14241ec87850f921d043e3848100f51a0e0b7879d15a61b2c0d0833b052a1e6c17881f5117e230c8ae856d0ff21f9c81886b10d6645bc33c86830b7e1c1c3c087e90d7e1c043188639050a040457f515d8a1a1c043188285020218dc57f479b8f361e543cc9003104a21242b685710d66143432787008f3b415c3ce92729fdb430c83186a50e363eb4189915d15a60aa47f6515da186418c27586c50e361c540a881a123b5450e13a81c682a33eb494f88452186285c0b788c1118a22fc1f8855b05ea080c54f929b15a61b2c8a18b090e36482c29e8557210215b457b82950fea1fe46d78cc709121e543f381cb02a21f9477382f10d66413c08280550efe1c1a8a1c16f06ae48641778295067606347768f090eea0af48f4510da0ae2d3a861c3f1108a0bd4861867f0a864432861cfad160d429e29f915ca11707d41795073833a450a422cfad14323eb44228b049f5b0bd4839818f07e24b1c8458fad02e2429c0a681871e121d741ab8f29217e30ca853c17115222a242a581552185422e0b8929b14be438c5f34fada58e0fc4839818f05ea422c0b890a7029a497c7d6854b1861429e5448fa9151d422e1af92c720e60c4c17a871b241214f41f8818f214e422c54450a782e2063c85352c7a5924b1c839854507e2063c18982f50ada1fd43fb87f91e861f4c79487e7217e4a6c87991310d62297454683430ce61b2c38d92090e2a1bd42ab86450c2229ec54184890806031421352c9a58e15141f882f524e24432963d07305ea44fe0b6925ca187063c1ab90f30ee61dd47d08f290f32430c25d4efb8bfa3bea40ec4f10a96122c05f856b103a1fdc28d87d31e52109c89f84baa0e70e0c83950a582de4292163d0bf02aa0b1a962c7f7207d4b0e0b7925ca14b05342a290a4a57f067429d50a5a14a4252839d29f20e64afa960c40303c54afe95f8a2d0392269c1468e3aa57f05346d7507387e20bd483952bd8d0a36b295dc67321194a8627a908aa5374a6c95091c4a5731b2c19d40dd82e247140db8a4301ba3c4c95bc64514954ad629a8714a413418c36286a50dee482437c515182ee4542959c14f09ee4ac60c78f08a55f05542a58685228d43b687687a1108e415a956d0571519451e27a9146a557))) (q (q (ReplayFast.packedGroup 6 0x12cc18982f50ada1fd43fc8f430f2a1f9c81891c523f61ac481581890ce6051c0cb83430ef63eb429390130e2a0e0c00184b30852156c27d817105ea06642a1856d0ff240c40c487f51e861e548fd902b032e0d0c18991c50ef63eb429387130d4e1a940a387e70d6219cc26386d90f1212240ab4789871e245c31e8fe90b2a0e9460a477b89b6141438986d10e673fa45c94157800612cc214855b09f605c417a81990a8615b43fc903103121fd47a1879523f640ac0cb8343028e1f9c35985d70d6219d433d86730706149c38984db0d4a1a9c263838f02ae076c2dc8fee82af019401391c502e206d4101824503ea0bc409c829f0f221e24399877b02ae074c6f281cb025e031469a4199862606642148a510706000c17a884f17aa249c494817109f63fa45db85052436489c2b687f50ff23d0c3f390311f5a471477a902b0a4e2e74339814706be3c4c2638713074a41c20ccc42909f6000c18982f50aaa0664824884f211a1fd43fc8f430fce41a49539174a11b41241898429109e40fc564484f82e213ec1ab884f03754126001855502e20e0c21484fb06260bd452983570a2e213c2b645178fea1fe47e887e720ae1ac49128a42837748d42b64199870610a427d8003211a1504936856d21621fe20cbc027220206ec28b818f0332065c02587c902ae0e2c824526d885215040018555070613ec189887b10fe482c90e8a42a11b000c2aa838308520c4c17a908d10f621fc524920b148613ec8e28fe90eea291c3f39067201d423637f8383085213ec001831324da42c43ba87f90ada15c4287903f08fe44c41a1908ca1631554858526d8aaa47143ba90b18fce42c49555007a00e04ca92fce4f025e354292dc0df0e49489e2a18541177d41a60b884fb0a0a486c7d688490ff241a42b6854117813eb63f390311f593fa627d848f1fd2413a90dc505201e3e34339814724e947ee0ea81d905e1476e40a865ea3874a0c3fb51bd8bb61e728c0c51308bd45762a1856aa26b07840ef8337121d037606e8a52a11b2b2455c8ac10c8a3c4a815c503030d3eb62818fad1de9402e3f390509f5b43f40c34269817a0a3430d82689e7316bc34d46d3a00a40ac80844299e720c4c52789251246000c17a86d317a215547d68b9b0d960e0c78690270df22f4c339861102de140c2559181211a3bd40388147104a209c5da8f431fa21f4c282906909863e345948395177a159c0d08ac50a7602fc2a7840108513eb600183130da62f442aa8f39149e249449182f51e1a2f4c0b7850320ae21243f390310d62061c8dd8673028e44d45da4f0d8706402a369cf391f5a0c4c1c186d317363c345e990c31efb38ec74b8f7d1cdd430e154866f0cda1c4a7bec2ed064237f470d823321853c361a98e968da73ce47d6831300063c341c18105158a072c0d08f7d0da60aac19b824d017a38ec74b8e6f1ad20bb40668dfd006a430e1368d19021a36127becac5020a0cf419d824d1efa02f46b480cd01a600f402085530991423e36887130d4a0aac19d908b8342072a786c3831e723eb41898003002e00240d1908b16523c0c0808bc5211e2f4c3688f0d1e25423e71d908f109246aa847c105149e05bc28182f50fce40c43588189237619cc0898bb5201e033c6b4508b9e7204148fd506fa022401409f902b808a05727d5c5270a520cf279cc3830626000c491892513ca07245948f390eb61d7439c8f430fa620c47d58bd10aaa2b148e290f31736482c5e94fab9f5a0c4c527850300060bd483786b122ea2f4c33985d70bc22ed4282808f201e44ac5de8bc50c321534201847708420e5480283fb0a4e139c3894f39862627947d68a4f02de140c00182f5030e06240a3806520562f448378bd303922ca479c8b9b06a23a5a79cc92512463c4c3688fab0c7a191426d906b1e7216d42d485b709860914294826f06793ce680984c7177a0e942d585b10c322ed424f8f38a0df0c4c0e48ac5205a2ca2815c3131f5a293c0b789251246000c17a8ac520de2f4c81586310c6e2f140e480f516520a141ab9219211541be2aa90630d8a136c38a90110c7a1a44835502b83922ca4782c3571e0a43ca7f6c6b120de1c027d6c31306c20d8c1ad8b2917a647dc5cd4f9f8d8a14ea7cec4a3191a12827cdcf031f36071c1ff8537079211aa7cdc4e902ee11ac20a80209ddb11bc23684e90a6e071a646c5051f19230e24680bf1a9122fe28283fc908b18a43f6c5810bd91fa62aa92aa8f8f00f402084c28f37169c122475783f209f239bd06b0e2d18e607480ed0041107604480830041054601f927e80070544189800305ea18e45e5841d17a2427c5624735a37a417236dd0210c671c4c204d0710e2904de2489288800704dc20e815106260bd431c879b000504de00191f90c71000e31c84fd083a05441898bcd0a8615b431c831302a205bc20e8bcd123e246c27e855b05ea1fd43fb87f90f2a1f9c818904f1dea45d45d986750cf617640c4818707362eec09b85190802144c3f283b7009e18cc5e780031786125c8e14003809e009c0b7891f1236102420587e90e6e000c3c08844826f0c4c0a8863909fa246c48f841d179a05bc3fa87f705ea1fe43f3904f1dea19d433d91750bb240c47de8bb30312061c1cd8bbb004e3e843eb87950a86156c10187c70fda1fac3f4873b0eae) (ReplayFast.packedGroup 6 0xc4c1c25071a0d2123c244895ea0d3259423e8978a0cf24fc8e288e2a093006c835504789e245127f7c01d00163cf60af82e09bcb1c6c74b49a38642386a495ce8f0642384a2dec7551001037614a906309c2136c38d86c50e2a159406e8de524121be43c485fd125610a42de8f3d13463e3694781c91dca069c7bc4f3d8e361b1438a86f90bfa077c129801b1781268e6f28f3d17821b1438d871520c61be449589a303be4a3a7becd6904b6386a79ec29501ba3794362871b0e2a418c37c892b0bfa268c00d8253251d395e2db81ec93d7395c06280bd13d53bae92485ee9caf26d40608ace9bcb155438d8bc89a6b37646af82611c61324e01f81ea97930e1418dc00306352f0683184db0e361b1438a92090df21e2486e40dda0c61c6c3628715066e42040ef860901ba4822596c3211ab5268e83184e109b61b1438d856501a6155c3c89208925f013c18d492b8bfa16cc21481f281bb136c36285550f12037248bcee523391e262aa86911e7a401206ec7890036037246acfa122ad22b693b86b28f131554362906b0d221e2437948a9842e36da431c4fb0bc642dc2b647ef802e059206ec4db085216f4835801501b91fa627d90a48f233b943e380cc8f13136c36990050b6216f600e801f20d511662d981ec8853002c006906a836702f44f641a98352143c0d9440b892a12244d140dd82ba00841c784c2809f0e0c2148313009e13ec06e8a210006116452885430b7a294c1b2840b0a4e14a42a992a90e2a29240e484eb0c6215b44cd81c70fea122c06c87d725824ada205c0dd0626013c510842908b2294400182f50a8613ec20587f70ff21f4c3f386b120a219cc5238505201e4014524839509121864210842b0802100c5259015133602fc50545bd8626013c214845914a213ec17a86b70b7a1fd43fc8fd10fce1c0435991ab20a2193c32886491496291c7278e57092e18aa2dec04f0626116452884290a2f150c262c4fb0ad911662148313009e13ec06e8a2100060bd42aa845906ba0d945218a53208e449c28b85e10ce6102c5238541201e292222cc313009e10a4001855509f60374510887f10f60bd422c8a532416418c52184db141606542a2840b0fee1fe47d087e720ce131222cc4fb0a2e102c2a28a0a881711642b5439b8a8215aa0cbc541091215aa027c16f06fa10a427e800309660c4c17a804f032e04143bd840b115a22a42de8abd0fea1fdc3fc850524361e543f390311f5a2afc77a8187031215548408ac7052a19d417891750b3216fc1cd477b89fa12440388571206645ba0cbc313032e26ca027c16f07060df421484fd000612cc18982f5040619dc81f8829032e102c33987f9028e072c18f81a10fce40c489a91750312175c032877b10c6013c4f486d11e26423c7fa833d0c123c0c26d906b04f2131c2dc82448ef710a417a816f207e1fe481891bb0cee1fd47e88197039620a40a3840b07060df400183130ef61e245d780bf0706034c6b44789834219cc2a99013204e136c26e8bb7038e3fd45dc810123562ec23bdc7f90fce13f48ba85d71dea19cc0b79031031201940c381470fea1e542828fad098e42041d383a5052a0bc40fa81f30489102e0b781970852000c18982f508162ae44ee85bd0a8a19dc41487f70ff219cc0a38fa10fa640c48dd8b930a0a3e342638eeb1729102e0cb842909fa000c18982f5081616f43fa87f70ff23f447d087e72062415c3588ac913d219cc2a2819523762ee48079077178116f627e903f0ada15c44d9854109222afc90d8abc8817065c21484fd06260bd420585bd0d65102e0cb842909fa0c4c20585bd905e400c81f8571092a26ca205c42909fa0bd4358867306260df41c190c302de065c00187e90b7a1fe4818840b205516f627e903f0ada150c563440b881616f44d987f51dd116f617a816f0f3247ec27e903122de1ac42cc86730966102c4d988ad158e3ba403886750bb21fdc55e839b201e2afa205c545207e1fdc7de877b1efa279a0cbc42909fa0374001831305ea065c1be838303922a5c0b785450cee40fc41486730fea1fdc3fc81470fd21e547de87e720622cac359916f00ca102c2de8b210ef71aec37085f78cae38ea2dec5d70626037446988d500060bd4368833b1e260cf41df8713052a1824263906b05e216e48ac440b8a520efc7d643d1808613221dfc5050bed06de0218047098506663398676832f10a427e80dd00060c4c17a8203032e0efc0db916f20621fe481f8198877f05bc4148198836f0414259804f0333072454b404f804e05bc27e855b05ea151433b903f02921fd43fb87f90f2a3f443f391fb0d6616640cc87c9071616f402783d100f61cec39e83bf0e4a1fbc0c9840b0f9e46ac35e86888333145438086510706324a0cbc0dd0626072459640dd8852000c18982f5040606d427d81710332150c06e8197109e15b43fa87f91e861f9c81886b3205606242eb80271592063c0a481b703964a9c082804b00ca24ac49783cb0a0a44ac03d8bc924b61cea0cbc0dd08520c4c0abc84f14a503761898157085206642a1838309f6000c17a856d1fd21fd43fc8a471e861f9c8e286b31486175c1af80dd031e282a06ed1c514861b4438984e71e26141443f887b0dfe03744cd863d011e41ac1d283fa82af10a40cc854302e20e0c27d855b0006)) (q (ReplayFast.packedGroup 6 0x325a635c52d0a5600d49368283014a008412982a1067508de11b8c6a876b01042d883b4a5e7092412085cb03f2165401085a9007a0b8a978c08925df07ec12052ed81064842975c95d12b2213c46d4cc5886e3d4a62ccc59198a12d465752e9859a0cea973c277048d4b960f081df067d320e6418ccc8e0f07543834cdd80b2024263ccc79192e0814107821118e2310c9698cdc98d3095463452e380160352970ccbd190e098c634508d807e423296fc5ad25bb00fc0f752db8cca0a7a96ccc4d25af31a41308c86a5ab066c88052d38b5a08f4965c03903dd08de11b92caa5a301ec941c7410ef949de2c0862899070dbc9414c65a4ee09f261ecad306a62c222e8c5d1040130ee1018c71040a087463c92cb19b930e661e8c3918c6087c61d4c39844a086461c4c3d9906319410d8c3c935f26bc4e2884f13812fc62b2856725a22fc41ab8b36a5a315942b3835306a22d520ffc58503fe0082967c5cb04014b362e585ee98eb1c8437b4c73832a41e2630cc611906318c1038c7298c34b34630821918e94b36106820518c94b2e2e592c980b20802963c2c9067532960558ca4a56f213c54a52ab820e012c03b52a98a42135c16682cf202132962b1856704da09040928ca4a53f04140e552898486489c1425225809a4892941c5650e4149b62b18567014249b293bc5d10c8d49ce21f812f094149b608f8ca4a4b70dbc0e6524980a24892914c05103ed489e2e285630aca17f432352258b8207da905c0510b7e07da904c18f0a8a06aa8edc4f1245147263b3856ea34b159c0e64ca580ae040a635cc6b194a320c10e8c64991f0afc6ef4c6b98d6323c1108c6298d708641138c6aa2b30b7425f82da80c3018402e846a88c30ee423d846092db25bc4b68020a2af19ac1554c1189123042893c47708fa304a608c47f091e3042870c5fd0c493c9e1d5844881f303e479350638aae46927c6c13d01520082775c4f90ae13abe532900f14cd3a1e23f86371d0e1c02744d1c908bd3a1e425884d0fb6400c22f84cb0ad5392e2a28fd70ad939166a18dc304ce38d26fbce891c4e195c7434da78c06364e2d9862899f3178c2f08b78978300fc06a44298bc222e2029c12b0262112a009c71b00261bd421480530d8a1be42aa86730a7a33e41c282f519de2f0267cc71b00261b1437c855500060e12009c0130aae10a4029858b0afa18a2677c8631202229c92b88769783225c46490e11301203e27d880f0ae1200e40a87fa802710a402990630d8a1c6c37b858b0afa1a9c00988030709203e8ed87fa8027004c38d8e6e8f1315542ab880e8e2b048413e44298852077c0f0833703b60074005801320c6138438d86c50aca096c38a8f8d0df11c5600580190aae0352214c1df03b60784009825b0813002c00c80cc80a71c6c5e0840900a61a4c5e440538e361b142048efb0e2a0e1432290630d4e2f040018eeb0b6a165c24f805308521e2467780d31e7933be1c2800305ea3df479e812b014a035401e8cef1bda37147228e511b26341c72584b504120f545bb4cef9bee3a6c7578da70fe212d4677459789ce136c2cb45b58b6216d437a40538e360e1436287150c8a102477d90630d4e2f040018eeb09ce136c029859787f60fd409884a080a71c6c1c284090b2e2f040018cf903923c542f08de500a63c362f18b7680a7178c0294de58bc62ab2029cb7900a628e267cc71b0d8a102477d8715070a3c3429490631782000c21484eb0396071c13a80d31bc933be5c28fe916ed2d5e2f08b56915322a410e8211045233ba454c8a90446082c67c5049a09238ea454c8a919e141266f082611ad110a635290490dea17f421450498b6e0b5434f4f7d9c26376c12a8e329e7b376c6b082611c652f06362871b0aaa41845e04efb8aae188c37c425b9b92382412d8d529bcf139c26d849b07e937967be8de091e70b8c09f82ae8813418c38d86c508111e2638d86c50e2a18f4831878920d523be0e381ca8f131c6c362906309b61e243538715070a000c1378201000a003c786855701aa4a3c0f582d501bb16cc37a4013a0c61a9c38d86c50e2a449c2fe8de70852004c137820121ba0014007862301aa4a3a009d0630e361b1438a91270bfa379c21480dd20c20a5400988ef0026037438d86c5052a449c1c282f503be418c3538de71ed23794830908124161bdc3398efb1e7a438447989009e7b23cc4534efb90ee23ce14485e31bd923be1299049000e005c3498f3c8027418c35391271bce3da46f28295066e37dc2f190630e361b1438a91270bfa379c214801301ba418414a86a70d4a23cc477906b1df61a4c16e82f516ca2da45548b6b146a12240b787349bcf1c6c83b80dc80271c6c3628715224e17f46f280dd20c61a9c18f9157002641246f390770401455e18f871b0d8a1c5489385fd1bca037483082b1052a418c35386930b660b8416e804f002208046f38253228b001c00b815e80230014008815ea24f1c6c36286f90aae418c38a80dd1bca1bd414a90810d264124353907721ba379c6fc85ef0c3a2d942f18dfe9beb13ec24492789bcf37d46f350dd8d4e080431e80129bcb0bb46f250c38036003406a504983be18248248252a16317844b240138026005483544298b6610a40f750a59c5a37541318e90a11f00e4846c5b303dd37d61908df4a0ef) (q (ReplayFast.packedGroup 6 0x13348f453a789d637928e3c4fb05fe1dc2786c5e11e193c6e368836923ce471c19e4d7f9e3614ea684cd511a12041c6bf5295a74e4a545e853a98fce485a3c9c54d0f254e9e15892950d0a30c29d2c6930d1a16522a3c4ff0a8e0e5c25b86ab07b5441627a9104a7471cac3a453a185164c5a8efc5d723bd3c6e3688f33067a105e306841688f311e478d524da49a47129cfc5e122e93dbe1c88f6ea73b1b2c19e824f0c514e6e2f08ba0a7331d1c39e4427891a030430e8426a72f133c3e75395872a10829c9c2551bc14e4617f86b0a71f169c2f6538d8f5e3d3618787e720621e648ba8ef510463e2c17782f30cca04e47a6477f8e0e01343bf4f4d853e3d34383478b8f021e2c14f538b8d261a347f553898e621e120c3c5030f561ebc3ca87e720620bbc77a82bd030d4e1e24d83eea70b023c1fe53838afe164434d53819b9a397415c8d9ea6ff15f42c7869aa6fb16142c786a926314dee2bf85870bd94de62be85850bd94dde2e385eca6eb3f4438251cb808e472a9b9c5790b0217ba9b8c61d0cc54dbe90c835705dd4db61f985f4a6d7010c93f48f391e60b729b4c13f05594d9e2bf858d0c514d9633686a8a6c7187414680c11a994d86365833f067630ec1bf86f8a6bf455c813535b8c06094a215c24924264d6a212c4250a1610aa9aec35106ae2fba8a0c69522814d6e12482410b963c029acc06f0bc620aa5abc5e316ad44de1f59136a6af04fc19d507f89ea41fa9aac5b303e14d4e2bc85890d314d4626b853aa69f15947a380a50a761b3c129534d8b5e16c4264534b89b61c629a4c4f509fe306a1e2c3c507f94d1e33f9334a06711d41cd4fbb82e23eec182903320553c261ab8f08a68b0bd41c24b438bce2d0a03fc2ef05e60a7c2e1807ea42f1dd490b5343860a1f9c3cc8ef505de19cc14a82dea68307d4994533f81560a1207fc0ff00414cf61af8f12a65f2e24189918ea2ef4cbc41b435586aa45da99dc35f1fe94ce630f80c1084d4cde1a18012a66b13ec2b687f90fce4682999c30524e947061fd91c107f14a5e236847107821292870d0e1252e1892997cfd1229d181629d8605265d3cce2b286d11e660cf2998c07107b94cbe3228416a28340442829140a65b175c8c7532b83b60b6a994c50303121acc03293278bae091a260c6fb0a0a1302992c1e705c53eee2a0881c8d5f3eec3574fcf82da428a784c16f030e3c243ad851d1f9d477628691dc9f2719fc30c86dc86930d247c992fca647140c18786b2a6434c8433f867d174d4c865d5868518114c7e7488e15064239aa98ec253263715e40f95319872212b427653178c3a197a98acf690b4e49da989c23b07d60122988cd4f096a34928e6c0ed078a4732987c45903da16dc379530d9c5e38e425a8d909bcb1c8c7e249ff891a122423b89fe8aeb23044628020810317846f2407f8e5e15d2000c07f00020202985c2e305b619ac157530981f63c62473c8e711d20082983c24d01a145ce07a849b22e54c16360863720c90dce145837288df03d4322846ea60718dc23b865ea603157c7e887e50a2a1c0a97fc58703ba077c2c6864704fd4a8e2f185e1147138ae2a281ba9bef38ac6fb52998a9a4a8a7dfc19b1f7d48de0559298a2c705bc91b504f89f2458a7c3c4f9209d20ae2818f868d0f1a1c41541ff83ba07fa893c47f224d024601b8090a08f14fc8234c8f8586323a948c255252145d62819174a2df140c8b744158b8a3da207cc41501f12f060528bc0873b00bc1ce528d85b24a3285dc50521754bf636083490e054bee3659060a5f30a8c80d4fa989ea3ea297bc15524794bd62b4848f0ff620543314f6b89563daa7dcc47b0772117a233c53b015a119a168c2d105c53ea67d4851d1f714bce0d085670d96155c29d446188061182944c3630025470e1c783910b0a15f428291c2a4f739e415b8eb4a4db186c30e8972925349b4490867d125149ce2c2857d0bdd49b6342867f130548d693d883ea3870fd41fb808f0bdd422633e8edc9def12d44494df5a22a1b72645c5e1111522a62a08df48fe322a464587f11b7a086c67f4d97865e14ea69dc6cb0df132962a084750806470c8ed4c979a82356412c8d3a991722a46838dc5041237b263cc53f0ece476a638c1531b2d31ae06281a890470c3c81546e389ee208a36ec6dd0a1a1b8a634c61b0cbd318e91a856e98c3143428e87789873140c84491748efb140c0b79175060a20943ca82f08a430b8c2d782d185b619ac34c423798724694296852b0a42135c96c92e118863dfc61d838506760a8c11b857d071e1df416886eb09861a623bec237071e003497092d918863dfc295852d234a30ec19d82a11872148426b82e3200a057a11bcc4325b2029497082371872469461d8ca5251209bc0fc8f7f0a5614b419d82a30542180c0ef8c6b25e508de8d292d925c2310c61d8c39070a029411b82b118c21df431586eb18d11df663192e125b2158c20c843f088a32cc64585a50066074c3be87c11dee0e6423e8b8298d33e241714c61a5c2310c30192d90ac615946308cc1244e191c65b85770cb618a421f8cb298c34b8496c85630ca649cc6594c43990e31a463f4c3b86b63dfa61ccccd0706469211bd1a5046e31841c18c79046f30ec11b91a5070630e261dc23718e2310c10d8c96846f469411b83831876) (ReplayFast.packedGroup 6 0x536617e902284bb097470d50efa1de523c3fa5221a4421c62814c30f2051535e27e9162a9ab029492552cd88ea0e6c8eb87f49cdb0d6c1294d99a69a132480884450a0a46ca20dc41b07aa0e622e9c5ad2599017e2e9820100be13b215cc2b91b0e377c15e8dc885730ae46cc82bb1b590ae616282b91cd9534e333866d05c13ff600381ee9ddb0db432281011dd9399617e90529b4b0bf47fe4d9d86ca004a3dfc6650f7d0afe6ce82bf057239926cecda505663672a68cde11b5e0ae473754cf9a320f5c75054cd87860feaa65c13d034d532631b81e2a98f14fc2a0854515ed53168578b1c915b13ec45652098a8a4824a61cfa10fee15ba9d7c67f275d4f9e27d93e6a98313ec8b054bf8b7a046a8a1c36b03423fd478984eb228552f678f9116a3a313ec2f091d10ad1393e01c81f18b5a07c20b2c4b10956059246ac8d51ca6193c72748d58ca61944767454d8a9a02fc46a926aa977012c012810700f552e62cd87071c8b0e643dd87808fc742fc0aa87e30ede06a2698ce451a6152de1b581a11aff1b442b28d7e88cf119c910533fa67e094aa5ac50109a205fc1ef403b8a0a00eaa59c60b04a552c67368ddf056639f2a57d4ad1fa64bf2a56c4fb0ae1078e3eb8fd103c552ae30185ff067952a66e08dcf042236e2722d4a91c8a09846b154a984ce098c6a14d319bba34c47224819829a1582265c541091615ba22fc81110321f5c801856f0ae2142c265845ea3af15742a091d6a94f04f40ae492f925e0c620f1d19503c552963fa8fd125fa1fe40b7834d1e99528e1eb8398a9430554693549f82da18d27efd1c51fbe145a7f1c3431fc552762a2856ca937051ca4cc18107b943be0cd86c121de15c2a4bc5430add52563fb8fbd2893150ca22431b86360c628e6c08f23994d2627894488a2313ec9a444058a2210127d6c3051f591e462558790a343140c8d0521b860a486a9edd3db089546e68dc8716a9270b3c33586a0a36b0edc8da8470a923150ca25548f9fa20d52a46c6410d964e2c15193fea91705c478354898c8a521e1b491e698d311fc6345485893a1132a41c63128a952062db86a0a8ff179497a4d3184ca34c281ad0351dd151f602181f2a8f74a349b586faa8f316bc3505477a8e638ea9dfd28b277e07caa3ac393071e1142826c6b70dc135e682681889a47348c0898d78a8e7098c6f05471896212bc155546f8c8a51523b8c4fd05fa1dc2059c24d016551b678b8ba497eb123c5fa532586264c92a35c4950c7d318627e816d06ae06ec630850f1e0d47668ec884ca8d313f49d85467860a0bec522446f893611baa14c4fb2851519617f834b06f1518e187837aa8c30c3c7f4545f88fe2f0aa2ec413016548c62569230a8b712542b85375a6ea1fd2a2cceb51c32096471c5457895e1a7a995c1e12655515607a945389325146207846ca89f3bd48f08a44a89b1a148f0544b9e3a1b82a24c53f096d511e25884af055d511635d94438c361b82a20c61b1d6d416e184905aa87f14141fa50918ac64242a1ec3ad098550ee20789a4a87332348078147257503fe8e28b6e81f703ec07f54378006463aa1ad00f14ed4d069a082f0a6e30a349b85433a2ea50c6001932ca85f0c444315317851a4c5aa16d175060a4cb2a15c40f092e478aa14c30b21a54fee2f193faa7cf15149f3856aa84f178497a51ef8a8a47bc9044bf588fe2fd20b3c1671ddd50962e385eea3e315148f8542389f638aa8c9cf6323260082a10c63715bd507e33988a8a83b053c25d50e382da0c2c871541b8a8a439aa0cc00b003a05723b0c5030622178c3b0905ca82f41bc80d5415a1ce28daa09cee501a950460a38820a81f1f9c9cf540da2661fe28ccc557093a023c807839f0d160fe42f491992425502e80884c90a0a3d4a5f9c48f09122fca9fdc28926e13f0e7e193fb06e9502609f940780860592a02c39712e1500e7ab81f686ef0a2c1bb5401891e15c287fc5e121fd151e0a38ffa890b12142a351eda3da1eca85bd0b70fe54ffe77e86faa7fb0a2c71d53fb8f5a3e8486253f99fae15c29fbc20f244911be1e0846ea7eb07840ef8336a7e71a5480750938d2a424a8a0c55522814fc61458631262d4fbe1ed8e8b9d1641429f6c0b524114fae0778f62a7d34ec49f3c7f71f42444a9f2c05d04014f8e2d885af20094f8633f91e0a7bf00f40af53dda22e3fe486953db8b62189a9ecc503060a1f129ebc4010f851dae9eb93c30ed647729ebc55127ad0b5e64682d7201d4f5e30f93c3210e1b827b3c4991ecd4f5622e87c8a7a719cc263477986a21de29e8c5810c4d305e247847f182d4f369e6882ea79f186c75a53cda006145a9e5c58d0c4d325e3088c9704be099470053c98cfa442a9e3c49d073e112a3bcc5430ef146f68ba86750cf646f202bc0570041437e86f81aea3ab475422553c5a1be4f0e2a780c5035d4f0634b93bf875613229dec68f0ce142d685a8a82a77702f40d753b985160dea024c61b0db900ee1d3803b0f8e06dc024507f8a9241fa9dbc39f0a0a3dbc04283f6a76b13fc2f083b9094e1f127cbc2ff1f2d183e208824f0c1d19a634e85350a4e19a41d585af08914ece35a8fa6a763150c2b64e89877211ec74453af8a8649e627d9278a75b13343584c69851631a27a5c4c31e9640427d8c54d1f614eae06c8282a3d3))))) (q (q (q (ReplayFast.packedGroup 6 0x120c2a2856b0ff240c43f38105071e0e4433b91bb227645d4339894d12aa175c8ad943e92f7033422549798a8a22da4bbd2610ff11d9e0ca85451f6a02f43b3486d88f621b24b5d1c51149254650094b09273476482b491985ee409247dc47523ae1fd4a4b48e1852e0d1472f48bd8a065464a6f488f8d9625821a7c88f11f625444bc84fd123225f41a78fdd12f50d3e48c897d111e23ec4a8897909fa22f481f834f0fea1fe44708fd1206225ac49c86cb12c215544bb814f1b4925ae47d92fd12a124664bc888f12d622f40b7891892d7223c4bc84fd11f625444bd93b10fee3ef47d09059061e22f484f89771cca24e436889610aa61e4c4b54e65911e25e427e88fb12a225ec9d888010f6a399282cc8fb0399246644788fb12a20c3c1c792550c6a20a44bb8919028e15548a44fdd869a3f724b0c567034248c247dc8fb12f6258448c90590aaa25e445e816712ed4166447896112f224641c7800d003e22f40ae85452a7a4cd482c897692c325844bb888f02de0c144bc925511792586447816f060a23ec4bd838f0aaa1a5426488bd028e553a47dc88f060a55543fc90310fce25e427d955112ee554c339867f1232223caab850512c243ec8ba88fb0bae4e5aaabc38f111e131c0a3816f2055555645e87f312f1554e4bc84fb0d61554645e897909f652749e3d3c70ff1553e4148978a0eb151483a4e4f847a393a295c5310a5613b2186c4f906195536a5f856aaa971b2caa547d5831a1f52854c503061642a2aa5d0810df155262aa9004aa8f04bc069514ba07e05348a554938b6e524a8b6c2710709103624a91c887770ee41dd840c89e713cc8b65545a006525aaa1c6c10e063f4e7e984c49a5f34dc6a082071a5d037616a80dd03dd433686c90cc9b7733cc1078dbaa9b7178ca6d5541a00640faa6dc47f1159457e31b915ea71b11fc31b94da9e9b1ebc17f8f4c86930c140b7834d06924e32a9fc3fd07f20e8c7b75197877211f431b9196aa7b05342a59146aa77081c71455318a6e11229d3c36b03424e9c81e513982de45d489c916ea9c3538440044cbaa62132a78fc0bf09963c7c0d4553985fe1aca9cbc04f231d4c1631b93050e01147e28f9298a60b4c149cb8846aa6f1b04a73538da71a0de280ec03d203a057aa9ac30f213d06de0db928aaa67063c37152bf89624afaa98cf1f25493f1e7e382828fd30be43f44f5f8d8e3d7c7bd552f8d0a0b1e17d82c6aa5b0bf40b7952ba1963fe482e54a38056528a98cc015003e05e498c55299be608746f45527893a113a868c4fd02de43423bbc7772389549600d801f034e48c2a91c5830be5548672b83d103d53f961a28fe4a153063c0b690a8a26f10e489b4433808210ca20dc5ab236501f60c0802700f901e6025802b0b3e0f5420d810f00f1547e2bd8ee29edb00c47b6551d8aa60f4296dc13925b51a862c486a0aa373d5c38346fd896a00c409c8665057a1bf29c6c18727193d360c38f4caa331ebc8188da4830f05bc0c3551781ee0ffa7d2c6b51f4954567a484c69e5f3cbc9c84fad82de3eb28e4c545032a02f48e4406780d6019aa89c30f06910f4602383d0aa234544276533988064ce2a6dd4db23b546568ca8fb88973053c25c434f869e4352a87c5451ff54dd69ba903eaa1b1ca43a780e2a9db0c3ca764793a78614743c953478aa24d1aa0ec1a10a754ad62a5941c90470c3c9d68822a3734ad48dc54b58d161b2c771833a88f30d748c341ab8a96053c0d543dd827e0cda0c2c54f017e11e20c1c3dd028e060c0c286ab2969542e84d9010aa13155429d41b1a10e06c2039c28700e5541e1188280a78f1f9c93753b7a68a14dc294849d191a4f1c09e94a701924edc84d53458a6e14a424e83a30196112a880c3a301160fda869c18f2202434c1a19344a84b16b4a125505859a4002a51c59b2945540e0d086d106d60cf2a80c553073e1122a7fc36d02021c6429a853908e213a40e354fda8e214ea3dbc7b70ad9451e342830b228d53ee7a49004a9f33d1c30180d704a553de124824703ca07e48c951198bc64462a76cfd7207d47a627e903f0ff240c48b1515b8942403c251508383c2077c1a047a38d7619fc18482970f46143c8419085106e13348ad47a3864a1e5c8f487a2a7a30a2c144828d13a1390602e827e9c7f19fc3428b4c9c7b38f472086491c7d01e63d4874300f14a4e2bb93d0a5234d4c8b4527d8e1e0a1288ad115134d18162b2870b0c09445633e927c9de344547788ea30c923a9288acea71d5a19547594dbf9b7e4a4c9488e029b7f370c6ee82591b7d41fe33e9129222a41faa21c0d30aae3b92a19c009055d447675d86ab1d61372621f80d293e327c46cf4a0194020adc1608dc89403373415d8e5c93e3447473e49e386be004a4eac35b20ed26fe2a89442934f28044ea89a7060a05bc41489be93ab269c182850329da27c44df814d13c6280433b903f0a8a218c33987f913aa1f9ca194f1d9cda0cfa30fc0c50c3e358a1cdcf1d073553d62a2921c86731aec19c54ed85fe2804a7684fb29e715b4a78c80129df1ed49dc54ed940215144df54eb89f63f72a74c7f51fa23f32a73c2ff2045539640087b528c70a2ca314fc38d6e5362183c307029a0d347e154e3906253863da94df85fe414aa6ec54309fa47b473254db83c61fd28aac16f22a9) (ReplayFast.packedGroup 6 0x235c29e858b0b0a191c2c7857d0d321c7c77088231fa6462c382834d12b523a64b9888d23f225ba46bc8d7274d20ee77a883b22a9238e275903c91af1b444b08393095a4bcc2aa88d7117625bc3f987f9206244ec44648d78da225842aa836b034213ec1a7847520661fe43fd9031102a235c910863111c623a489d93a1116d23a69d0895491c74e8444448d7869e13ec81987f920621fd43eb84750da225842aa80d908c24b04318901709b6235c46ec963117244ec44548d7871e0e440e88129024a0fda39ac8e502fa235c1a7847f10ea23a439a88dd114a3ed43fa87d71fa207348cb89e311d51cd6474834f11ca11fc43a88a511f60c140b7873511c523a643a834f11ca11fc27d838f11d2150c2b587f50ff23f443f391ab11d6159482191751dea4e7c47185d70ce623746bd900f0b2d35ee43a801f072200540bc8f6b273e23723afc2fd0ebe3692694c14f21a533c6113822119e1335e44684611115325e155833a99070e3c2a990051f4a258263dc14f1165305e31b91948bcb179486d4a0189ba0d1a4bdcfd50fed25b625a8da886471284694430d851a350a0bfc1471e3d05f6191834f02fe13ec0be847f061a23342a1896c92d73bd4439430d88fe0c343fa94ac861b3d0c7e888f911a236744b5417d869e0c7c191817f09f606542a2847f0ad61fd43fb8f431fa23e8447c817d12f642544bd8545071e1ff40d6830d028e155448a84c90d2a24c24bdd28911411ff62a290aa861b262c6ce906682fb0d3c0bf83230a8a13ec23f856b0fee3ef418687fd253205f444647fd861a151427d847f0ad61fdc7d08195278625ca186c54509f611fc2b587f71f4206544bd889d035a151427d847f0ad61fe43e587fd12ce178418681811fd125ee2a284fb12db15ac4afc7f71f7a511248ac565122923e6360919e8a3f13eca7a4511828e19cc28844538cfa26020bfc8c90b160c8c18f834f001a007c2c2889708a623e432389910d8218dc8cf884902fe23ec0af8981029e36aa0bfc7cb0fce140c1a7855d26f242c4834896519b2436c35983b902fe1f22229c34f0646147c44b88c9071e0e4c4c786bb18e626042a9895f08a620fc3b6926b222e02d40a38f9d0895114e46485510d761b7c229867322b5257e4c7838f0726162c2be895f0c4e11224afc551093a42c4097838f0726114430886e1226620f228fc897119206542c5831f0afa25c420184770a9e257c4c888f9131e189430c8cb90a3d257e2ae86c1260923e646485651b3a004c36288e5068654941828555256626023fec147029e32344c1417d8a8a1fdc7d090951f7a1fd427d831f0aba0e3c2c5801b12e61aec88593c924d6445c33986e112de02d40a384c70a0a257c1dc87fd11f2013c1298265192e097c63d817d0fc924566ce8a0091f714141a3c555071e003400f8347098522f62f085e311ed21ae449867d1139208e4c5867d13250c8e435834f064611fc27d82ff068a4fe2191c86b06460e3c41189810a0a225c45e94df028e1ebc90684c690472324a96889686f73cbc1bd4547a47e432a288c551222e116e3b788411fcd0d1e7329004864721ac2a38323068e42c444b830f22061ebc9dc4347869e13ec23f85710fee3e841a3814708b6543c439445b861e3fa4a8788b8868f1fe42aa838f099219cc34a845b061e402c3fc90310fce208c1a388b888b715541c784c90d2a222c43f830920150d1e0a6891486470c8c838849f10d614449bc834712ca0bfc1a28e4b11710d1e1c785e11d860d1c47d845b032d23ee006801f003600544b691db08b71fe43f382ff1f0d0d1ea02898086474de41a7858b0b0a0c8c4b185e1068e191c3908cd713150d1e43585470aae0c8c4c08c17068e159c4b185e1071e00341c9801f0036005436292310aea06343f985450fee3e840d78f9f23590d1e4c0831f11c60d1c877898b0aca2802191c86b069e0c8c4b2847f29c2476a191c4a710d6151c2889379069e23ec464853f08f615ac3fa87fb102a320c4bd85671fa24bf41a78557063e15741c783930b16163c00f801b0bc23e7c22884490246234412986c5051648c472f8e051af60abc0c6845b1c3e0c8c3e14f9f8c220a2c97a497b8aae0e3c00683930036128c4bd4c8390d6151c1a788c908f614442b587f51fa24bf42ab831f072612b400f801b11a2069c6418f9e91f723ec4354cd78c6e3b6a47dc8f50a2241a4858854b069e0ee4a6f87ad0f5e3e843f387cb1ff60f6c25a93908a8f163c2be886b0e46151c34c937911f642c44c79089130123ee391937911f6259c2f08eb091f70d3c43587230a8e11fc288854329c215aa2a3d379071e409447d855319ae151c8588eb08a8f15443f9910b0fee19cc7d085470991335e82c889c91f706549bc834f093e41c466b8ecf216217844b3895f0d7623ea812d02510e54166187898f1fd2259a48ac30f124a3fa448a5025861e23247f488b89fbb05bc9ec4e658d2a057228fc6bb0aba100c28f4e5f88fa41ea500c6c52a4925f670d8e3b04b23ada47ad4e10fe5114e2a886bb071e0e4c89486e10cfa1844229898090d7256443588f5283622da435c86b111125e605a926a90d70c14435834f12b211fc4bc88ac90d725f4435834f071e0e442eb85e1129a023c4ac83fb08fe14144aa816f060a1cd445b497d911222dc4ac84fb069e)) (q (ReplayFast.packedGroup 6 0x1f220bec17d02ff213c468417d89f652743fc9031109e44ec4c5416b82fa05ac034894b109e250a0b5c17d069e01a40b5817f128622cc0c7847f09f61c6c4a485430ad61fdc7948fa10aca06d4440907d127e0b4435a95250aa64f0c49b42d188fe13ec4a485430ad61fdc4598fbd137d05fe0be806912663e64459416b82fa250c0be816b126601a480c88b282d705f4459806902d6051c0be834f128611fc9f3416b82fa01a40da834f128611fc0b5817f191a24fc45988810396053c24e8db282ff05f44a184fb116652743fc90310fce1fd41a7855d126a4de42f08cdb227222020b5c4fb116652743fc90310fea3f443eb8f4302fe4a240b5894b182e24d20bfc9370b1615f44a486250c323ada0b5c881116623ec694893e80d305f40b58069128505ae034873502d6232444b89751302053c1c984ad25e625c428191550eba3e84635416b80d2225c0b7898f119205ac850892482d71cd4034816b039221c444b83051192003400d885500d21cd40b581c9056221c41c1804f1c760a1c483416b912e263c4ac8fc3274e2642049c7d91092465a034c73500d205f40b58093110224d43bd81c910cd024e0b581c9012611d400a835d034216142ef846120ee08042f94093869e05ac0e482d108ea05fc2ef84a301250b46240886c81270e0c006801f02be19cc16f850706ba13ec2b3855d0ae21fd43fc8fd1206223741dc80930d6a1b44365937d10460cd40e1903b0e01024e00680150392024c6888383003e057c1ae81a1003616142be833d019a0b443ce8f3503dd1e761c78585002a0804136918702d208c43f28ccf07ae33422efc4750f3a177a168c2d11a621bac171417f86ba06842c7801f02fe11d449485df241e24844629347130511d64ba81c906ba06841c7800d0036033423a918709ba1edc42e8d3110ee149c84092e9059e131a43bd00505b2130a42ec58b0afa189a23ac975001a07241ae81a10036033423a838f10ba3eac19b863f251d21761c7800d0b1e007c9bf82ab02ba0d0429384c88c7f0b3416784c888eb25d40e4816b001a163c00f857d04da11d41c185f3009e0c4c9bf82ab03e64a022f9c00d002a024c2c2857d0be607bc3f888f710ee1dec42e447581b225d40e4835d02d60e1423a89610da21c7230ad37f02ba132223ac00d0036033400a809309f60d3c2c5857d0a7a154c2b6862d0fea1fe43eb87e71a6207bc12385d722ea335a0b5c1c902d5049e1c7839107ea049c1fd44618b1e007c494817f8d96325a0b5c17f0c2a19cc27d834f071e05ac282900f098e40140a3853d08ea15ac3fc903108c111d6240847510dd05ae1a7847f02d605fc30a800d003e006c00a888d0aea13ec42d85710ff240c41c78393095a14fc33e88cd060a18fc8aa92f3114e12d400184a11d0522360bf903f0ff240c4446913b134d223681f87f920621514006801b22760c1431f8901000621560668323817a35520bfc61502d60d3c0068393095a007c00d8859090205fc449867d23b622743fb92f30fa62234067815f10e6061405f84b5064505fe339838f0a0a403c263887302fe223230ac16b09f60d3c30a850510aa21cc2a281c910b212042b887f70fa63ef44ba889d2672320c44648558a0a13ec1c7895d10aa130a4aec1472665215629e92048f6f0e3c006801f02ba4dfc26346158c2a1e7690787058cee231230ac16b0bbf0e4c25685df25e6163c2be869910e6003400d81c910b2033405e8d668bbf13ec1a7888d080640cc3fb81c910b221cc3e98545084d176e0a790a682d705f4440816b127e31ec0be893f1dde1fe4818888108c313ec8aa416b910213ec1c78505116640fc3fc87e7206220ea034c73509f605f41a7838f07221c144998881061e01a40b5806508c215b43fc85db127e14141fd85d72205176e382817d110213ec230856d0ff240c489d88b288c31514459416b91660c3c27d838f0a8a1fcc3db87f9028e053c3f39031127e3e2c28293d3275901a649a89331102259c23d8eeb0ff21f9c27d93911166151423d88811dd61fdc79484fb12ba0f5c25c893f0ff240c41c7867300d201b6264814722a901a62a2847b1dd61fdc79484fb07ae12e449f806900da177c2ed87f920621f9c7de87d30fea1f5c1878855070e15542a98949126e416c33a8fb108061184211879d0c2a02640b5913c92cf11eca068eea92bb11ec4bb8eea91af0bfc9dc470591ae1c144b3895d111225d44ad81a109f60e3c45b903f29d61fe41a187e7206240f426e883a92cf235c38281a112ce23443f988010f6a22841878375068625bc26e903c92df23443f988a10ff240c43f384fb071e20ea4b3c70512ea235c4b3850512de1fd428b87f3119925be7e8856726fa05a47e688cd113a1fcc31a94a492cf1c144ba896f12ce3f0c44549758aaa223a4b7c34f08f63bac3fa83b909f606841b3903d02d20d34980470592de1c144b086b5111e539c4aa922f12b525be38289610d6a223c46b899310463e9a4b1c1a106ce40f2382c8d709f60d3c3828963131625d481987f92062234489d88a092c71c141a784fb001a007c00d801512c625bc45d8575206625ce3fc87e7289a5294439496f9ffe258e27d894f116e255481987f9206244ec44447058e0a0e4c25692f311ae0d3c31b895d1316264c468953511411c161c984ad25e6) (q (ReplayFast.packedGroup 6 0x327c65d8cbf196a0b2416a85f90b82333c64d8cc3195a19942ce84b507121fac3e0839c98db423c61f47258e4a31da3dccc6f0c9a31b2392c7250f72172c633821d19691ee6392820304020164633821b187d1c961018c8f259230fc668825718fa323c64b8c57044a08a401680b51976330c64f8cb5059209b46678c9b18a632b40ec81390132012c1c484b50e4a1ee41ce4cd185aa30fc1128c9e999f14bc255852323961d641f5844e992f077c25784ad0c0616cc2ca4c8f8b96323c1148cb4991f30fc2bb82032595322e108920a98f731ec6354c83840a319a63dc25718fa09cc63d496780f6259c6564c7b98f60b2412b8c7d04de326c65482ed18ed31ee64f825718fa09bc12b8c7d04e631dc1748ca898d709846334c698bfa316e2d786eb0c4d304e65d865719692a066588659197527c61678cc2838b07140e649838d56316a4bbc2e718ed07c611d81f092df12ac26f84d507f60ff421c91ca92d712ac258940692cf0f2c3ac4163895612c41698162929717144a549658b560fda4aec3d711b9252e25784ad0b4e481a4a4c04b021a01ea4a1c43f2a8d015e01a84ad0962028402b493f895612c40af4937895612c49ef493598ae060461f493389aa4d42498ce351a86097c70149299252123424489f6925327d424a8c12922b1f9c87d42c193e2323c6c382c11b590cc61988d96920f04fc0af4901a622351a47bd4910ae123a60d0920082370a3408d48dd805652e22a6c48b0a9922fe01292aa8bb713c42ed48bd8a064552446c9e312291bf62d086fc897313dc25c488b857a4b6a43fc5fd2011105e27b92b4880b16847b640b18162105a03fc4d100fd0e361c6840490db05bc9a1486ba722513a260c5550981061e17d818690cf08fc989485d8aa64efa42ac48d262d214e246937090a305c49b7483b834a3cca411c3611e1d206627c94008fb3493c8e247b7806a47aa3cec04305a607aa1d8c041076a111445f83b08f2f154ca1e4215842a1e5c7858227044a33fa3cbc21519f637a41148df2842b08543cb820f042234323cbc2151a06085c7144215841a08541098d06843308643cb94a9041a08546e242198f3a54a410c82211bd91e766dc8db7044e36f23cbc205041654ea350c5790d411cd60f681eb0af2001c1294705942629648768a808be743b44d644a9889e128c1d1845088a703c41424387969619f45a8434f8af6448a0bec64529fd05ae1b68645020246e4a7f87092441049e273914c81c3117c634406d852e0d440cd817105f22064286879680d301a4230806900da05f42c7857d01c21a641f8834f024e21ac1ef87f3070e1fe40019031060a463c7f4816b11b90f7e229898e870f15143f987f9206244ec8738900824f162c2c7857d0d32189c09393cf1139049ea998126869f0fc4494834f070e26044c189210a8a452a1c3c5db21c624921a7c8971126059c43f416b82fa01b42c580e124e6000c03481b50396023c006801f02be15f40c7834f0c4e0f7c0b58387025e21ac2548981130611fc30d8ea4895344ec7fc81aa870f15f42c58627071e0e1c24e926d1ab233a46958d6b03023bda1c3c57d0b16189c1c7844d24da0e1c23b8d6e87bf0e3c05a80c5290a0e1e474897082d70fc40b58897112611fc63c416b824e3c942ed898e824f1c144c040e180d206d40e5806d02d600342c2857d002a17cc1af873501c24cec99e907721ba17bc1c282f5024e1e7404a8e531bfe347410789071fd223da093c38f238612742cb40e182d617cc1af85650b1605f403481b50b0a15f407085ed24e614148e18129093a04bc31293190e1e0a141188d3081c305ac2f9835f0aca01a40da838f0722161400a80e10a0a049c1fd808f040249f498c40e1869e01a403687350f3a04142ae80e1112e25943db850302da0ee43e283831945038623f87f30ff21f2c3fa854509f615741c388ad02e20c1418194c11116214407080df07720f6c1ef87e5005601dc2548f208f6f0c1444b479d856242c445e8c8b09f615142b6804f0cee0c14339918e8e6b05ac2f9835f02fa0e3c006801f0afa4dfc0ae87b70992136c2828553267643849bc849f20e249b47688ecb07061aac6fb45f38b1605f41c7800d003e16142be871d0c8e17cc9bf815d0f6e1324282855326f2127c83886251d9e3b4c3248ed48be71cd42c585850c8e05f438e85f28e6b0d6c0b545f3801a162c2c2857d002a41dc10082850c4e07bc0908d308bbf473c049406d919221cc1a7806d02fa01a445d85df117213ec46690330ff240c43f387f71f7a186436e838f0cfa2314282883a8bbf05b427d88cd20661fe481887e70fee1f4c3fa8853070e413c9318305237a3bd2036c17d119a232428b87f9206221cc27d838f0bbe19cc33e88c50aa601b22efc17d119a232428b87f90fce25aa23ac6371e0905f60be806908c306d40e6417d80d21184427806908c205f40b589e311a21514450816d06b618d41c2893105ea0c4c97d8cee823702f408d446182fa162c2c2816b13c6191c4c8834f0c6e3ae20bec3810706162c2c2816b13c6191c034834f02fa264431b889706ae0c14740417d8b1616140b589e30c8e01a41a7817d109e2282168c5e3051219820bec4fb13c605b40be88fb05a252743fc87e7109e4e7c4b442d1a6f2157421488d1117218dc1dc809319b2) (ReplayFast.packedGroup 6 0xd8c0ef857f03c21b34362814d0d3619fc4f843e987d2141a637ca4f18e62f2a636c14713be123ca4c8fe8964b06542a886b50a4e2ca42818c7307363e9c28b8b27164a19cc3fb87f9201e3e843e59031164606b4635c48f29363fa260ed27b1cd52f765dd9079149125964b285f493473a5c4d18e6e96ef07740ef827e950f3f0494e8a2e8c2b007c006838f0c2927c66d88d8f0642366a4b3c0052351251e52793c914991abe35791288f4b12543d248339ba60ad46e5439b89120e6c94c47a58aa215bc3d287f68ef349a44d347698f4a4b12392c155029a29aa36fc00723050b1e163834b8d8a1c8a163c6c5026e01b40c1834b0d6a0b1c3b484ef0a0a1c943bc8a4517521b7c5d0855b0fea1fe466387e7206244e23bcc14d213229b2392c34b00da04dc0c181950aa21c923b4c6b50d8a0d2c036813703060b1c0ca85510d9a149c7a581470e4b06b47d087f70dbe04dc0368551030606540d6876920620d2c33f910b117a29b2163d321058e442c5d442c7858e4264603445b88b606b236fc5171751060e036834b0da21ad40c18b9121322f6a0c1c6d10e4a01b45cd84fb026e149c521903f0fee1fe479487e70f9640c483e8b9903062c8436f850517260724247917d13b91b7e2938fac83071b44392813700da2e6c521818f207e1fdc794907d17321fe481887cb1f7a3e8427d85510d6a149c0d687a50dbe14145c98fe9091e06040c1472580da04dc39285510da21ad433f86df107a1f9c8d08a5e826f01b4368813715722b543bbc4fb0cfe4f348f0475da89615aa09bc13700da282c94e8a18826f1d7409b8ac48ebb01b4281867f27c2209c7de804889ef054c570413780da0d2c368813715964a7455d413780da1d743688ab909ee150c293816f060a1d9c54b81c90a2e26cc3fc81371f5a141455e476783361de23aec06d0e4b19fc9d9466589ba1b4a27bc06d0d9a1b1436881610d3a0aa418d84f70cfe0c2c2628e63052e2b4a27bc06d0d6a2b0c182867d1065131618581530d0a368a036c7670d8a1b440368ad7052e286c17c86cd05520d2c5728527161613dc332929b154607242628495138519962828fe915e113de50d82f902c20c6c6388b06898b140c91d8571160e3eb43fc44818b5616a4802406d80da1314240876705f21b143688545029a40fc41487f702da3e8484a8b3680db13143b384810d8a1b440368bec898b12043b3834b098a1b143688bdd0d9a0aa417c8664898b1d9c24091e9098a04143bb44c58d8a1d9c8f486d117da13dc6188195029a280c45e91890eba30747d0921b254a30a2240c76706961b145378a8f0a8a12043fb86c5098a2a3a240c6c50da229843928a312a5e2a2c17d8a8f09f615140ca85391f4207240b589ab150e4a9424081ad14fe15ac0a38c8d0ff2402c53b47258d8a1b4453086b506a21c947ed47778d8a1dda036c06d16a120e6a809169201d1ee6185902a89ef13dc92c47778392280a3b3c6c5158e1ddc59587b90d8a279c29c8a5117a21b445ce816b178e12043b347b98d8a0d2c5d5877703922caa3bbc6c50da22e74563851f17a11a1e27e82fd068a392a1a5c6c506961a1c5e886c50d0e0d2c56386d111ea2e72386c36d068a3a5a1a5c2ff0da21a1c29386b50a720d2c38687771416293c0ca8e4b20a63f6427787ad0f4a29323bbc6d10d0e149c35a853906961c341b794dd02de3e545628b292a5606541b6903d1796414c26e87a50f591c3655c8a4329da2e6a1a5c36f06860d2c1a28ab91642290c5cd855105fa05bc81e903f24aa13740ba87f7173220e4369468786de1a1c18483190e1906c62a88195036244a2343c3430da21b341548fe50d0e251c1a586d10d9a0aa41a186c506de149c3bb89671e061b4c7a5831905ee39740ec8147097e1ee41c48e7292cf1ddc1a181c306de14e481e477786961b443bb86b521322cd2343c7770da21ad44b386871f522b524b3c6d10d6a259a4a3c5390da20dbc3bb834b128d259e84c8be6928f13741a1903d1446498c59a47a58aa21ad42938fa11f7a06b487e86de8eef1e9436886c50eee0d2c1a28b368eef1ddc3d289471dfe1b1436886b51f7e2fb24a3c6c51dfe2d42332c3190cc91c36738870d1cfd1e6e2d9879a928b4f6c31547a586da1b4436682a91fca0dbc29c903d0eee1b143688a61029a251c4a286cd055206d40ba81c30f4a1ee617b8d811cba367c14c815d004600f401b8d551a160264083804b2a191e961b783188eef1b4436286cd15ae0aa41a282971cce1ddc1b68aa28eef1b143688ad7052e0d1435a819b064a1c963bb87a48ccb0a5c72e45c18b82193432c8cd48b83337c3298cd28a430b8c3758520841b0834635439d80a24e22106c39d041a31ec12b8c7d0a6614c425584df09c213542e085f91e92315c65a85b3192e32b40f785d5000e00e49ad8c3f299a09ac1eb833b16ee12d44f845c18b820e7460945f984ca32ea2e0c1e7073a31ec12b8c7d095e12ac26f84e1192e175411685c10d321bac66445c1873a32d464f86ab19850e761ce8c7b197616763268cbe873b332412b8c7d1b4e10649218c970b964b4c1068c7b09561bac63b8c3f18ae32fc6618113004a4fdc02687810f0a1eec3a08f5912cd08361018725041e08346368c830e490836392820518f61ee43928211041a075463d80b518ae)))) (q (q (ReplayFast.packedGroup 6 0x9846b347c789561f1ca094c7198e23762669c5d104f933462bd9522999f49fc94586f4994742341898150991f001400780d49907349467281811a8131fe365833e98f738ec482c9051c3531ce2e593e498e3384412a8e3098df386c9c98e3a88d30e441c9846900d1313611d92de983b38846aa82651cf13056151831a97bb0a847ae4bc9814a3dfc59ad4b30df12c969ae8b3506a62d4a543c131048d292e4278a069117029444549f1814a094a4bcc6c70b29251e6e68e0b04aa3882363c5550d8e1a2c37b4931a03e3662005c00b003a057c995401980324b8a490ce391ace095c70c49139226388248ec5cb0509244e6c882b51c39241612b8d689207321c63f8257189923c649888f11206095c6b149039c2a23c613282591a7923b600b800901a923a6255950891c318c431b94551789222e01a80d490fb048c6e441b78aaa40dc0db954890f31554264486d836e40123ecc5450fb120ce00481431ef10afe15f88331b15201600b800901991fbe2aa803a8fb349940d747a5800e1fba3d0c03702b91dfe1328c808ee7023c0e547698af215ec89682528e9b16dc90a473784624112397c03903d51cb602782488e4f04640868d228e130b5472b470786be17bc3c186a723cd1b8e32086a7290d1b6e24a94bf1dd11b3e24a86628bf7068419e45618d96464a25dc4bb043e08946e244bb9c52086c6e7432785f64422016c02d064e2c6a19cc15509750c9e589809ba92a145a016c09b16d62aa40c785170fea1fe481887e70fee3e843ca81712982150c47688f1222606bc0168099146a0a6e33b830522ea05248b7804b0e5a1cc4397878511161c1c178409b9fbe2acc2a883510136158451e409b920a240c2a8835103361aec0b887d90cea19ec36788250eb61d9441b86e1238a1dcc3ba87a10f320ce4193829b0bf628f4182916f22ea052c93582f3013601342df913c8d9f3d0c96a8a3c8d9b154c8f94073817a01ca357c40f21ed039e07387270e9919a627d92790c2b14347f645c78fce1f2c81891788b5740c4436814711790dc686f83708a570bdc47044ed85fe4322268c161120e0b72267cee51f11119e27084668953188c22844a386d623a222dc30505fe28da1f2c57724ed0f8e10b81c2858f155c22741c3804a1dfa0d8c5ab07ca17b20c1c557089504de03486db0c8d027e2a294c3035101b603681370306027c0e1806d0306027c0d8853902d62a1a0d8c09f030604dc03681b1150e070e2a88503061642120d8c0690362070c03686b5026e060c2a886110dc220fc3b690030d8a1b3479c809f12260b1c1b181950d9e1b4429382a907c6116c1c189510b66490c1e8859504fe07ec9aa445b82c247d41f8880527622a221f1c6d10d9a0aa43628f39013e244c16383630a4e0edc38b85b30b62136c15c900502c1070e0d882c700d2027c4898363026e01b40c186cd0d8a1b4429382a903860edc38b84db08b63d2c34e831b07c5116e0ca85510a4e051c0b081ad0ede21047f38673200a16e494041c38e121b4436682a9036214e4163809f06c601b40c186cf0d8a149c1c181c3038e48dc1f4c61b263d070e26e81c30506094c36f8f4b0d3a0f8e30d8c1c878f0bec9c041b1858e06c4385827503060d8c36686d10552268a1ddc5350a4e3c9a0d8c539058e0d8c78181c709ba1b3438582c7026e01b40c181950aa21b1429381b11e961b4c0a3867308b506c61b18bc88277065437191291796550441f409f830601b404f894700da04dc0c182c7013e04ec489814f03610ede36686cf1fd61cda0d8c503124206542a886cd0d9e14e429a86b50a4e31bc81f839b0fee2f747d08fbd035e1b8405a8611089e114423983e9036205ac0e489a709460e841f583e320d616547f5852b0baa07ec0b4920316b506c648e8c6e827704ec9208c6e827741fc526409f8776027c09b806d03061b343628527027606c494c883f107a1db43f39117028e3d2c282939f176906c604f8bbc827701b409b81830d9a1b1429a852702763234807839f028e19cc34d85af036104ee03683bb013e149c362861512260b1c1b18183026e1b34368813b09ba2ed42f083b7078e13241d68539055205148ba91d3104a488c59243c780da140c1638183026e051c18293dd165207248c489e4876f19cc18286ae827701b409b81830d9a1b1429a85271e96051c09d86730d3616bc25f81b1a35a06c209dc6cd0a4e1b147a583bb0a06027c30a89130d9e14c42b286d3200a04ec1d5906b0b2a13b42e383b7078e2f144978bb50aba05bc18285e119461f121ddca4f013f04dc0368183032a1b1425484fb0736292404f8a47201e141433487a5093a266a04fc06d030604dc27d839b149221f443c855b032a154429c85350d6a149c2b485e1091e1fd43fb87f91f423ef43e58fe70dc219ec33a86110c2625e4228839507b6134426783b90f86292c1dd816b013e530451044a98a4e1b1430a8913058e04dc03681830d6a154481f87f71f7a1b8430881951f4206bc05a9117028e3f9c3fc90310f961da428284dd09fa0e6c36686d10a720aa40a284a9123b1d9c59244a986c61b1429c85350a4e05ac0e491d30952278460893311829244e0c1813700da1b343628527283227c443d8c73123a3d2c282892312260c147f449f180da060c94e889500da060c1639419026e) (ReplayFast.packedGroup 6 0x40fc3fd8815092a1b6c32f8067816e184c03340df849640fc3fc87e70a8a13f4334826906b640fc3fb8fa10a8a05bc27e916101b20d6406f81cb28de01a4889814703321b8c66f835b25f24c947f58fc681bf05bc27e916101b240fc3fc90310fce1fd43ca8545060a439c81591751e1a47ec47f814b05363c5c06f8b808f0f127480343598e3a439c83b8b8884d313f45be424b9516297412581cd04d24e9c546426999de29aa125ca8b142e0d643c694970fee1e1c7de81c9134e0bdc5469503049609a23c6c4950cbb07244d34359942e15144498a8b1122156c516817111ba2a341af86d107e24ec48b090e70fee1fe43fd8a3b1f423ef440a80030dc6072ca378a8308fe0d640d281a3083a53dc2eb861b137e197428a93d486b3000c449889106760cf415082a3049a093c20e859529ee079c88981471e610c6e1c18e3a8313022c0c48ac30eee2c1a0c4c1890116207481f87f920621fd47e88f4329ae2e645e6831b174e3bcc7e68b27274e2f3a18dd03f0ff240c4a6b816f0fce1fd43ca854506de117c18d8677060a4e7c873917522de22f433a8bb316b6175c03281491182091c0fa82f3053f0bc41ac829f0f1a1e9a460d03f0ff240c445e814b29ae246c48f816f0fce1fd43ca84fd22c2036414d8f1701be2f0a22fd03f0fee3ef417bc6b7137d06260458a4d0eee2a2a045c81d0aae117c17b88d709fa022c46288c115c22b4c17e878b1612254c9c8867325f206224a9cfe915da20bc80194ad28b611fc4d3846f15fd022e46b903f10021ed4045946317b11e2e17e89868117022c1d1d4e5207d022e158808b0aae254c4aa8c0b039a128c15186770ce6062678886e31df9022e0b7903f10021ed43fc90310fea3f443ca84fd18c2022c17e8da5069a3f2c9ba818905e6052417783790d7a083c3c5922481171b2c7e887d70aae254c4aa8b3f03420d9c81e84dd09c613a40bb81752122464c6018c1717ee07441d1808b2249235e50b8a6b0a8a0fc446b856c91bb38ac78284f90c6218dc539942b15050bde22f881d05ee23745618ae105f21dc454f8fe915da29ec24a847f134e2d3e8258afe94f70be4a7894ac930f0d3427e837514f6536246ec45f05ee40fc40087b50ff240c4a6b9463174d0bde50b8a6b149a151417b83f129e5117e40e845f11ba2b4c52e903f09fa1fe43f39031130e2ccc0e489a721a22da40018b478cee0c144c5d1750ce64cb24c3d03f0fea3d0c87990d5266e2faa46ec81d08be1b2c4f1898703420d7419d829511ba2bdc584816f0a8a40fc18290e70fea1fe45c487950fce40c4001934091bb0d7436581a106760a84841881d0aae223c1f8898b0392269c46e945b0ff21f9c81890af22ea45bc55885d700ca000ca7b48dda07e1fe481887e70fea1e540e489a706ba1b2c0d0833b052a20742ab816f0cee0c143bd9175117a45bc33982f1028e409c37d81f511ba0e0c9948521017a3d248468d5693170d7436581a106760a848418557111e285c2a281c90fe6439c4d388010ff628ec24a8755102a000c05e828d0236047406c8065230e53dc27185d7212242d24c3c45f07e2278c3658b4715ee261c4c58b09169e05bc2a290d5060a439c1a18b89000630925a3c3f1168e2df45fe4c25a07e1fe481887e710521ac43598189028e19cc2eb806505be0a84a7b4b7da07e1fe43f3854518c219a633b830521ce45d433994311631117e22f8ad314ba47a45cc445f8aae1b2c4f18c2316fa06841ae833b052a51c484883f1063607244d38c25184e2b0c57f849528b60c140b786370fea1fe422f866922321e543f390311af22ac4178917500ca07d49934c27a07e1fe481887e70fea1e540b79163123e246ca2f8bc3117a18dc0f180db8296036c14d4c2586360fc4365855703420ceca3890910ace058450b8a4d1506151417d849528b618dc7f49279115a1fd453986730bae078c37d82c101b2207c93f80390d02461a611caf7161247a45e74b7d87e22d1c5be8bfd909e2a7a5f2c4fd16fb40fc3fa87f91e8640c48799163164d2d1e4278a2c95ef2a344f18a5c94f714348f6481d99fe2ff440e8c27184629ec0e48b4694f733fc5fe8af7134e034c05e8a7b16fa2eee1828d5496fb000c5be82871a852d1e5a38c6114f520765dd8b4714f633a45fe8d1d17ca278c6128d0718462eec5a38ce917fa34745f289e3184a150c40e90e716f9207668e8be517762d1c6748bfd13c63094611854314f620743fb8fa106262bdc0c781af016a34745f28bbb168e33a45fe8a7b13c618ac692c3051839347668e8c2518462eec7ef8b469a3b2eec5a38ce925122ff25ddcd1d15ee2eec5f28d9d184a308c53d903f0fee3ef4a248c2299ff33fc57b4bbb977629ea68ecd1d15ed2eee57b8c231a3a367461293471776128c14a816f060a308c27e8cd90fea1fe43ca87e7206242bc1788b7d03ea0c4c9944d1d99fe2ff2233c6d108cd34361828f089a0f2bdc8548bba88cf06842b3836b234e119c78947b9829a05bc1a28ef924661ee267fcc2319f71fcc46bc8010f6a235a677c34d29d533a67cc8af680eb11f41888e8b00e9179605883308a27419428991b080eb140403a85e499bf077c0f08f6099b7159c15582a728e219bca0e472583c2076c15c44f78e4a13dc5074cd9a98e15b266bc0ef081e323a66acddf1c72)) (q (ReplayFast.packedGroup 6 0x3bd49fd83050bae19cc997409f818a027a246cb4b02da063c1cd814b13c630cc06d881d23220d5c41287d11e0a3c1c3188637185e1d9c4d380bf091a477432491748ecf03d49c38c1b090e031430e91dc8297052c06d881d0392269c05f862b01a618741468d4c8cd319a481f414b81b620743b3814b15160fc4a4e866983121fda203c14710510d6629a8537067506267de8fa10f25052e3b3903f0ff240c43f387f70fa61fd43ca80db103a153c1cd831f031219a41ac8bcd02de247c48d8fbb2982052c14d80bb080e1224922466981b61d9c40e854f0fca439c3348b188fcb40fc3fb8fa1103a063c9e1476781b62d2c0c783f1103a1d9c0018b85215e1f94413476795120c143b34819890e11dc60d846f185d1d9e618911f1039144e29285350ded0e6e289839b15a6297481f87f920621d9ca6b8b988ecf0e6c2898ad314ba40fc3fc87e701b620742a083f10cee45d433985d7060a50bca1b8b688737144c1cd83f101b6207440c8b07032e1fd47a18fd10ece415c58447679b3a1d9a40cc51307360fc406d881d10322a2c0cb87f51fa24a2495648198a26036c40e903f0fee1d767d0865d832a4f0a289c65d17cd0e6e28983f10eba2b4c06d839b10391d7628983f101b620743ae839b14ba40fc3fb87e59f424f0a3aec51d0912186447b45138a262f9a361d24d2531144e58280db032a207494c8837107e1db495289a7244607245a545018a020ee431b851286bf39e41318dcc81b70d7c06d81c9134e1b0c1c1875c8f4f193c719475d8eba10640458be715122c1438e83050d96155c0d080bd051a32046a092f3212210bc61784831c4d1b0e3ae841901162f9c06d835d03422a243d386c30aae1b2c8138efb24720cea3d3c1c9134e0d7483b93591709036e20c808b06be30cc3d383830832022c6198b0515121f940b080db17951f9620c808b16962a241ab85ab242d1e9e20c808b16961d745f383f106b60e1417a8003170a178c9d486b286bf10640458a890eba2f9c1af81c9134e540c8a183830f0f0a341828e2086bf1064045875d17ce278c6188a89160a2d2c0e590a917960d7c1c189e31862186c1828e791c421b8c3c38c1b093a39d432d86531cee21fc73d4787879617849c78e7686bf2a240b6835f130225fc99d933d20ee136c27386a5170a178c2f3882b1836019424e8feb12ca0ff23b8ce3b070238b23b3d1c5153d1d7620c808b0cbb0fc4544865d18661d740e48b4b06a2471494d877517961f9c2d590af00062e123aecb05032a269c0e58d9d18621aec2a889bf210e4eea32eca89060a19741a983611d2e0e0c73846c3960a2a240b0869d252a2f2c0a68dac8cbb2a247e78b4a899b150c35d875c811720740458067142e197454f84cd0ee22b82266ca170cba2a7c266876725122c1a32ec65d15c20d1417e8fd709fa3ba440c85710d86269a32ec4cd1b3a2c1c32e854312be3ba2361c47f169e2bb2266ca1709fa2c2418f8c3d20ae40a44268ae120063ba44d3905710921e643f3816f060a30e49cf90af05e6175c5768ab103ea023c0018246877b523c3fa945b099a428a0b9c5150d8644f40b983bd0fc91de62a2926881d3149c29a844a816f125449c40678116019c05b903f0ff240c43f387f71f421fd47a18545103a1a1c8e28b3f22ea45bc2f0806501d22fda09dc6bb137d03a646b819501e21e1a05bc0670f4e022a033c08b0ef203a49448891134e02dc334903f0ff240c43f387f71f7a3e842a290d10cee45d445e916f11fa23fc5c3867b0cea17640a486bb24d6019c37040b7a07e1fe481887e70fee3ef47d087e9032a151448f891b179a04ec8ba88bd22de06bc35d86e10cf619d42ec86490cae052408380b69123022c3bc903f0fea3d0c07492890392471446247798ef210344d3477987e2072444840e98ef240fc3fb8fa109fa151407481c911af23044d348c5a07e1fdc7de944916991de654690f1145a151482b884d200607243bc48c1832a4eea448c545243a28b23d3c8f514d503a62a2856d0fea3d0c7e891c5221902ce0648413034a03a405943a388e201a21accb4d0eee2c9a125d545107d01ce248807283c711fc0f14189a07e15140c4814d0ff240c4a144189969a38fc8a540db829a0c2c6cf408b903a022c0c4824b01b60d6456983a317b10d6640e84fd039a0d645838ae127621fd47e88fcd274e2c221acc1cd034240fc40087b506b20d9c81e87a728c62242449c0c921c922469d38c0a8f4f13a481f87f51fa23f3435b87010c62467c9238c0288bf091c963824486b30734604878b274e30d214fcb4d1de6302206dc24b05620dbc06d8be915a605bc81f87f50ff21e543f3903106b22ccc1b087a716d2000c22f8677060a22f433a9329029207d414f8e708f4f434432e4359a07e1fe481887e70fee3e843fa879502de150c49e893b09fa063c8b088bd02960a6c04c81ae81b7092c27e80db160e150c1ac93b08f1b13a48c346db860a262c77a43598ff21f9c27e83051dea45d433985d721ce037ea1b8ab081b7092c06f83590cd240fc3fc9031034207244d390d110021d543f387f50f2a05bc5c488ff11fa05ac5c08495060a40ac06d811a86b30d64334c0030c2740fc3fc87e709fa2d1a1acd03f0ff240c40e489a721a21fdc7de82f7170d09a6182932883334eec28e89be816f) (q (ReplayFast.packedGroup 6 0x103c24c80ef11f91776a65853a8a571c5c37185571dfa3c449c5860f27490ea638f8e7e86f71aac7194373823e0284925824086e3034c2a98790851f404c7a9421786de073410b8fff051e297ca9b8216851f085c7ff836f06ce261410b8895112e0bfc40590230f5a14747d093c314fa19ec2ee8a74842f0dec47a8cfb06da26140788f0306de0bfc52f852b068a0ea41a283730f5e1f9c8288a750f5a3e840ca828b130a085c53e849d051e152c9f9808a851f06541a2898506e23fec05a814710420fc4147898114790ea63918e9686f733ec145898506de225444b8a9106d603c44b193a710323c0c26e84e909d605dc1f8808b06f613b414786850ce6175c2f08a3d149e29d44488561011e0ea20f1c63703c514ae52f836f0632293c153852a930f0e5443c48f594c623d4548498586de07424c0c08f02651f5e23e85e10fad17762ee905090230a2c3af437b85fe0dea3ebc6370cc220443eb8fd1232d25fe1a6880b02de3d3206ec0dd03d5183e36a860e8953155c25447b7824247aa1a0c6d10681047e08f87b692cb02fc570495f808244da3aec75d29ed254e0f0948c88571d74215493d8d2a52d249dd3f5232524e67af86f482a7054c8a347a3868a1e8a48fc1a31ec618e40fc82849237195c75848ff86da0eda415d1511055120624085ec91fb224c09948f78aaa1a542b0815b2021237681087188c670e441c983a2876f0edc31948d7a9864f0a40cc36b03421b448418963274e28044b1817502ee13749d3855510321b4c8ab84a2903315540d0816b09561a5440c94b6918b0d14738409f8912027a461c67319e90afe8ab82be915340b45e94891a5f221562ac94868f1b0d9c080878d08d520ae0d08367105520de80d85589057420c8e943a7874e131a40dca5f21da293a40cd0130166426a3f5c04707f11f962358068874b0e942634511991a144480747dd83ba077c13e47d19eaa189a3d8c4dd230d10be034863883271ec416e4191885e034a073c51b0a3a064c0c88e8701cd1f062ab900c8743113422783a123351ec686782da8f270404a28475d83ba076c12047178d1a4be235cc069004112e62a5905d0fba12e22dac5b5202d0d2e38b834b0e311a261b682848d0f0db41414669a34e16d61b584eb230d0d061b581a1068110f6217843d0a75156632280691fd5087e10f8dc28693388471682e91bd50ca60168b8a85e703cca2942ef81e63d9a12fc25f065103ae0758062853b1eac3d787950fce40c417982ef1dea45d47c5829d0b3216d214fc50d2775085e9e293b8811715640458cfb1511061ea7887f2811702fc0e8855905fa19a414f85590116061c10b81a10d960bf41b380f105164ee41a487b118662054910881927e1061e17e81870cd353c481f418797ce537c3ae87ac8117156440e808b1512061c18f816f042e19a4619834d06ef3d341bb4669817e0dac0e88a8912fe260405f8669183619ee24e81a1207a02cc26e84e922024542334c30f273e1776a778830830f15640458a89061e0fc414f86d917ce05bc0c3408d811a021c2b043a987520fea2dac6892a36206a2acc0bf14d60c140b7829f180e022c2a2903f091219dc873925d1fd23b9c45687f50fee19cc5b98ba717ee01942eb87951f4219745ec86cb017e301c045841914d60c140b782170342156439086f506ce40f49ce85b50d0115660d0836b09460a54178848d83ea117a233cfd11f4243148cf429f853e2a2c3348f99145a02fc54483f10e46022c24488f50832186452e855911ee119c35b8a8c853f19a4246829e830f0d14a6f81870f561ebc3ca87e720620bcc17790af272245d48b7804d053a17642ee86892806206a14fc16f061e02fc3918c31011640fc92e868708321fd4a528be90ab23d0c61a8467053d1236334848d0aa20c3c28187c1011640fc24488a91fd222b430c87f70cf619d42ec88f71f421f4c7de86b70d7243147d8898513121e4a3e0cfc31865123605f848d274e085a246c0bf0e461544334830f0a06085c1b6816f091a022c81f867709121a1c4148fe9115a18643fb867b0cea24ec49e85d911ee1f4c7de86b91f621e4e3f587c1080912362a8830f17ce1aec82983450f5a1ebc7de87e7091919a605f8a6b1812301c334808a8a9f157418285e108fa41441dc88251fba1f5c8c0448d8dc245d432b8e42884f4d147b1439b8a0601c48a94217817e07320a5c54f2776146c21340df89fe0c9a06dc645267902fe05f839b01be1b2c50b8b0509fa036c0a581a106ba0cec14a816f060a33643fa87f90f2a1f9c81882f122ea45bc0fa82171562000c994414b817e0e6c06f89e316122ff458240df817e2c1c50b8b0501b6207427e81970ff21f9c9f0830522ea3bd48578ac30bae19cc06f40bf82960e6c18f80bf15ee2a2406d881d0a9e122424681c9134e1de43fb88010ff61f4c3aa8815051a187442a842702364c0c318840101b24a5c541448d817e2a2406d881d0912052c1cd831f15ee153c6318a2c817f02fc24680db0392034c40e89a7091640fc3fd881510021d543fb87d30a9e0a3442a84270236230c318840101b21d9e94b84a0817f123406d881d0392269c05f80d3051a0c149ac8b8500063502246c48d0736052c4f1831f01b620743b38be518451d9e4f184fd16fa122481f87fb102a1fe43f384fd22ea) (ReplayFast.packedGroup 6 0x2ef46468efd176a178475885c511c23ae2133c045080e2e9a0d8c3bb029b024c14e80df029a36bc0b08555036205ec01e815d199e529c09f8de11cde0acc73f9361179231ba0d8c09301be05346d7829d036250644b3804512b205ec80f803d1126333c09f8de11cde0acc18c8e7e82f735a40bd8eb70dea099c39c41b1829a36bc0b085550dbe46743d6817ba6d64122049c29d01be011414f84ed17a62ea4049817b179605840a78d9105122d7402783051b3d05ee37586e70dde05ec3dc8045175205ec9b586ef03620f943a78505176a0eb69c783778bc23cf20d8c17b26d61b7c25586eb0dce1bbc3118621201e2ed42f0928f1e7a4b64a7c8e6d0bea17b42dd804f25e105ee37586e70dde248c492934d1b3221e4808903709ae136c26e8505176a17849478f3d0bea211425594f9075a207c19781b10b8a247a049c0451752024c5e58161029e36a430e8bbd0aae05ec33983ce82f701145d4953306ed024e0228ba90aaa024c36f87ad02f60f3e7888b9b1f9e0dde0e48b2882f7259c4928923203e224c09f803d294e1b7c0228ba9251a0dda049c5550a06157c2ef8093177a18746d4817b10f240442828bb508361784755417b997a32e42aa84ab0a061b943e394130a0a12f401a8bb51d3a34542f083cf030205ec3e240938a06177c2aa8c8d019603245da885d060e178406585550956140c49189250ce61b9435687e701262f1424c8cd70eca42444498b9b033a3f3c59445df8bbe1ca45de45df8aaa32345da85e11a6240dc43c86af0ce6177c5e24729818a171e30e8d6289db0a7c1ddc29d01be279405e830d01a6155c276828d0a0602f40228ba90e52053c05f8c8d176a01c42f08493023a171c3a943079e221beca598dbe853f0a74183829f02c2155439083bb0dce1bac3d787b9926200f42228435294e24ccaa447af853e0c1c06f87210f5e0eea3b6c38312a116ee0ae94a726ad0eee14e81610aaa1b7c3d6901f007a0574a53813f06ee51eca3e812f07750dde9708dbf06ee19fc474437788223d1c7368358853f037c14e814d0b7636440a6808b053e36a41bb826304ca09642ab8d870eda52822ddc5551b2216ec13182651b0e349c81b874d10f10dde6d4826304ca09646c394a11b1a00fc3a680a51e224c72183c0df029a0a740e8830702c20ddc05f430781be0a740e88555060e1b7c8ce87ad0f5f4dac1c182f905311eb64788d3128f619fe36594b2860f15540a68d91060e16ee6d486eb10f2366481b8d2704c2361a183c26304ca09646c383071a4d0dde6c88377053e36a21bbc26304ca09646c394a1060f53546c6429f8dd64af214ec29f060e037c38e840706ee072414e437793ca02f46b480d306ee13b4646437793ca2ed40388d19006a45ec0664307853e01145d4429f853e0ddc06f814d0cfe072418385bb16a119fe14f837701be072433f429f81be1c740a68daf0dbe46746b480bd053e28121bbc0df008a0ddc606476d97823632394c28d1b2119fe5a990a9186d13b636f919c853f463450140df81be293a14ec7291651037e06f829d15220bec0e48a2f06ae12e206fc0df01a626a410bc0bd0619037e4d48a91053e28bc4d480bd149e0a7406f87e3017d037e4d480df151e2a4414e84ab0aae26a410b86cb21160d748488a85051a1f5c53a850509da323206fca91017a293c14e867f221e20fc3f090bf017e19fc887883f0eda06a40a38c8d01be29d23b2c499081e4fac848475f8c36187453f429f831e46442808765053d1d3e698928f27c63d3a39cd28d1bc11a4e7c7916489731a4c1be84b88e5322a45e846939cfe0e0473845bb831e14048c88765218914061ab948a89db0584365833b127a41ba25cc3831d2d101e05f8161029e36ba1d4c47d0a010dde8c68c0e860f0be40a6867f24e90a760228a6c842f206c54841d985f64aba0c3c61914cd01167cc836f039a011467d81d9030e1b641588217061e05bc183952d068a0a74a6f4307842e05bc281830f051642e42768147029e1784045882117bd0a666aa8e2104c237320ecc36f0e464ff20c3c217061e0dbc4b18169030e076492a880b0116155420341d986ce061c36581a106760a8c19e908306de085c4b1817502ee13ac271816909ba0c3c0ec9143103205ac42a808b00d21a4c82e84b9127614ac39c839503d252dc41886ef0b76175c8ba41d98d96420c18f82170a060ddc1a6899111ee022c0a78810830f085c187818706de085c4b184eb1bca137418f8377042e0c3c1a68c372772085ca9a808b0f5a1ebc0c48fad0aa630aa022c217061e061c10b830f07520c1c0228b2917360db41b783191189011610b814d060e0dbc1d4830f0632496c6cf81d106da400408280f1112a39746c087a102ba07646858023007a01140258d551ce602641c480e30e9e0a6439443078752085c1838bd320522e6a183c2170f72085c1838bee87530ea410b8503061e0dbc3af8b29103205bc045814f051642e23afc28b0ebd206640c81d087530c7c10b83a912fe2f4a1d4c217029a0ea4187836f2a7a022c2aa88f5060e2d4a47ac96309ba05a40ba92bb0da51d7e10b814d0a061d7a1d4c217061e0dbc18c83a8912b05d40ce903c9017085c3c8c6730d2a176c045437782de0dda203c217061e13740b4840720211c7e26e8963039919ee2ab8da68c1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9601580251ab9170e002800f0199167e11d916c87873adc2e18eb71c760f0c71d8eb70f7e080c32686591d723aa42e2895f1d421d4c11e823b1a323cd41e5859f1b0a09d44be459f8056167c4a4873d0f7618741cc47e18aaa34ea3ebc39f1e7d1f1e01f880502ba21723e2c305149d1efe75b8e3b12363adc71d826504c635a496f8de08f7b14a4a984209840a08246e147ad89f642da3c1c527235d1e0649a8c9e8213163c1c9855902111d2e2498928855323cc1544061881e01823a4c7491d360f64687474987a60f54689474784e60eda104c2091a091cae117822d0e551ca60078007012912f639484bc8e8b16b43c1473f8ace544239bd151038d1cae97383848e5304640898d5e8cdf0cd433782ae8d8f00e466e46c3805a2ad22fbc03f008e1142276c20d189512f667381171a210fce6618cad096a315a113c2271a26089473b42278452089c68543a384c63aaa10ec21d19e608a46ed421d843a086c68942059b76086c1028cfc82130e441d140db83be181ca59405592ba3a82017ce3b005e3aa420d80db25a6015206dc02f1d5238ec20d83f3021217f406d8cc9199a169c2e2904918de21fc13a8435088e3dfc0ef83310d9604dc37b8f171e01042601780c79d521ca471d402f87e6015471d80db083210dc21f8ea11ad200bc25e80390b66241496981ef1d6208bc6fe84ed1d7209d46c280990212031c64544ed80aa12f41f985b3007207bc1178dfd0406036c21f8d69086e3a840178e3b083213b46c2809902124924063d3a3018d13b602a84bd07e616cc01c81ef047239fc1178dfd01b610fc71d890504e20ba474b44bd87e6036c21f904887e738ec75b891b00aa1d4c75b8e3b097a13b41f983ce897b38ec75b83b18c9a3ae2148c2731d2d015671d80db0832346414883b1097a3aa408c85a11ad2241402a8eb104520f642348d8504da070c6fe4469804a0264a5d9399018d015668c80db1c760a441d884bd1d5216846b48025120a046420c8cc71996175c2348dfd009a083c3298eb904ea361404c80c70e921cac39f80551fba01da234c6030b66076c2e582310bee1cdc7fe8f4908d24d6c135859505460d64840844a8b43046420c8445211a3a841ea841b0056080c62682311cfe37f4026807b0e7a1eec1cc85a11d760b9c3c78e6e897b16cc0ed80db083210dc21f8ea11ad2241401581130c0612f475c82751b0a012c04c80c70e921d143de874b29463ac42e280e508aa09cc09b44bd8c06036c21f8d69022610dc750802b087610643288eb1201212f46fe804d041e4fdc3c087850e8e1d04063807b00ee025c1e5935b0d961bdc9468daf030239fc11d85f48bef17142fe85b303b609e41188ff31e2e09dc09b44bd8b9608c47b443b19c763adc1d883c384ca35a21d8ceb7052238ec4be84ed1a32036c20c84391d42193475c826f04e637f474b895d1d6231341748e7e8523346406d8753209238ec6f0821b0052106421f84451d523a8408c85a507aa0e6463787a90e86252403d8d85009a12f2119c65b1d51036e06d8eb104661eb42d983b11c75036e11992d301b508ce82480db0256034a06dc0db04660a421d8d1bf080d08ce3d68da718f5036e1488e3b0f5a054486180db2a8e3aa411983f90762472c1e185f70bfe418431545f78b66076c4bc862c84673e0439440db81a6346406d812f04663aa2148d0491a321efc14886c30bee0fe4020910718dd17de2fb87ac8d870f2c3d690491c76378410d8029024636144a4873b1eae17dc7588c8b0ca21b0c637429185223aa406d86c7091e036a119c2330d8f122457442918f7e1eb48248291024636142fb86c71d611efe06990488f7312544dd47ad8f5a1ebe6b48eb704ca38ea3d6ce3b1d6e1d4c5e082591c351d4e71d8739a8e63ada394c6531d711b1e6f08d191c76086c01494cf12921cec6378f5719161944361cdfd04de3ae22fbc5a703610d5624a83548bbf3adc2e1c5f71d6113b632c8ea8897b09b46fe441b8cb63ac2203c6511d710f3e2e2823d22210d56244848f13e90a462d891b284670f641ea8eb108363a8206dc23301b604bc7548e3b0cb2196c3298eb71d623e0475c425d825e3aa2119caf90c3a31ec1aa9048836318a43018c6e81b7270471d825d03620a4c1488ae31566036c1ad8b0d1d2e0e141ab823302022a821ddc6511d610d566d38eb680ab170c02a81f6846738ec6c28109021a35a468c803504664c1c13e42b3a8422b9a12ec25d15aa0acc0e48ae314321c348148b0c856709744e081b105662b8c1498e3a856727041b081011b0a38ec1c2810d02120a4468c8d69156600d411980cf014a09f214fd1271832121c610429d890e27f20d8c4a11d5227fc0d8426782e2246212ec25d15aa2a847cb8ae284bb2a8412e8ad523ee2c3212ed28915422c2c57c86c315a906c64fe84a11842120c754417b8c361874614414d94520d5452c40938af616243134033853a1b640498ccd199205340d8826702c2259ca0c84b30aaa24940bd901f007a10644498ccf294e04fc6f08e6f04ba11147bb8ea10dd200cc3df8eba84bb34ec75b8bc904b9099e0d8814d01260a7406f80451b5e053c133855517a62ea414f82b302a238ec637828918762d740278384856734ec37a8bc90e9a31ba14fcdaf029e099c2818923124a1b1c6b485df018a) (ReplayFast.packedGroup 6 0x318450645bd8cfa2972039c99d14ae01cc2de87fe80e728d44ce807314ad20c62788830907f1e2c50d4831829e1fb2408ca131422410450a47fd831e1daa3f6d4bd27611d06533874114c91eee6ca8e47096a39523b5c61b0ed61b747d980668ed7186c06284890ed51d1e2448a670e7b123c23f873d14c91d063bc856b133e11fc39ed04b14d11cc60ca87fc8e5713e45324693a38e2a52342c543289211fc91a41998aa206621d3c505074d19ee2a1861b0c2b512c28b45f1a73e2d121d2c505074916862a993c083331de43fb8fa11f7a06622cfc8bd148912f61b68645020246e2236c18f0d2511765a08045154511560458b06880f4f5c22743bb851a320a17cc30b0c6e0be21d8cf4704e209cc236437398ca0a0a17cc50302a61a1430a41b18cfa06c213dcb3f008a2a7a13ccb3b008a2a6a13bc4ff212d09ae1828a1a805f00bc05f423585f22aea119c30514dd07562bc87ec830f061c53741c38aba4ed20d8cdf520f904dea418700822f0e543e98fbd1f61045624194c8821b044408b8ce281cb045469040b98606116a026c08b12c900be2a4867d09ea3e42012c0c71a320ec471d8025020a044c08681191ad201346c240259c7602e40178dfd04f23ae41dd80b9004a00bc6398dfc805f031c0178045004a346471d820f13a22dd405c80e51d5211fc07a8b7081cb00bc022812913a102e60128e3b076202e40728eb10ca23ae41378c6f211a2412072c0b9004a3e0c1d840b99a32361402580251c760ec46fe820f01723ac4645865b0ca21e147548eb90e821eec21f908d237e37842d88029299e01ea05ccd191c7637f410780250762105407240259c76031c68c83b1036200940828113023235a4026cea9087e073c08084a0804b013401280779d52015620d8e3a809b0ec42d380251d5206c471d8d190ca6168475c4025836238ec01282791d720eec0d8802504da009411881b1076221f49474025836238ec68c83b11bfa00947588245009a01546d3404d920a0284091924a804b34646fe804d03aa0ec43cd81b1040638ec063802f008a04dc75c93f70f0a1d040e18603015640243148253087e10dc21d86cb1ad2412475080250dee02e41c4873100ee4a340a48dae838731bc482823b02460dca09bc5fd0b8a119413a864704f604dc422886902464a3a0d8ce3b03623ac411981b11d6238ec20381c304de0ec42fe826a838706c47588e3b1a320ec46fe879b0cb619447548eb900aa46fa0d8c2031c7606c475c80e5046208d41d88c6f0c06169c824843f0c51039671d8d851d720ec42d38d19021a012c063802f008a33346648dfd2492194c3c28ea90e821d4447a81c30c0640243148557087e10b46b48285013222fc1a1833101ca038c86a94f90c6e1b1460741c38762386c482809d087e11520d8c1b11bfa08c41378c6e836317141d885fd0b4e36140d883910386077c2ca887f1f0224e47808f170e8e191a0e1c5c5076217f471d890518de21fc0ed883e836338ec2e283b10b4e34642cf85ec818f06c471d80c71d62070c203826f18de0ec42d9908d0cf506c671d80c71d62101c06381b1038509ae71d83b1120a117463741b184de1cac63740c7838609dc0d880c6846b194c75441b18762169c11a867b087e42340d84235846208d41c2826b18dd09de1d882771f0511560728455093d070e0e18dfd1c7617c425e8eb90ca63aa41dd83b10b4e0ec443e867b876231ec82492430cf6204225ecdfd038617c468c8e3b07621cf413a8c6f097a241239ec3b10b4e20c42d08ea88be3346471d820f076236144548eb10b4e1cf475c93f70ca61e14754874111ea17c41f29293087e10ec63d8811209122a671d8d19041e0ec4645865b0f0a3aa43a089430f7734646b4904929763d24a67473d882a0ec22cfc3cb041e0ec41f588f51d421cec39e802b1eae1eec9148573073210647c041c3838638ec2cf8ea90ca63ae420d88a90761168671d83b104ea46fc63785a1120922a62e285fd1152191c07a88f68b3f0ec471d81c30b3e3ac412284bd080e09d463d459f9c7604a41d888fd087e41242cf890491fb128447bc101039520c62fe84650b8a22a43234055883210dc02a41c39c76070c754865b1d62194c75c83b10f3620c247ac3cb07d625240158ea088bb10fc6c941c39b0a070c2eb8d1907621e6c101845d106317f445485c50bda191c78b862888bb36146fe8e3b021a01346638ccb07623ae4140828527ee30ec3c28d690e821d4404c88bf01ca11747ee41c39bfa38ec68c810d04060ec47588245097a35a448281c31b4e10dca6747498e9220c2463c159104120fe2d98151107e16523f2c7e5118d04de322827b026d1d1e322806903be1d1a470ce0f1b1a12d470c48a986c60e1432280692512169c1db841520ee013c9c18725a8321c92422c5fd03b616cc09b483fa74a24e240dc81b29f120c67518d1107ae3a6214fcc11053d206e845853a9033095c6af47e5808a255a1c8c39107261f92408c60308b207bc0038e6d26b60e1416a90269017319c642826118951f8e05091a28f7f13b464244bd82a248b484643c39a4e357425a8d66856b12f46828d43022a38c2104cd27056a354a102c209040a37aa1d8ceb71c7625f41e1826f076109de11a82770709089e1138e331c4208ac682421d843a370c68282231c65)) (q (ReplayFast.packedGroup 6 0x114035854505360c041b38963112a138c2758177063a505418f86cb03420d9c19e824d06760a8c972817d22861c6442a806927160e9c2b0860503d21bbc2aa82e3203a34c218fd03f0ff240c439092fb2276022a180c29b00d60c0427e8045207e1fe418e87e7063e42bc5b0431fa07e1fdc7d08545032a1cc40d6808b028e1a5482f8878860301ac2a28045146e295445483030bc61d1c456429b80d60c7414d806b0e4639fc180845a85370114035854514de28dc0cc861b0512267ca3f8e3514ca18ac24e873d1c6109a688e8e7e84873d2431f409783f609bc46e406f8d2e056c171406b80d601bc24a87790ff220048188755012e090c0cc811b01b206f41b280130a8a50bc082856716da1b44334918707061374182913b06460dc404542438ef21fec40a88010eaa12541b2801312320684368950322860e0c05e828d12b2046c08e80d900ca4884318826f264e198204bc40d00df01bc0358097037b0c4c309409786ca07240098545012e102c9fa86e30342128c0c8816b054601a42ca81bd207e1fe481887e70fee3ca42a2907d01161a5c87388bd273e051c1d289d2827705bc1344097a07e1fdc7de854521ce04ec4ec406f80d60d94009854512ce072442c89ab10ae13ec30d93b100de1fdc30a899d1f423ef486286e30342128c36e814703220a8c33993250b2901ce8738a3480df026c4d5406b80e601ac18f829b00dd01c63fc87e7285901be04b849500e640fc40087550ff240c4035831f06c202f4146811b2392047406c807100de1f8c36593f5230e068426e8177067a093489d808b068e090a3f1cb63227622f4a088b68812f01cc04b806a8c2b150c30a4469820e11a23b3c4b324e11d2e1c88f9a8dab0c1489046c785fe519a348c1050e95048e09187e28abb335c2e143af8d220eba13dc0bf04f5133611786c687174aa411b41738aba05ca03fc38b00fd124e5bb891e874351d41d04479802e20ca1d3c55712a50e6e24e883883c7124c1cd4097a07e1fe481887e7012e072449a4097863e0d8404b829b03421b2c0e4819103c50c7e339869512490a6e189903f0ff21f9c27e942c811b4fd43659213011a1d720f1d03f0ff240c43f390eb273e44ec77a89d3017e033e33984c0812f40fc3fc87e709fa025c18986da812f15140e4942f1086273a035c361019e4fd40d0831f03c61254039903f10021d543fc90310fce1fd43ca871d20ee0a3405e81990236047406c807100de01ac0b78b7b121624244868ef5227622f414d8673017e051c04b83a70e6d033e0f1849500e60d842a280cf0e3a41dc49e893109fa13340128ea91c764db448d40cf83c6072403984fd06c2151438e9077019e51ac82a8b6c819f0d841c282f5207e1fe481887e70fea3f4435b884321a249448cf8fb70ef63bd48b7918b22ea051c5b380bf16c619cc03286310ca2040480783a70782342498480ce83c707241b0854503c624a438e907681ef040403480f68817439c4e741e380e60d840e4903f0fee3ef42a282f70e3a41dc0ded0e713b1064636a91fc822b1de43fa80d9020204548608a5a80e7078c3bc88010eaa1fdc7d0849512861514039889f09f6439c206828d08f22904531817702ea06f2039c1e30ef220043aa849512860d844af8f0300e61f740c8918702ee06f2121c5552a1506f60d083610d960cec151833d049e09341899077020a0a3405e811d00ca06f42b0840b03ca4bba0dec6cb001a0e3c4b08975019a351c37680bf120e4c420c8c36103c61de440087550fea12544af894300e61f741898f031fa204142b3840d051a02f44408191038e138c0de82431e8e02941918d491a8a0b941748d3f1a6e0abc0fd826f0af6418c3b34243850618c4380880f0d6a1844a2188f0837b3c0c39b81e526164674947935b1a6106460c6819f037a1254082840d051a02f44409267028e4c2c92581e506463514a8b82e903f234da039c3610ef220043aa849512be3c0c3fc87e7020a159c14680bd00e604740d086cb27ea461c032833d067613742718177049a13ec1218105070625e433986eb0dda1e3c356853b1a62175c95181912a7e034a4bcc0bd051a04144bc83231a8a353c35582e91a964b3c69b4979a4960dc49ef82e284870e146a882cb01a63ddc37a41e39286078c0e489ac83c70d842a289670626072442c88570fe620243fa899d03421b2c19e833b049a093c15181e30e6e079420581fb050a1714121440b83ca0ac42ca93a5264a00dc8ce872d0b4e34c2073c47f081650ec07341e381b204040f189a492cf07244cc85e3060622b423f848f0816269492989a080e71de43fd8815092a15142068073146a0b449fd863714b2494c52d495f81b2046a4a1c3610e3a41dc4a189598a8a06644abd0e7147d250e1b0871d20ee07242a290e71331039e239847f0f1a2692013c04b0a8a06a40d7802701cd24660cc8a6088f31514460891914c6036423c4935a73e22f489d8147126a27e249ed0e716dd24d641080be926350bc5c74929a1ce276a492c5db017d24662a280bd092a553247ec4f109fa285a1d7c3af10f123de23f84f10bc20ee41ed84b523a11cae5fa912f0e5615aa47ac5550a0a3eb245fc0f1093a42bc4c08a36915310344cf487d89fa41523a0c1970e8121a6551814f14612116464804512b1110e22184328fff) (q (ReplayFast.packedGroup 6 0x6140b58bc682370664073c06b016e009c81f87f920621f9c3fb87d30fea367404f854513ce3bd48b7911500ca3bd433a91750b32175c0b7885f09fa4e7c2ec89df243614144f091c10c3212241c693948163009c8f4802700d602dc6ce809f01ce02c2089c77b176d039e81f87f71f4215140cc88c1173902c605889e6816f009c27e903f0ff240c48b180b681770e0c12440b7804e02dc1ae81a101761b2c19d806b236e02fc81f8555125e1fd43ca87f9052a05bc81887e7060a45d47d682f10a0a07d409d8b56816f009c27e903f0ff240c48b1854500d6027c01384fd016e40fc3fc90310176039c08d811281cf40fc3fc90310ef644ec0738bb88237151443e8026822b04ec0fa86d482271dec89d8b9301cf23d405f40cf98de2f2482440bb804e40fc3fc903109fa458c38e836100d624bc1c240b793ba41544f440b1a07e1fe481887cb0fee3ef427e89dd0fda44a494c883113c202fc288855318d9009e035802701620d746ce809f0a8a02dc3bc84950fee1fe440084fb1f421f4c3f3875501760afc0cc80bd0296044c8f081a914fe137446140bb8332294205bc9ab1336039c17d93ae804f02c41ae8027034202ec03586cb067651c404f85670ef212543fb88011e521d5405b91871e06137415591570af624e406790bf017e155483740cf8d960cf405e828d019e1bbc9ce8f77103610b46a440cf8df6155c52480c381a64d8a05dc0b106ba068401386cb067a027c03585670a8a266c0ec82fb017e23a430686cb01ce0a6c93c80cf134102de24a895e804f02dc01387771525009e05b82f7004d02de03580b714a1009e04f89ab1136226454981b50ef21fdc4008fa10eaa125405e828d0236009c08e40b780d6027c0cc899a816302dc6ce80b101761ddc53040bb832a02c404f80b71b3a030c26580bb0a8a045453f82fb092a49e47f486732869045694e80b081874a744d540bb817e05543b38816816f030c05b8a6301620d8404f899d0ef21fe43f3806b0a8a13ec17b8115017647845308f03026a19cc2aa8664826b063428d851d038e3a1c0808a5a81771fcc3fb8fa10a8a132c0d68a59028e02ec6468a5682274eec3ea811a818702dc058809f00d615140ca85f309961c1417d84fb0fe61fdc3fc8fa10fce3fec3598147191a178412540bba3a20b0c7f440b78162059c05f40b1813e01ac521899b016202fc05b806d06ca3674528910b0a2e13ec33987f70ff21fec3f6854d1f421f2c40a8147149249ac80985530a22136c2648a470e320e54248863121fe178408983e0816f027c035899b1486294c2a280b6816301ac52180b109e2290c2a2905514a502c66ce93c914a1027e19381c900d61b1c961806b03921b1c193809f008a076453580bb06d602c407991870cd23c0c26e84e905de1c8c5338555060102c60e4804514d202ec0d0832703b229ac03586c7013e01b42b38545053611fc53293af24f2141453786730aaa23a4837900f01620d0205dc1c9008a0c9c0ec8a6b09f62224442806b0d8e027c2a28a55253a29bc2aa80bb01e605a414d87f914ca1f9c28290bb270e21ac31d8673282d02ee0e4804514aa29a40e48045064e0764535929d14de155414b819509f6221c441806b06321b1c2a28169053611fc3fa87f714ca22b493c87d30a0a16642ec86730cf2552483786d31d5e0e5464c813508064b3421180bb018605ca193c06b039201145228545207e1fdc3fc87d30fce40c42cf867722de45d489d81470ce601942eb8ba727360c9c282912b17490c9e9cd847f201e14145d19011098e100c2aa8395084218645d5431f82620fd215fc0bf057e3cac8ed42f789f60c9a15fc545017e0fc43b38338813f027c27e81c900d640fc3fc9031057e458c81f87f920621fdc7de806b008a05bc4218b9112c6137417b8bab0d8e41745d385551f590afe02291631759061e2ab82ef09be424204fc1c900d601145228a7101e243b452a882312c63c0c26e84e9030e027c0a384f70e420c642aa81b7057e404204fc045063e29a4177809f14cd0c7e2a2847f0ade1fd423387f6830f01142a28a6f0d6e061c39e82ef292e29a48af87f48603507c369429b891e1784456424b948e29e48768a56830f29bc0c38a670dc2122412541698ad21d02035c04500d6151414d831f03420d9c4b18191112a4fd40b484eb02ee0dc4a4386d10946540c0b5826f054609340e8806910aa107478d81e70f36117c17a82cb1bca0c1c84992130a561494045872b24aa1fdc3e9830086e30c7c1b393f5053601ac3908045004a074409280890262023c754874b17e90c7e14d806b063e0dc41cb8045207e1fe43f39031076244ec9cf88bd011650445eb43b1a07e1fec40a87f71f421e44362836d008a159c2a281950e6206b40d7808b028e12ac2aa90932022208443c934d0c2253e426d817d06962fd431891bf0cbe10dc12b8e10872f01ac0228723097a00940e8808f02622fd475443718a8a011452a8195115213ec1b887f30fee1fe47d087e70f9619740d681af14ce051c05a88bf28de1cf45328a690bc247441dc88f70ce60f6c4c38a6a86e313ec3918a6f097a1a1453443238a5240e218fc06b0e42009414d804503a20494098812b011e02247548c7b17ea077c1d8874a8603011453384890c3a03142128ca5072e29a480a8a648537) (ReplayFast.packedGroup 6 0xa8c127824d0da22f7437185950d2e01cc03782e30c72051c14280e70aa60eac802811b89de4fa2073c71d0956039c302407385461b8c12785950d2e09343688bdd031e1514166924300e607a42d083a509b2136c26e84ef004218e48f380632762191409887f718223e8471881af04ca3a9208bc333049e093437186d10aca12ac1378201290e005426d906b0d2e01cc17180e7200a10cc1d5874e81cf154c3158f891a61026e38e86d117ba1b8c2558fab066e20ec1518243013609f413f80ed01ea156403786b881371c742b284ab27ca0a0c387855900be1a5c27782e3028e47bc05a928e811b53ec16e4073859a5452016c02700e6026c27d802d1692065c3fc87e7298a023408d81bd1461026e28f808d80e602345ce8027166e527c530408d80e6298427d87f30ff21f9c85781bd16d901ce04d808d022e009c039408d9fbe04d40c7802d001602343f987f7091218647de8f9314860c1433b8fbb01ce1cca09acfdf022f00b43f987f703121fcc3fc87e714b213f485781bd16c9039e339850501cd04261c180c681cf051c08b84c6811b2e540738a5880e71ddc590402d811a002c0b387f30ff21f9c0168a6124364e7c5f0402d82d2063c0b387f30ff21f9c039802d026a4e7c084402d805a01ca09ad21b001500b69a380270a8a439c016804f0c2501ce0b48167026a26743f987f71f7a3e843fa800b0a8a01cc0b894c101b251bc52d817314ae323424e808f028e4fb4099417389f641b428a89be82d3009c0b387f30ff21f9c0058a2324364e7c59741678a3e002c013816714621fcc3fc87e7243617c20b3c4fb0016154c01381670fe64a7428881692215059e27d800b004e144488587ed0ce6051c0b3829505be0c4c2fa8f1507063ac20b3c1950a8a1fcc3fb8fa1035e1fd43cf86bb04be185209ac0270a8a1c740b387f30fea3f4409a817314c250bc86a816d16da0d0c31a9077173905ce2a2802702ce1fcc3fa8fd1026a063c38e817313de267435b8fe1213a50bc1a189dd20ee273a0b9c0270fe61fe438e84fb001615140b980b121aa05b41a19077005a24541888829028e32340dd8be282e71fcc3fa8fd102e64d1c5cf86b70e02467c3189455172d05ce531909d148504d659c89c9026a2cda0b3c4fb29ea1c74013854502e6059c518811b16aa50bcaa18b1d068641da0b9c0270a8a20244e641698fda1fe45108b230f9640c463541678d76065438e800b0aa615142ad80c7198e1fcc30a87f50c2204c40958406828b4bb484d413784ca38c2084c109172504d635b919f026e2cc2084ca5717c2039e4bd903e816338ac531408d804e4a7a005c027253e002a041c55727fd002e04180bf25ee02fc0418eef0ff240c400580b109e2151404689e3037644ec529408d817e020c91e80bf0106002c0a7808d14a1020e00580bf02ce009c8db8a208017002c04140b78afa0422041c0270395002e05880b7017e039c77787f90fce002c17a8313079a1514873926f1482278c4ab400b816202dc09a800b017e039c77787f90fce1fd47a1818f09e2151489886130686020c36889e3028a22740b9867302d2052a0b9c89d17ba1ab48e885d702e629da0b4cbdd02be4f7c0218037251e34c43ae824f2011051605f808d8cfa1ff2041c13520ee002c05f8eef0ff21f9c3fb8f2909e21514450871d0d9602345ee80830112158209ac0bf01ce3bbc3fc9031031e1514873913b1482278c4ab867d0ed5039e05f80270a8a039c17a831302d2278c09a8545004e427c0a240e7817e13c4013854501ce0d6c2b687f90fce184c51988750da2278c5ee8a310cfa13cc3568a270bae05ce047875c81cf009c2a280e7026a278c0b4d0e7163d039e01385450cfa176c0a240b7816e039a046c35b0d962f7400580bf011a1d748ef814a829b00e401b82e281cf02fc07382f50626495c0138545028b439c50f40e7816202fc073813509e215142b687f9206244ec1ad80bf09e21514005856d0ff21f9c3fb8f290d960ac4013887521ce287c046814b0ce64d248e886ad072a289c2eb808f0e5a1a043ae878f03460512046c00b0d9600440468193067607947b1408d85460a8448382cd27be00dc120824903f634c49478603011a4e3a0a5c35b05be4c9417182a30542079449d8639010607e43ae828504fa17148ff4135804e04d2073c0b1017e13c42a280e705ea4f1c2b640e78dfe1b6438e922a8163039c05f814b031e02c47f180128163052c058818f017e3e8c53085bd0ed5052e05f80b1004e3bbc3fc90312276288a08dc02714621fa459540b1823602c209dc49d0be902c60739289016104d64348a31023b0c1492840b1817e009c9e480b081cf039c05f811d236e298a08ec0bf0372039c05f8027023a0764590411d804e1514511942f037a2c4a073c0e70237487c05f41138dce53e2073c195017e009c0738fa31465039e0ca80bf004e039c7d1899681cf06542a286c10ab602fc2538eef0fea1f0c20087f90f961f9c3fb8f291f423f4401387310d8223e43808a2b0c6245cca2a80f5144e05348da848520a102de0dc80be8163151c518409f8e460092035c1e121b1009e013809f03a1009e01391e901ce01ac05b8027207e1fe481887e70fee1f4c05881a11b3a027c08d811302de45d489d916f060a175c05f8065287214148e08bbf072a)))) (q (q (ReplayFast.packedGroup 6 0x1140d48ba8802b23cc866943303dd003603380150aaa007c446800d1192234400d88a5111e0724459885b20ae21348018ee910e5006e006801f002a23240338555111a05fa006c00d004e0054033838f0076051c43c8673003619dc43a401b80360054033838f0076051c43c86950ce623ec0068545004e007c2aa888d11d6102c206403b80ce005447d801f001a13ec2aa888d0076527400d87f912d2503c450403b801a009c08e88748037508c006c067002a155400f888d071e264400688e500361a541a3889710f213bc0a38d0c8037019c00a8555003e2234019400d803e003400d81c9019a085c438401f88c2007c02288db004e211200fc8b700ce005447d851d117251844224015803e00542c585850afa189401d80690bda01cc4a6895b129e178430c87231db101ce022857d007601a400f858b0c4a005446688bb0c321c8c039406980ce0d5403440738b0a15f42f684291db100ee0e88015803e00542c5857d0c5a430c4c788c90c3e25c200fc06700d20e3c006858b003615f42a9807301a2033200ac00d003e164c00d80150076233401388e7109e05c44c980b7298100ee27d858b0afa00ec14980730c5a22ec0cb87f90fce4f8485788af114e0c4c692887280e7019c2c5857d00e50a4e0338069071e00342c5801b0afa0a4a01dc06700d20e3c006858b003615f401d8293a18603342a980d18c4e1aba01dc0670b1615f401d80738aa60d1201dc027001a162c2be862d1a6207cc01d861f11bd019e192807301a2256c4aa867d00ce253c2c7857d0d32162c3128723205d034603983250e4615f4033858b0c4a03442c7869900d20e4c1ba8e5b1dbe0a4c32b86191dba21bc8b9937886eb01141ef40d1808a0c94466406788320dd41ef80d100e60c9402280670cfa256a1efc325001a007c00d8015119a19f42ba437580e60c9439183250b1e15f434c8eba81a32114039c3df11920f8430d80d10b1615f419286270b263adc039871c81a3162c2be83250c4e0f841ef800d00360344066854300d20e3c226849710b6116c45c40d180360034068858b0afa0c9431383df06e90f8619288cd07bf0c94005898f07be163c2be86990b16189c9e74325895a0114245832525d612b42458325017e0f8400588e523221d6c89d8896895b122c19288d1114a213c464448b864a01a41c7800d0726006c2c2857d0a3e02fc1f081c9019a122c0138871017a12b40c18497216217b46b044ad817a009c2c5857d12e218a42e3448b801a006c06683930b1612b42be88c910b6122c8ed87f51fa2415c45992f30c520dd2245c38f072611cc24581831175147e4228325001a007c00d8015004e23442ba802709f622dc4b98eee864b0c942c785930afa1564006801f0b2603dc31943258a3e232400f8015001a006c2ba9289116e164c4528eef10021ed4039832528c9147e944804512aa13d42c98845004e236c0b89161016f036405b435d86ba17ea28ec889008a21ca1bac85b26c622ea1a2c62728e90c9645b829310b5028609080a1233a492c1704297868a0a5c19283748a1f13ec1a294df052e0c963d587b30f3e400c2b6850f0a1a0c9228dc04f00e1145e126882a8a2309647098e190d56382a27bc61d09e72ffc0228af88997011457a44bd9222011445544a791aa396476d865b1da910762aa84ab251e36fc62180c90dd61b9c21a85dd1b310e46098812507221072248c403050512163e380d286bf0d7c710431f863e0fea037c2cf00dd119e2d68f4088bf40dc436445b8c360a34a13442f89fa13e4508442580662b12211ca3d16d63f3c58d44218dd60b720b3ceef0a7e287427d942f00e2059a206d1d11771102e2a2949f23a229e2203c35306a22a92201c0f5085d10065478a93284628c21aac49b23850a763488355053a27da1f0c8d1001626421edca91004e28721e6c997079326a40138994878b27140058a0487632b1c0058bd0874b361c6eb84b51bbd0e5e32a8e32871b254480082c086e30c14505436586ae2a5a19cc087078904568a788490fce40c43cc811486530b8c09f82dc864f1fe43f38a0d09f61b6a038c7f9241a01c2180c30109d20f241ff43019e3211c429b873685f71c0c2d5884885ef2c3415fc30310a10a3e194802d0d85097e5a8800b1545092e29890f90b9e1cfa0ecc5412a8506ee11c81088163297c51184fb016106e60b78760835f2a643ff8ad883534a2401941a3801600ca0ccc0270065064e05f819300162c6c5ae90e31479064e5048aa724762aca0c4c1671565061668f8d1b096a33b20b9c57b055505a65878aa318c2286a0b3d2b7156d00de01b85ba828b28649ac89c0826b11fc24a89bc82372c3450c8fc91615045e8378f5d0da5026e2d687068077009c0e5802d06b600ec189802d0016026c1c1812b20921e7416a82c91e92420426440e7a7ea1b440398bdd1275026e084803a80df0b3414784c6807700b4005835b19be48ac38e806f0076023634792f88077337c03986e306b600ec126824f0b2a1a5c0f38145264900ee03986d117ba1b8c2558fab107610743ae803b04fe09040f38558807707e4118909b00420b8c01d8f0080df1c7403986d10136093c0379081011a479c9de85590d2e0b7c16e81471e92046c43b408d89b641ac34b808c80e701a407a80b680df1c7404d81170666) (ReplayFast.packedGroup 6 0x1d84548414581ba02442d981ef1e92010c43c837b219a1c6c14a8145078a0a9c4d7800b13ae0afc4e542a7817e06d408d83cd02de0a9c29f942e854f1d844e0414581223d242d981ef0086423443c80bf0622369c20c80dd06f6433414a92cb0c2205141538ab3147a02f41dd42a7817e002c7778a090fea1fec146849502de0c143ca88150cc6340c712895d05e105161438901017a051477787fb102a178c36740ffa596031a048c09125ba15e42bb857b01fe27c496f80dd03a7074ca2c8511053b39e4100c6ab1d5503fe37a81db0d963c440418bc107023eaa048d0f50dea0dec7a4838101221b2c84992e9043502467a4809100860a9a048cf49054e23c40f7857904a6003c2d685770dea0e0438d837b01ba02440e49145212642ec35a872904024cfc10a8631031203fc3fa87f308462e3207fcf431fa21c0407f8b1e812323c40f7857904a6005c0078f471e9212a42d686f50702076c048829d094a1a0422d81ca853b07bc2bc85770dea1c6c06e838111e23d1c7a484a90786191c2d6826f042a094c05581db0e9611ac1fc84d92a920a747518cf9001606221e1c8f103de15e4129800f0aee080499f437b88b2324c1bd873511e10dee0f58009000e07b42bd857908b243d4155835d8d963c7495c40dd9e921e7438480dd08b2324c15340dd8e120374164835b21020e0c81340dd8f3a3d24384887901ba001c01f82a726b60cfe05f831192424c341e182571b1a12d470742a790f2086a06ec38301b9086e03f80be83a751641bd8e20837b381c70086ab1c0905b6365835c82d31b2c2ab86fb08a21e3c1ac41499e921164649833e8237275c01389b0822b050c199930b054d01fe98683c304ca36a474e84b51d6901e6594835717a5012e7528dd904c638c2011cdbf1a6202944458f8901aa008c0208121025e012c03f80c71bb235d46798d871bae0e0c03c407f9a6236fc44580b500fe33dc6f18115023637440c08a4f0912292208dc04f16b212245ae41158512371a025c115009501f696881d28097031c68a8da91b063a9471a8e9d0706086c02583d50b4a0d7c0e9928300f904561318d771b2238bc6828e31063601e603c818106bd03de304835480ff34cc80f8d88805f03dc0b4807f03920454517802f060a427c05f811b163605bc90d8b428237072408a8a2f060a046c189871d1cfd045603f802f205a06f2017c11b143206f403f81c915420454559831102da179c5779439005d045650c831306ae045203fc1c9151e2634585811b056206f45a88fcf031e05b4281855f060a0d5c2809191242e486495885150d7e1af441281490f921ac4359859900fd0036006851681f7003407d4301801a0c02125c00d0495020e0068082829700340a54097801a025a06dc00d01b512f60068764895b003439b4497801a14aa249c00d0c1d122e00688fe88cb0034249445b801a545a213c00d084d10ae0068892885300348e943b7801a0eda206c00d276d102e006875c881300348a84401801a4e2a1d3c00d074d0ffe006919887d3003421543e1801a418a1efc00d1f190ef60068f628747003487c4393801a426a1c7c00d20d50dfe006902086eb00343034365801a0ffa1b1c00d1df90d56006859480430034010411b80662b1408d81c9154105a60e480f7037a05a41b1835508010d8e07b81bd149605a607b81bd02d20d5635b867a82d306f40b483050fe61fe43f3800b09f61ac4339900f18c217c20dec355186e2c3c0138b551526002ca4f903f24362f543fc8c1f122a06f45c743558e3a031c71d861b0256241475b8347a486412207bc71d0c5603dc3af8eb681ef0d1c315871d03923adc0bd8c6101ed0d1e315871d288230b21a2ceb30ca23aaa1a0c57f27950cfe3c1930e864b376c1d18e3286170d94564421984020862149c4e909ba4492133c2b10065096e59e80451539085e5fa8bf908fa30120eecf0322ad06a6036871c8337322488d8c54832f35cc6b684b51a5905fe2a98f39099103de30d861d169103464ff80d108fe120c4fe40d193fe27ec24a8c2080e741cc07b406980d201cc0688911110a0c2c45a8027227e2362039c19b008a232c0bf8073008a065a0bfc19b00e603449fa8343008a077c0f088cb0352233c1a086d1114605fc13341a9a7ea0d0c0ef81db22ee150c82686111b7d066e0d4819b008a0344467884f114506a602281df03c206a408e88b08337066c0d4c0d100d2143c25e419b81a201140ef81e111620d048e388a2832f1e8c458417f83be07840c6819b067e22c208ec1a118fd034603487e4816f077c0ed928e80e712f4034c1df03b636fc03980690b223ce4392407380e601a40ef81db1b7e31bc0ed81e106fe02da039c07303be078419b801303b6077497f827d16ee03d4232886518e212544a040b78dd62542039c1df03b636fc03481e113461bac392406983be07740348073016e004c97f80f504f902de03991350b1a077c2bf81e1124e189c1f4407390f6077c0ed807306fe0c144a3407383be076c637406990c2337c487807311a601a41b1892d077a248a034ccdf121e21840ef81db03c201a2039ccdf121e21840ef81db03c20d84034c8ab081201a405e8b2d04b501a643081df1156102405e8d3c80cf00342fe85cd21f2165433386f68077149c3b1401f801a077c403401b958a)) (q (ReplayFast.packedGroup 6 0x2cc7a4805506da03c4781863d28de03cc013863103b61b44a8184a312c60474006878f09ba05a4226804300fe1e5c2398aff160e03844b240b38166015208ec0c9019627c40d084ac81e7015407980b3823a03e4059414985d237e208ec0550d8a155c32081db023a1bec2db84010ab207cc3a6866b0bee23c42518f46823b01542ab836d01e23c0c0ed85b306c6122c25786eb2036047493f83c3085a336a08ec0550d8a155c1b680f11e06076c2b381e5092e53e41e68757004103ce02a864103b6159c07985570d8a3d2408e80830df6406c2578459211a0e9ca82824329f20c440458b04823b076c2008e5681e701540ed80f30b661c8c24540f380aa02ce391836d03b60edc2d685de80df1124097845080cf395472686551ca1015628a814900ce12642079015004a3aa41e7805480cf05240338045039214540138c0f00de076c60280f101662f6c012803902ea04740798a6c823b00941b28131010a085c75440f381e236146638195008a047435b855f0aa20d0c231884707521f3c5fc845701e505d6078817702ea1024215819f28ba0d4c14840b3829203c40338027008a0724602806f181e1adc0ed81a106ce02cc8c38191095a29b426e8647008e00e41d485c5299a2fe20a4c1c90a2a019c0228027181e3ae408ec6310c6e0bcc602406780de0724033863105e60acc2548543023a127428085690fea20047e887b5029218dca318a1c82933f34581411d8a2a019c31882f3095204742638ea8823b01bc28a80670c620bcc25481c9056610641e5811d08fe3aa208ec1491605019e037851500ce04720a4c811028b53a4a34411d8c363ae475b80f98b663d92079c49d1d5101be03381c907762c2c1e28ae480cf019c14585151c75019e0e4806715c6066428a806f0dea16cc01292d3259608e4134406f80ce072428a8ae305b21a540458ae31b5e053c5364067828a155c0e485150832009c573806700de143428c86b50d822b2c0d08187206e052456f820308fe03cc07c936b24fe002401c811d10f2112c287938d030a0f2c24e84691ae104760d0915718fd03e60138557089a1bcc24e867323a22b6a079c74d02a242f2037c0670aae072428a81db206e0524037921502a215dc2bc85ad0d5e191c23a406f804e1f0416840678392009c57381450aae145403386b50d821bdc56582cf0239019e0e48027028a155c28a81db03ba07940f382d1093203cca28840f05de03bc26c84e700ce03e4125406785de13642079015093203bc0ed80c900ce10ac037875885a313ec57382b315be1c0423f884b109a1f6c80191db0ad6259428583ff1f722b6a033c55703b612640799451081e0bbc07786af00ce1364125c24b06ad07762ab8f49155607743e0908d0d5d077657382b315be1c0423f884b102a0b420a2c1dd0a6a051428a855700a600920a2c1dd0a2a155c07881450d921b2c4f885170dea10dc09992d300ed145e29a85570dd21a5422895270eb1077628a855701e205142b386f90dee0b3c0ee8cc929f107760d08367257105166678007028a1b2c0d083670dee077419d451583921c8217ccaf315da284417c8abc8a232bfc50a84c51581143e2258ae315be2b6c1598e8923b51406579863715d513a62638b0108fa2bba263c48f08fe2baa260c663100615c2254cb0d0c6e2c02252c42f0ae111d60978ef0889725940138c068847160420883e0879b03240cf945c878b20fc58743c3807e00e409943bb808a009c606437b9c5a356c12b8e0c86af159c95f831b83b600842158047089501be0ed839300de41ca183d3e30c590bde7d793488427084c6f542bf88060a02130c2cf059a0c42110d02705960e1210dc4c70435081e2e180cd077a029419e41b998fa321412a8c6682cf0c1c0528dbe82274c34470825912da3a7207fc87708bd018603086471c820dca030c06101f609f2060cccd1eed02f604880ff1b8602f405a8d310636388411082071e7a3e0c6f540bd812203fc05a928f1a62180c94480bd1c761bac3738cd50392062418d82bf1c4102f605e80b50122202c9478d3125ae059c3778112817b024405a90490d9603fc944835b1c5a0d5c05e80c10d060622060c091016a4a3c698928901fe202c96b86ef06b638b41ab80c1017a1b2c199853b15662abc24a842d1c6103fe05a809110164a3c698928925ae09840b386ef0dce03fca7c832b1baa06e417b828d06af276c1ab811b138d0bde0488d310dd6377c373928f0c064a240e481890706373415fc2a7001613042fa86ab1e790a9e1828a3c8373024418183831b99059e05a8091209103fe05a809110164a3c698928925ae1bac37786e729f21a0c0b3876d01fd059e048838305b903fe14480dd96222d74553942316bd024606e80910b6e395c34a8f3b25ba03fc3758c1d02ce06e41328e6b07020b9474841b9983a1dc41728e1c82cf02442db92dd1cae1a5479d8d5301ba024407f86eb0b6e4b7460e838105ca356a07fc0910b6e03fa0a2d35b1669024606e8f4906f602442d9908d03de4334003804310f205141c280bf06220cac9ad414581ba02442d981ef1e92010c8468879017e0c441bd90cd1b4e1c6c14a814503921f040b3818900162e345c184751635059e05f81b9001614fc0b3942f149506e60dc82f7154106e615381b9145d0a9e181885102e2) (q (ReplayFast.packedGroup 6 0x315c1f9840500621ea43a18287025e0ea2143c4ab134e0b0c01f849107960d0c8bf82870b6646fc62989490502133461f42c389222f0210bc7bf03b9066e0cd8217041a314210bc19b041a311425a8c4e83bb12ac26a83f512d6138c01c928b24fe077410b807f0436022c1e64217842e133c2658c4505863142271c4d509be0fec2d683f712d60fd425784ab03e64114433869f09560fcc3c08328899f085c62e82c319c1132e3088265042e31541618c9087eb137c26a83f507f612ee2d6921487eb124426f84d51c9e0fd409680d289230ea424e852f0962137c270852309aa124422885b309760fec01c92cb083a021c1178c7d003e325c263c5d50a66138c13988ee897716cc20e8c7d192e490c2f4809103de4f44003935b0dc61c8464a4499997616746424491875210fc24e94d5068511f663e841d9896095c64243a989be13541fb92d307e90ca605f8a6b008a285a190ce1304ae38ca0dec4890f7104260de8109083a18ac94785b303e600e401286ef0dd60d020dec62b0932042420e847d017a0c4c25d84c718f60e04375833712420ea419489eb037a39743558e68837b0c844958e170ca206f2194c109083a11f424c80b7251e16cc1f283a3017a0c4c63d86eb070212ec16f86ef03ca0ca409e8490898f042420e847d017a4a3c24c823118f60e0413f44bba51e0b348a080bf23960986130928e8933042420e928f0b6646fa23ec41d021211f4245c38118f511f624591bf0212126423e84a99ac219446b2447d82121074481862b08fa024424591bf0c52076c6238c7b07061bbc3758f55068249fc13f828303f206fc1144499891646fc315847d012208c420e827e891716cc23ec41d02124a3a20ec6030212369c31485a70b5e103666a8f3d0d5641241c1829887a3384440c8e30875f07cc18981ee86834a3c1e8804700860cfa194c10912063dec9b383e5251e16cc1aa86010c563d5447484b1017e472c86b831084530ef405483df0452069a0ddc1bb01210426069812b0211086626f8462821304242d991bf018e00fc8b38bc103270e04141410987ca18ac08480d3191e0ca461d8603220e0e14314803d0392169c1d78521049208640c943298c5623b462181b918de1bbc37386eb099e1072115c22b19e106a66df81a90b5e1bac0dc928f18860d04315929308c611f41948f01081a4a42194d28f1b7e06a4375862b087e31c4634832888fb4a3c6df81a90dd618ac21f8c7122d217fc949847918d206e4621891725223234780832986523df20d4c1a90395118e23c8f550fa218a43738f76883b366494783a5a7be0e920d4d28f1b7e06a423e43dd883200ba0d4d28f007a0e0c26889470256051c0dc8c431b7e06a41ee841d08c50f7623c862b0dce504a194c64f0cb638da0d4cdbf251e11e401e838309a206a419482dd00d6251c090812b028e02d40dc8c430546118c37384cf088a403c2158083200a13bc03185cb03fa0f72231cdbf251e11e423180b50c564a4c222900f200a4e3c277872d07bb3df478a83dd0bc60a9a1eed1ef010106a69478dbf0702122c7b883dd0351122e6df928f08fb11d423cc6ef088e18aa0d4c1b9251e310c80f81611ee204f420e81a91eed11d69478d99074b4a3c05f83b5261a238412a83a488c74a3c1c1845d856225447b982c088b31b2c103445793ee002c4dc444b82860aba09ac44b026a120c58043a99d2a0ea4738444d889a11f42478bc4889b2ed423f8bb0889704d44e0442f8122490a00ac2530af2162400a4423a96614ea031c4d909ba018a205c0d3019a111c0518ee50dce1f421ffc5b3008607ba1e7d293271d0f360598aba83d7180c736417383d607b40048172876f0edc63743c5aa3e51f21ddc6cb29fa4ae21dbc97d02a231ea1bcc34d06f21eac3d98fd120064a1c7e5436f84de36fa059c04501662a5c8e38ac481670dbc0228a0b158a13f41db857110021ed405993b8876f122424a848f08fe2afc4d98abd20962b021d4c6ab1d1d0e9e2bc8422801b077c006438d85620e3212fc25f08b9039e1b480e6874303b43ab42438486548207bc1df01ed048e01f812280d701ac034437f83c219ac1aa436597ba102a1abc4b108f10d0e63e8c8505e7096465d42d183be16042c4860307410ace478924b1b7d0a4612680208497175c882410d859a4daa085cc671976098c64240e581ca3444085810d19d5041e18c824881cb041c07242359a2a34141318cf28453050c16f4223804e2aaa10bcc490efe329a086c727021903de2e280f683bb08e43974119808a1a4c559411193e6009c4db410f83f20082085c11102163392083c10f020d0396691811901c9064625d8191044637020ccc43b1e6d064611484ba830f0e3ca434177891211fc2658176830b085c02284e882ef122423f8bfa82eb3d542d8862c820f1c9c69181071a9105a63048252823b2f6c0228ad481e716b490a88f081d73a4470682591c59038620480eb004102ce17f8235141d01be05980550c820db407881db0ace01bc2d980f908b215641bf81ef0aae125c257800529f2334a037c0b31e92015431e836d01e203cc0ed80e1023a032406584ad0a5214dc037411d9e9201541b680f11e06009c478844d1e8e094c239849d00de001c366842f0a7a155c0f7815f0ad616dc3fb807f1f7a2c1ca248ad281c3) (ReplayFast.packedGroup 6 0x111c02c8f7f188606e43e88f7f035231a41c081bf0505016602c8167034206a202cc0230dd60e04a559168806f3dfc19a8f768047008c08482a90956154c1c080370ace072402c928f088a366401e8917200a47ac29c916a80b300dc0e483830702008c08482a9201e154c0f08167044a01642649005027e13740e380ab04da03f48c2839304820b1415540378552008c0d4803700b3059c30181090aa612ac2228431086e4b6429d86e7128900de01181a902120aa42a984c9027e19bc15480230212154c80284d7099204fc0d4816703960e0c1c0900f095607840cc8f7729f2053c171835f026600dc0a68391012a01641428ff308190d7e09f81e10806056c77142e3827e072c0d4838300460424154900f05461e84099826d04820b16668840c8553008c08481e107060aa430182c505320d7c171914509a24d6c0a683350546103480480830b96090405e8371054f0a9c005830514110dc61448d2e86bf0a640b082c106571f140058370858b059c0848447086a111421f845d1efe0cd449982250396032c09584d105c651c47bb909109ca32cc1fb844c844b04240b38f7f066a029421a84470ace072429d8357233a12bc11242a9804606a494781c9100a0e92112c2e30555059e29c852d0a6614a419994f8829f02948b840238706008a031c2c51bb9008e6df8d31014a018c0b385571f12034c16082e30045018e6df82a906560ccc19a8d31014a042c97081e1029e04fc01e919d1f12008409581210832110c2688553200a136c031826f23ce00ba10fc35f044a087a0a7c10b25c234c420085250866132405f82c105c6053c1d8440185c60b0408592e10a761004202800b004e154c01181ca880b282c56383050c3639e2200c7c506bd0aa66df8d3113e2162415441539c7a054c32b864d1d7d054e0a98ebc864f00e493f4175903e05d214dc4fd20690a5e20988e8835f13f414b415582aa022a000c7a90e8600020a9c6511d81030e0618ad525122b5c0a989b509f612548ae87f90fce42bc9f08aa91572013c193415381862b54506850325122b5c2a1830502a6218c9d8877715520c9c55c415381864a2456b82f50a860a6c566846f15a211fca6d93af009e2aa2061cad5018626d40e481ae81872b540828153141a02fc3bd8acd243626d408480c3159d054e56a853f09f626d4506945b26b2054c554851b15710fee2f084ff27dd0fd6507802714d90cf641b8216801b225400642bd9d0a368415e8e60845708c42e9420b9ad2099475b41f783420d9c5ee800d067900c61e98ef10caa09d41378d951afa371c6f78031041601442df8e4503ed064611581908793194c75943af881210a20b2c161014a3e242a9803d294e0594036934f06d216ea1d4c4db01fd0e7611d904487130a047a8827c86732dd40228ab285e707847f742d98bfe1b5a168c18f0357105c79181aa8587388415b8e1c8523076c0ef8dbe850f0b84a6982ae847310fc315400f86d24fd400788550e2e3792119c65b2619053e30d867d1d69003e0e8871f06d24fd4a438de508021b445ee814f03d216cc073840321ea003c25681cc829f0da4a4494871bca4fd424b8401029e3f1437185650466093411c8d311f120c7417142398dde3e042d88239101652dc0e64239825e3e2444582e107f20ccc14f8cb11afd08ce0dc928f00be1c520a7c1e706d24fd46f28497290e52243688bdd029e08cca8181cc846709bc126879b072207420a7cd311b7e034c097826f029e17ac14f804a844700e43f5421783be093c0c3421384462dd2106c03f075d07c677282b283af34141098e2082c738bc6828e3312ba37aa0a7cd311b7e222c12241398c1217f46df40578792072a00fc0570956472c00f83b5042d007e00f81390f7d007e02b8047003e12ac8e584df09aa20340f8823907fa10dc6098c848273015c0238163003d021e4a581d6803f015c7a4801f0db2015c106924300ae40dc043820d008e12ac8e585b903b612bc25884d50f7e10e4052802104660ce2043c057206e327c04382cd0271021e25580572396137c26a8231045e25bc1fe84370245007e00f829100ad007e0a784df09aa0ff402b80470956472c2dc81db095e12c427085231e920a1c043822f041a007ca6a82d1098e0d520a7c14f05860b6402b84ab239610e43df42c38956015c2dc9456829f32142558057029e0b0c02381f105a61efc1da83eb0b82171402b823b0b7217ba161c057008e16e40a783af0956472c7a4828703a1053e02b814f052312bc2dc8f490bd2083464b823381ee1262106c4ab18fa0d0c1da841c829f0834a3882cd0466053c64f428789be135424e93848467076c02b84ab2396011c7a484b1095e0abc298852309aa1bec1da8437083a0ce41488c7c829f12ac135845509560bfc119800b050e053c54742879306317a10bc43915023212106c057206e0b7c023893e83bb30040228afa83af321465f8653196104e64bb8c9a8247312c2fc8c8480af015c021893e813b08c496f4057990a077410b82cf0246083463e828705e6076c02b81d7211a4b4c1178c57195a32d464d8c5318ee00c41c48139013a0e74645428789da0772106c20d03b9048e0ee8123041b0b0c3df412383ba085c26a84df07ee0fec10685b703b6312c1a192dd1296048ca8342179986321465682170796))))) (q (q (q (ReplayFast.packedGroup 6 0xa475980631bf20144101820f04223454755865326da3a92028c2a11b06014471a80291d6649243c287510ca63a9409782a11b06041404c4063805208ac0864029805237e4031822b1d5638d40148df904de0b8c478406380520dbc6fc402981c600a40978d3111e209cc74882ed05d239ac73c82c9073900a607182a1005204cc698823d0e8900a675282011b7e09cc748812b1a2a377401481391c6a083c07185c50542360c0288105064201ec39d8f57245215cc176807d1cd60aec15880631d690aee2d4837e80c7377401485a300fa018c15d8da91ee639aa190c3cb07aa3cfc74e42018292038c6268e791d6e1c8438882e91d21038e7558e350542360c64587850ea2014408282e30133358c04c80e3036a0802171c12f0cb63a92150c129024223c47528e3504ea0f2214ec04515d108060e681499d6e0e0c73c83811d22052469882e505d239ac6fc878f0456080475a41499d6e0e040a482e3053a0a82171ceb707023a441c18e7905ca39ac01194d5053b048475b83811d220e0c73c82e51cd6008c0a4878f1d6a0a14115829c82933adc1c08e91070639e40a48eb707023a441c18e7904de0b946df8e6b04561e3c0e942a19b7e0a8414142a9860a28720a5c14b1d6900be19b9243209200bc19b860320124a4c3158359087e0aa425181cc8553129c323878d039900be154838505a6042420c91450022412401e919d01ce00ba154c33701820e0c92182dc81834a34060928f0c0645a494680c10dd64122060d28d0b5e00f415486e90de203041f2862905c6180c621941285df02940518c4303723dda060c2a90dd21bac17784b1027a0302177cf7120c24f7a154d28d033618ac8b48c430372111c2ff891718de06a415442e3895e06e40ef860306a906a60e481a8857f161c01e919d03fe0afa162d1a511d10aa63918c6e854300fc8f542978b52036c1bf833a84cf0abc2c4825284c315947a3844b0a7508962e6936484473d1c81b85f708a2029498e4219839a01540e841f59c621e9c71b41c789b647920cdc5af0323180c3134183848e07ec12481e706ea0d920bacb05238e25920b8c04504f2471c577416d93e234c20a7cf47084505363248e36829738e41328d6682870d647a3413f985618dc61040f391e236fc01f928b01e6074a08fc11f0cb20e5a08fcea30cae38c2086c3451c69039610682d30b41037e37386eb05be08a414b839281b312a412b86511c2d03361908d6081770b8403440a98ace111c22284ab1b32401448b84d905dd018601f8ca3039203348a282de80af00fc2d9840a806301840a1802300ae00fc0f080a3004214e40848031021a05448468ca30b8607240a581a680c3015c0118109006204342238d99088a16cc05f83f308c61594030810900ae10fc21a80230b66158c054821908d502a601f87b680c3008c02b803f0f6e008c084803100ae01840a8908d194604340f08f7f066a052ca6a406182120184054862107020dca054c3dd0211018638e83810046015c01f85b303c211640e594470ace118a02bc023021a0424018829501761bbc38d8091070201840b380a9023e40dc93f88790012000c05f8c59027e060c297840f0556160c79680570446175c118828501b202fc072814d0016037a0a6ca190a224e3450e40e587e202fc262832b0d6620bc8018f851dde44ec56240578122000c01c8f3503ea09b41e180e508ae17843be8056827f10b41dd411f815202ec3778023021a01840b38381021218843738091006216cc0f082c903ca0a8c1508355023e04fc08180bf029a066c0cc414d829e0ebc0a581ca827f10c421b881f11d2007c8ea411f821a042426b856709ca0e2c05f8c59086e1d642f4877307f902a605d86ef0046043403081670702042431086e701221c6c0188f4726b624cc00b80ab202602fc15794470b064244a7c86470ace0a1411781cb029a04ca030c3810046042401880bb08fa240c31086e701221c6c377834124fe04fc21b881f023e050c0f082af0b0602a40cf8061004102a60d380a9039604cc117827c823f11f405d86e71206042401180310dde0d0493f813f103e0e0404881e102da047c1de414d886e316209fc10304c202fa05dc13f004602ec08484411eb6024c92185ff120611f40ba8143065a0aba09fc02301763d240238109088207847ad8093248617fc481847d02ea050c15783bd0342047e1d081ca823702fc33e825f02e2286ca608a8e822b02a414140bb8046042405d8103059a00c405f92430621040e2a9863e8177024c05d40fd8016099a05dc0230a1249fa018d28d0cd60b3c3759481206e05fa011c023006201669478d310c06316a018c031021236fc05280d50082034c09581212a8e23b41c18381004619ac05d85a901ee01641f4824f055d016648e85ee80630e0c1c080230cd6078420c80591b7e4b8408580a501fa0cd41998443087a012c04a80310b5203dc1bf85c90b961a8c1428121023e170c8ce82350482040c2fa8c8d026a002c10f811b09062e0a018c04b1b7e029419280bb233a196c717859b006102ee192804b070602d40e4812b046a02ec1fc83d903222ab45bc8a39162e37dc27e818123dd0256208809481fb01646df80a502164b841c180230cd607847a389f1083e52cc08a80958af214ec1d385530d31016601186eb0b5e) (ReplayFast.packedGroup 6 0x23c47a387bf0dca1bb434682910702160430480d701561aa40398b2502a632ac0ea853b034e05041f382c723c6356c062813f1d25035e47886090522035c592907304a2043c14240d782a608ac14240cf80d201b41c080570f6e033c054c0a913e1033e03486e50dda1c6c1c08057068603ac59281c90ace07c2054d4d50c1204bc04ac28504563bc2036c06907020e0c01a80571b7e34c49708023214a3d1c05a89f10c16025416d806d2512109405480c301830d4c56440a9834623a40c687d880db015c03480950292008c1c1803500da00b405440959b7e34c44f8860b0b120294970810b05220e0c01e919d1f120724a65814f012a154c26840a985b601de30d8bd080db015c0a480691b7e34c40528023070600d4036919d05b6186c563406d80d2015c6df8d31014a27c40118291070600d409581c9046a087c147840525da0b7416d839326a501a602b806928ee0522034c05712fa1ebca6a812b018d00d602b82b1029201a406383b71c761ebc13189f1006a4c6c6f04069856201a41c1806d1b7e34c408592e100460f1c4a880a513e23e248ce81612966162404a812f097e1ef2036c38302920ac481b806d03e64a2c2bd807726d20ab43b4801711e2516406a80a18226217405f4077856201b40f98579251601dc4f894590586096470582b71c1101de60e814b05860adc1328d5280db0ac40038009007e010c4788c1d04a61624156891304ca0822030c3c70182254202bc06100ae01b47bf834680db01b4030810918f610fc03b406d80c2015c43f806d18f631bc846803f04620782036c0611efe412496980c680c3015c030810900da028422284470e3a3d6c2ff80f907021c641d49290814301b47ad85ff0b66064494980f90702042438e87192522136c2a980ff086e1f5c1e881f50cb60332036c031070601b405085b30322024c08482df206e05fc19f40a18b6606440368f5b0bfe03e40ed804307fe02a406780a1039200b42d9819107020ffc0a3847d12063d6c07c838302b206540c981bf1eaa14f40d6876f108209fca22822f056a280a050c0f90b6606447ad85ff00da0ffc0ed80430152033c0a38381124211f4481810901423d5429e8553275600b41c3846d0235033e1c0837b07a211f44818109019e028440f80d70d4613a409a808f0e3a4d2c1fb40d789ce1c6410040cf83921e4c09a40a988fa240c1c08109033204f405081c9037e057c180915a81430e0408a94ca80db16cc0c880f900624854050819280c300c41c180570212018494781a9088e2014049806d05ba3dc423a406d8b5e030416d869a80c300c41c180570212180c7bf935b00c2154c21d84411a6a402479e9169017e0b743d2823280c34d6c0578f7f25b2202c7a38031070614ec0cd809305ba01b416c40578212155c05486e700ae006c7bf935b1e8e202c96c80d680af0e0c375871b00620e0408485570c46033c06f81c900ae07f41bd40578392159c018921500c212ac02b41fd868249fc16f814703fa009c061821186a60aa41ed89c502de0a6a0fec15903770d4c5488787140905660618a5f03662eea06fc0cf0dce1bac01883810706037c08485570c460dec90a82df195232ac48b81fd0211037e375871b02122c94100800b01be547493f40df8e362c94100800b019e02441c186eb00620e040848621039606ec37582df02b2079403586210742037c13e8373045e124a100c407018507f621a8937019217720ddc563120602841b940cf87061bac3738031070204242ab935b1e8e001c00b80af24fe0b7c067815f11d232841728c9c819f32a465594f8815304242ab80cf0152333c1db800726b502a60848557019e0244054843f037507863db82808377031c71d8ea9047a106a054c1090c46155c06781db00f602440fd81bb070a31ec13980a903c22a1c25341e18212155c0678091047a031a054c557019e06ec1c28361039502662ab86fb010600c4338407b8aae0e8c03d868d0ded01ee1d183632165006e03d801a803b0e0c0188420803736fc311801b03a231bc37586e7003a4a3c21f84450196032404c80a9201e0fe404282f3004102a600d8dbf0c4631bc37586e7251e07442ab80a8813308dc258809908c50706258819d08c502a606480cb087e08dc09081b918e2118c04c81e10382061421f80a905e61d2a0f0c1a7030a12f4a288f5127e905762f0810d97f2009c56d40e3808a009c602401d9b7e31bc37386eb03a2006c11b928f03720bbc0658f77003a026421580e30bea4e3c1c881fd0b8a172407081a7057e0b8419683a081c71bac065801d0dce02642158445201e4f7c04285210526473418e4099846e04f41ab82e0803b00749bd809900d60b5c0af407d8ab201f205dc40f2509006e03d8c6f00361c8203dcc6f1b7e155c37581a90dce4a3c177919d08e9006e00d871b18dd006e362928f1b7e0bbc0dc843f18e201ec05d8c6f0dd6038c090801a81c7032c2b28f7700d2038c0d3842b02ba0ae4160832d07420c5a071c357027a0ae205dc1cf00f706e46df85650d8a4a3c7bb95030c4201a4311838f03823fdc03d86eb06320e3200dc01b0166123c23f946d174102660f080ba80fb0e3c1a5407b879a02cc0138ba8806f059c01b4063a5020304a68405182920744014c0291d6638d40288d310ca604bc75240519c6a)) (q (ReplayFast.packedGroup 6 0xdd40fd827c8143026401f903702a21d34a6a924b01a6516436f80a08177019c76686571da1026604c871b01760054062c4a30395025e1c1809681331c7403cc0170122076c00a803100f20e0495c81a50d962f741ac83370626278c127809921160e440c185c508ce45cc3234099802e02440f28015006201e41c092b90d961a0c23281ca80f3005c03c80908063005c00a80c5012207940f382cd0d960b3c04c8031059248aa062c017059202ec16780c725a609a2061c35b002902ee38e80bb0e1e00c400b82cf059a076c00a88910c8a16e410d80c30206141424f80ce81771c7400a803111e20cd41c08017059e0b340ed871909b6093c0c385b90435015e250805680f3275400a4017817602fc03c80d1018a005c3d740d1a06e524c1e28311248601fa062d03726d6490c7ad86a1062102ee05d87af018a0f1400a80bb11e2031419a8381070601e481b878f02e6132410d85250aa6136426d84dd0a0a1c7438c826f08ce09d41239187039604c4019846b053d031605d8017870630741c08016817701e481b810926d6024c0bf4079a06e02ec193936b00f221e437580c680f302ec93f8009000e04242ab8621002a01e41ae803126bd01e60488003017649fc0038079070a07ac1db4079802a06840488003017649fc004800526d616cc193810913c61b6481b81db070200c43758337018a034403c84b881a30af46cf8e7d1cba055437e40c5802a06842968533031a000c4f1832b01a2109c3e081790a0e4ddc123826f01fa0aa4288863705f2345c75683d71d3d02ee048801511e2031405d8333065e025a03cc30b001601e2068c0bf12260a3495089ae819f0a7c01940c587061f8400140c3817e3cec03f40bb802a1b2c81b80bb06761e3c7888555017e502403f40bb87021eba058c26500a102a67ad92430bfe1804481847d0a7501ce0288d8d04b23642036ce0b04b23882034c6ab0059015e0688032806b014430e802d0cae058a019c051026e357a016cd6104ca38ca00ac06900da015c00a88f1007e1edc1c080eb068600cc01a802d029205ec0398bf117da02c41a8827d05062d44115870b0392047c159819f087900d6034806d00ae0054478803f0f6e0e040758033070600d4061835306a201cc5518ac716162c3c0e4868704fa170c4e18a1b09f61744038945a802b01b4034838100ae005401f80a8802b005403483810706015c04bcc1d002f052406082e51aa6099470e401580d200cc38e80690706015c00a8267014a0abc2bd806d000e07bc33682910702025c00b40738c36052200bcc1d029202ec060401580da18bc7a2806907020e0c02b8017001205a400a80730f6e5354142812f04623bc205dc2e90692099469c40b1986e0d4c5f6407380d20e0c02b8c1d002e01b431794b3054a511c019871d04c201cc2a981490c3a186c0bd802d15f501ce0198057017e01cc0a4861b060a2a3a039c02d01864f24135403380da01a41c08057012200cc7a2862f2a0a079c0f280730152026433780170cfd026684986fb017e1e2403f407380e601a40368091006618bc0f2805711e21edc1c080eb03ce3d1438d829104fa0a0c0fd82250746026484980d300160724100407380d201b404880330c5e079402b88f10f6e0e0407581e7288e3d1487a871b05222c9413e8567039212b40fd83a3288500ce034806d00ae0e041c1803300864a3403988f10f6e074c115827c80e701cc01981470162065483a80b1018a01a438d8383164a07240dd40b1818a01cc034871b00da02c459281c929aa033a058c06d006602ec03980690706015c00580b12126307436489f08177010c05d40cf964a07240d9830d13d902c603980690e36009c18280b0818b01a402b838101d601b4019928d0522031412994b30b0216240418bc1018103160348057070203ac05280c182921dc41328d5a80e700cc034871b070600d40618073158a2c34360835305f62862039c06d008601a41c08057018203ac03980bb8dbe4c72039c06900ae0e0406080eb018601b494680430e360244148838303ce031406781c909f6415c82a884d0a7a400c37d80730ae20e8c0558473037a02ec09a40cfa0ae47dc42485ab140d03160628aa5238a1dd42d58a1c818b0724a6a82a918390306061814700d21c6c10081c9042100ce034871b00da015c1c180350066031406780c309f6030416f80d70ce602fc29f8eef0ff21f9c35890550551033e00585450aaa035c81b81b710f2052428280f30ce6187411191d1175d0316019806900da0e0401a8057018a009c06781ca81af1a5416f40cf82921dc413286591ab604bc74640c581221c6c1c180c515920b7c34a84fb017e3bbc0388a1c818b030c1c080eb1e8e024406780d7018a02a63db80a881af07942fb81d9157d033e29e9542818b0e0465580c301d63d1c1c180c525161b943df853b015e01ca062c2df206e088c43c94c7101101ce07594b3263a424c05f853f2a8500ce034871b00da02441c08383006a015c01980c3158a2c3416f81e50d8219cc37686950dca033c05f88f10f7e13d47a3835319561c0c29d8849015e1f9c0b486ad0bae054a019c06d012201a438d83810706015c01982df03ca1bb437280cf11e21efc7a3807304a602bc29d8567164a32aa039c06900ae0e0c38d803305be01b404881e5019e) (q (ReplayFast.packedGroup 6 0x1c8201ece311a0a0f54717403b8006043201cc00306da238c38c403184de091a017c00315ba009c279402980062fcc244848f05390086001818480270d9c1458e428017000c005802118f5002e00985b700164b2c01280030026002c7a485b703da02dc01185570dd6114439084971e8d008e001872280270164824400b8006004c005802191e21bac39140178006073200ace33029a3532005c0030026002c37687228017000c00987230006004c005801103ca0b548d285b7016e1bac37287210246125c7a3853b08a2113c05783b307d6549c1f6824703f200840ce81ce8027000c00581e5234a16dc63d87af0322155c3748cc929f2000c0fb81cc8023000c34a872318f6490c3d7400b800616dc94680b7206e4a2c01c800b0022154c22f84db004a1c8c37587210d1621541114011a51600e4012928d206e002c34e85570b6e1bac22882230d3e000c335872106d20d62005c3b711e21bac049817f28f1000e06180150016000c018833700f2490c00880150016000c01883592102005c2288f49012e41da008c013002204240058003006200541c28709019d004e001810902460054008800b00620d6419b908100f2005c38e86d110762f74009802304ea026c77840238212000c019800b03b6015c09983c3004203bc042829e8027005400580030062042409180790e3a00447a48359066e015c09880130e8a007613780348027015c09480150da215947a4871909b613ac273942508e20c7c24f40118212000c005801701820c4c60e80150062076c008818304620312008c0150016000c0188337049a005c0f380570212076c117813107220494047828500662f7406d8643053d000e005801506b6004490a857b00062f0447682ab066d000e0058011206e000c05f801d0046015c00a835b025e00fc01d85bb10b9004600180bf001600740118057002a0d6c097812b03b600440c18f4925ba004c5e087bd00764ba42d04013802a0cdc7d582428023000c05f801506b6002c07282c917820cda001c00b003a008c02b801506b604bc0018011041a0b242dc9081066e0d642248bc08023000c00986730966002c00e802300ae00541ad8121025e04ac01f81db2456060c0488f4925ba0fe42bb85070e3a02546fb856501ce1c3c00883f300be08541534003803a015c0058c93002a0d6c09584b30006091c0b09037002619cc0118121025e025413781128027002c00e802300521d34009402980160074011801300ae00541ad812b03b616dc16a818325b9008e02b801506b604ac0ed908d1946060c0a8401380ae00541ad812f003a004c1ca84b3001600fca2c8bc10f7a00ec19d89070176019c32c80a0802712cc00e8057002a0d6c095800b00260244365800306ca40dc3a681511c923b1c32b8ec880270bdc25983f1002612dc79487df104e20f40118ef51431008e259804f016a012454782d104bd007602b801506b6048400592df04620a1413e86090b8a2f042338f170c8e4a242d680f70976023405f81db054620dc3399081025e0d640cd8449072a0bdc12580138a92152c585400b8186013c014802f004600748248015009e00a401780230212006c2ab801d04424ae4057818d204e19cc97d80bf00ae41dc05e93f50c4601ec3658bdd002604ac09080cb03fe0a1420a87f10312002c0d58a3c804700540278029005e1b2c5ee8d3121264f7c01183852a960b2c37a40238706008c16d402f80ae00bc698812f1b7e013c0148753014a005402b8383004642041ac82db007a3e2422491590022039c38e402f80a600541268053009e00a40cd802f0706008c16e402f80a6066c3018109002a4fd40278029046e33248248447006e08e4170802f0726031c2ae84db1fea0342029c0d700ad013e0e48056805300541ad801500ae013c00986d100c2014c5628a4f17a201dc01481b10212024c05f85531e72045c80784db079e1c4c20681a902ca3662029c057125e0e1401181a921020d6419d818d00c6014c69880b50fb1031617482e51be1014e00580570212180c0c880c7075640249a684ef00a6051c10e824923e22c42031c057125e282c563840523f20c147f481090c0602fc1cd8abc80c3018400a404f802a013c030c06300ae0e0c011908106b201844a883c71a62058425f90e9203d018e6378753199233348248063006e0422027c425002a031406e804f070a008c84080df152e2884005903f0ff21f9c7d683bf22e9037e0ab8015018a03740278385004642046308ac9001640fc3fc87e71f5a45d428292a6818b031421240d7835231ba063d3e303210316144892f0606178c71187ad0615015e02b80c70702008c062801521164ae2062c057018e008c00a80c50e39031e02b80c72091034694990090c8e129a063c0d1014a031a068c05718dd031e0c580c681333d243ce870900fd015e04c80d11e92024400a80d70062037c21780eb07021c7484083590da211445ee805703b6191410b929703d203ea075c0d70062037c04c842f0f5d037e00a848b066d035e04c908d25be4b742db80d729aa074a06bc099002a03441be82c929aa0cda068cc93002d033e7a4837d0f3a420403f84c9017d02660618099002a275400b8385090a000a04cc099002902863dd865b1dae3b1425a8db4813302840f38099007e076c3db94d5040e) (ReplayFast.packedGroup 6 0x4a3c00b802100a9011e02d801f251e01947a4823b00ba10c40238057026616cc23e8903016e17a4012806f07c21bac0df80ed015901be02b805d00ca110400f805b251e3d241cf823b206e011c09985b3016e024c0548699037e03b4114406580be015c02e801f004a4a3c2d980b70c4204cc0748049071e005c042806f0e31017600f928f0b6618ac02e85ff0c51018e67382571a01017602d8f81003e0f4402e8063002600f403283d50117357412b8e0e80c7016c98a806300ba016c7c08057003e0f44099928f0b6611f448180b7047618a430091e3015614ec01281bf0dd602b4021831128162074045847715fd02b611481f281571bbc012406380ae03b4099405d803e015c099928f016e011c81b8f532396231c201405b80ae04cc00f928f0b6611f448180b7009a011c81b805d1ea6472c0e385051eea016c03180ab10420f7c1c980ad016502ae02e862a80c7149c2ff83a3060d0176026801f251e16cc23e89030882017429c87d10dce009202ec01f251e03341e8805d01f2196c0fa405d80ae04cc026801f251e018c0df9037008e3d2405b80ab00ba08b411486eb18f502ae02b80cd07a2041432d85e11a8634141f18dea803f015c30180d701c6013409985b104da02ac076862903224d6c33f801f0106039200fc01f1015039605b881f00ce011c1de40e381ae015c05b802501c610ec21b849d0016004c07285b324861b9c07380eb01de06640b3833d009103be65b8caf07ae3102075c08329f1039e61f8cad07ae32d2072c02501c6202c02f92d9085a10ec37394f925e6005a071c057004a035c30186290c56369c2d886ef0dce202c96c8f3d29f20124033826f0bc2521c0098de70b2d036e6d3904881af169c301805701b6004c0718133015609d406b935a81c7169c06fc49d0c51036e2d383cb01b6009402485ed0b8a172c06ec689002d036e055935b0b4e09d406bc2170092009205dc0bb1c6e195c75640bd9a0a02f471940d19a0a099467340cf9c6637ac1f18d42818f37ac1738e1c818b169c7a740c3819e196406240bf809e04ac0618051025e047c063804f0256030c097822b0e8a014402780cf01a2345c05f8e3681a3192c02840cf819e38c2063c04f0256030c028812f1b7e081413780c70cb2033e3268ea6818f013c09580c31b7e08141378051025e38c4062c64b1c6d030e84682051f060872060c3d51bad02fe1078dfa817b0f5c71740bb8c9a1924719407d871e224203bca13008a01da035c23f00d5000e001807c8173000c10c40b380060b12006c003001902be00181dc814b000c1c4400f8006003a050c00318e9027e00180b88137000c12d406f800601ba04bc00302ed025600184f28123000c27b408d80061182042c0030389020e00191a48103000c18c407b8006301203cc003180d01de0018a6680eb000c56e407180062892035c003063901a66828cf304aa3402033c7f1048a013a032cd050ca6345a031c003003e469440f401f8956007c3ac404d8e920fe4009403b80061c8c63d83470f5d00e6028806918390086001804d00421c8c38680388043000c033803b00c600841b6804d0026057427f80030e46017c6638e971cfe019417584d280cf000c009803b00c60ee4010804d05ea414441687cd04ee019404f404d8006019c009803b00c60134027807507e901360018067002600ec031804d0c62153c1fa404d8006019c026811106da004c27f85e10d8a1c6435286a700e21f2c3e68813105a414435682f50ce601ac0418853005d01c6001803b009a019c088801300c6078c1fa404d8006004c033803b00c60ee4010836d0d8a03c41fa88950fba0c149cf816f0a9e0fec41681c30c620e543e6804d0e32114c13b855509b613ac35381f900ca130c240845b02b6010c0834067802613fc01c805929c654e202cc5e1002500e602c82ff0026414441688150bc2019c0d086d1007600e414580211fe1019e02c804500ce00ec5684067800601640228a0d061e004c08e847b094a1fe42f0910280b3000c02c80670c8a000c00980670c620fd42a7806280cf0684368803880c7000c0718ade80c3000c1fa40599596009c08e403b8202019a009c00303a2000c01d81710076004c0228af300b2018c03080b309f60c241b680f11422019c010923b0ae22bb43fc81af0aaa3eb43d88acc80b306d401d804500b22bc2031c0030076004c0228af30d8a018427d8a1100c615c43fc88010fce40c43da836d01e222548ba9391117a0204339814700e201dc03c800f29be2b3203cc00306da13ac3878323207901de1b685b50e320a14116828680cf05f40b58645024d018e00180130076011457984731dda0612009c0130077000c01d81cc8027000c03186ff008a2b34230872104f20d340094063808a284403092fd295e21243f395130cb64c8a030c00317f20114577405f8006027a02cc003008a2bbc13c84fb14220c3ca3487f50ff21e543f3903100b22bcca6e816f0eee54e48b78acd0166175c03281a109460dac3688295106a0bc4246804e80b3011457781451421015e00181d080a70bf41bc404f8006013c0228053156e0ce43c58a0880a7014c001804f008a282402b8aa912c60a2c275800f05fa0c54710405780060db4027804514120c3c18e88c480a70464027c0030426118458a40498006)))) (q (q (ReplayFast.packedGroup 5 0x44097804c80230094007805f0dd61b9c000847900ae02fc00881df018a10fc043801b244e321c65986531981006e21a80cb0c063dfc0ef85a7006e3ddc19884bd067a431c2324011801e169c012805f0002015c0dc8c430036118c7c08537025e017c00d8c710022004c8f1801d812e025423b807b008a2c02008c03d00d231c400883d504aa375a007c05700a2007c00780c3023e171479f8051003e047c00e800f803e00940078049011a11bc01580450516286450a847f1c6100ae0308070801f00c4007900f00a2007c0128001017e047c2f580c301920a448208035189a12ec01c802b059a20dc02440398c1205a403e90c6806b0a446df813902da09bc07b90c7067a3054120400f8002014400f80bf0062047c2f580c30b8a03240658291006a182413981692082431c1c78297001e0ef425d8081242100d60008dbf251a31340154031803e00040188024805701440158073030201b2018c05101220124016846f012d00b60288e31009609645e08e108057341412c8d0080472f044be401f825e000200ec01300a200f400e86591a2100760288013007a098c00e80c10095007602884670185004670783d51c21000600f805b00021e0c00590ad00bd000600f80510c3a0004009809109f2005c010802f004e01dc57e828b00a5000600f8057000204cc478805d00a1000602d801f1a6223c402880010022411400e80ba8023016c00f8d31002208ec11680348023000400f80510c3a185c02b8025093a23c4239805b01a2041460e8011006202ea008c203079634c42d6947d03e6008c3f7881d00fe19cc015400180ae127400f80510c3a004440e802508e60f2c02d80d11a6223c401c8099183a000403f8043059a07bc2d6802d0176195c13780c68003007c6988099183a014430e861701a2015c08286730002089c144822b03ad00060008b7e8073014430e8617093a11cc1e58d31020a080c01c867305aa3074015c09100030bdc823802b0732060400040399a62079c09488f1029601fc16682d30092406c01c80f704620372008c01f00a2187430d8057093a016c698850500225524057405b803e01440688d3111e2015c7a4820300b60f2c031849d07d600b4048861d0176195c13a8d431aee11a4013801680c7007c478805100ae04cc02ec2750185016e00f8d311ea6011e05c8021002d007e00f928f008e0174662805d0026007c02d80cd017a022c1eb806280bb007c0238057093a18ac01286eb12424a3c2d991bf0796016c066810501b23414067805d009f178c027405d845a1aac710405b808e015c0948025003e4a3c11580a4808f007c02b805d008e) (ReplayFast.packedGroup 4 0xeb4009401181ea126c1e0800f07de11ac8df86450a6a16bc050400f8a4a155c0078057003a45cc00840239aba02c4717401f9c6602c46b0401ba5a6000200ac12b000100460098029090e0252007c00f000204c402b400f8022003c05a8032801f155c00780d304ba155c00780d30dde0004096802c80231bbc754400f8022155c2aa800f00a2024430e802f013601d440e818f18f100462ab86ef01b631ea007c057001e0a2c0978e30801f155c145800f0122497c3778d4c801f00448ed87f9206213c400781470aae00546d280768023003c0a385550a7a004458289650ade1fe4818832911fa3692008c04500f2009c904827a801f15540078011003601140138078803715542ab800f103a2c144b288fd002900660198131003d005629e856f0ff6205430e828b2742005426040118aaa003c13d80110031005692f86310bae1bbc00a40198aaa05d2008c55504f6155c40e853d008a063c46b8078801f003c2aa855700221bbc69891cb00fd004682491cb032d003e2ab86f10dda497c39c80230415000e1a7804926e6000a000c001001e004402084450b620ed400c80d50146029c31583e5074602ca008c057001e000401284790022076c01f85b3010604bc0268087013a118c29c80a32826005c0e080e11ede011a008c00100ae)) (q (ReplayFast.packedGroup 3 0x3c96c880b0dce53e40068017026609d40094017893a0072009c21700910036044800c80230054008801300320dda008c01900164a3c00b86030022037a00bc01f00324a3c099826d00cd004600f8019251e003c00592d91016412437394f90c4616c400883f90d0217940949187002d007e00c8f3d011e013a006d28f002e0d9c0064019801616cc00c80250001006602c800b019a005c01080551b4d002e00a8019003e002c013804e8033005400d8d3080170054698800b00263d4c01180190036007a00cc3d30031009e047800080170054698800f00161bec3628055002d009604792ca803b412402486e31a62) (q (ReplayFast.packedGroup 2 0x14005801500064b6440580110b4e180c314800d0d9617bc2e585c5050a0cbc0cc8133013e01ac14c4005824a0002001c00b0022169c3018629001a005405b800f25a607bc8228005000e0024009812904e20c6c0a182cf0006144a009c13b02650036008801b002a412400580110b4e005494786030c52) (ReplayFast.packedGroup 1 0x4001812b00ad000e01d8057002a0044001801b251d000e00a800b001e000c40592d9000a53e43739048800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33431 : (runProg 6 (evenMask 217) (s33431,get4 s33431 0) p33431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s33431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z986 u91 91),(R Z4889 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1890,Z5766,Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z7568 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z167,(R Z4080 u76 76),Z167,Z167⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5035 u76 76),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2058,(R Z6454 u88 88),Z2058,Z2058⟩,⟨(R u60 Z2960 60),Z7745,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u87 Z346 87),Z4292,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1421 27),(R (R Z5173 u78 78) u112 112),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2251 43),(R (R Z6809 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z579,(R Z4676 u112 112),Z579,Z579⟩,⟨(R u80 Z1661 80),Z5397,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2511 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R Z4924 u76 76),Z1004,Z1004⟩,⟨Z1964,(R Z5818 u112 112),Z1964,Z1964⟩,⟨Z2768,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),(R Z4120 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R (R Z5068 u78 78) u112 112),Z1286,Z1286⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6536 u30 30) u94 94),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2997,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z381 80),Z4448,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1477,Z5236,Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z6889 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z4742 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,Z5608,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7250,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),(R Z4951 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1986,(R (R Z5996 u30 30) u94 94),Z1986,Z1986⟩,⟨(R u87 Z2831 87),(R Z7664 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4166 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1322,(R Z5120 u78 78),Z1322,Z1322⟩,⟨Z2202,(R (R Z6592 u30 30) u94 94),Z2202,Z2202⟩,⟨(R u45 Z3121 45),Z7812,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4534 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1518,Z5275,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z6972 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩,⟨⟨(R u80 Z753 80),(R (R Z4763 u78 78) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u107 Z1815 107),Z5631,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z7424 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1107 22),(R Z5010 u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨(R (R u56 Z2865 56) u64 64),Z7690,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z318,Z4228,Z318,Z318⟩,⟨(R Z1358 u94 94),(R Z5151 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2233 107),Z6694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7852 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4596,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u87 Z1606 87),Z5363,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7004 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4830,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,Z5723,Z1863,Z1863⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R (R Z4905 u76 76) u78 78),Z992,Z992⟩,⟨(R u45 Z1904 45),Z5777,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R (R Z7579 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z179,(R Z4084 u76 76),Z179,Z179⟩,⟨(R u56 (R u22 Z1214 22) 56),(R (R Z5042 u76 76) u112 112),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u56 Z2063 56),(R Z6466 u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2971,Z7755,Z2971,Z2971⟩⟩,⟨⟨Z356,Z4305,Z356,Z356⟩,⟨(R u60 Z1426 60),(R Z5182 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3238⟩,⟨⟨(R Z590 u16 16),Z4691,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5407,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7198,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z4929 u76 76),Z1008,Z1008⟩,⟨Z1968,(R Z5830 u112 112),Z1968,Z1968⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7647 u88 88),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4137 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1302 u91 91),(R Z5077 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6570 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7786 u30 30) u64 64) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u80 Z388 80),Z4464,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1491 u30 30),(R Z5242 u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),Z6911,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3321⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4746 u76 76) u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1773,(R Z5612 u112 112),Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R Z1041 u88 88),(R Z4983 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1990,Z6062,Z1990,Z1990⟩,⟨(R u56 Z2841 56),(R Z7671 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z277,(R (R Z4172 u78 78) u112 112),Z277,Z277⟩,⟨Z1335,(R Z5126 u78 78),Z1335,Z1335⟩,⟨Z2206,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2206,Z2206⟩,⟨(R u109 Z3139 109),Z7828,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z460,Z4548,Z460,Z460⟩,⟨Z1576,Z5290,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R Z6976 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩,⟨⟨(R u80 Z811 80),Z4773,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1828 107),Z5637,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3649⟩⟩,⟨⟨⟨Z150,Z4010,Z150,Z150⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z5014 u76 76),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2043,(R (R Z6316 u30 30) u94 94),Z2043,Z2043⟩,⟨(R u113 Z2924 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4248,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1365 27),(R Z5157 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2239 107),Z6727,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3189⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R u87 Z1613 87),Z5367,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2456 u64 64),(R (R (R Z7008 u30 30) u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3454⟩,⟨⟨Z929,Z4837,Z929,Z929⟩,⟨Z1874,Z5741,Z1874,Z1874⟩,⟨Z2664,(R Z7502 u88 88),Z2664,Z2664⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,(R (R Z4912 u76 76) u78 78),Z996,Z996⟩,⟨(R u109 Z1924 109),Z5789,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R Z7599 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z188 u76 76),(R Z4098 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u56 Z1220 56),(R (R Z5050 u76 76) u112 112),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2067,(R Z6486 u88 88),Z2067,Z2067⟩,⟨Z2989,(R (R Z7772 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z363,Z4430,Z363,Z363⟩,⟨(R u60 Z1433 60),Z5195,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2303 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3246⟩,⟨⟨(R u45 Z625 45),(R Z4708 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5598,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R Z4935 u76 76),Z1019,Z1019⟩,⟨Z1975,(R Z5855 u112 112),Z1975,Z1975⟩,⟨Z2787,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z5082 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6578 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7790 u30 30) u64 64) u94 94),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z397 80),Z4468,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1507,Z5261,Z1507,Z1507⟩,⟨(R u109 Z2323 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R Z696 u30 30),(R Z4752 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1780,Z5618,Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z7270,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3898 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1084 87),(R Z4989 u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1994,Z6094,Z1994,Z1994⟩,⟨(R u56 Z2847 56),(R Z7680 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4188 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1343,(R Z5141 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2223 43),Z6653,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),Z7838,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨(R u27 Z1584 27),(R Z5305 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2339 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3388⟩,⟨⟨(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),Z4789,(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112)⟩,⟨Z1847,(R Z5645 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z7449,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩,⟨⟨⟨Z159,(R Z4032 u112 112),Z159,Z159⟩,⟨(R u87 Z1188 87),(R Z5020 u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,(R Z6348 u64 64),Z2048,Z2048⟩,⟨Z2942,(R (R Z7733 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z334 87),Z4271,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5163 u78 78),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u43 Z2243 43),(R Z6781 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3201⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4632 u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5375,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7026 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3460⟩,⟨⟨Z933,Z4862,Z933,Z933⟩,⟨Z1880,Z5752,Z1880,Z1880⟩,⟨(R Z2677 u120 120),(R (R Z7513 u30 30) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1000,(R (R (R Z4916 u76 76) u78 78) u112 112),Z1000,Z1000⟩,⟨Z1943,(R Z5797 u112 112),Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R (R Z7603 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4113 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1257 27),(R Z5062 u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2079,Z6493,Z2079,Z2079⟩,⟨(R Z2993 u124 124),(R (R Z7776 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z372,Z4444,Z372,Z372⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5202,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩,⟨⟨(R u45 Z633 45),(R Z4735 u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,Z5602,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z4943 u76 76),Z1029,Z1029⟩,⟨Z1982,Z5972,Z1982,Z1982⟩,⟨Z2801,(R (R (R Z7658 u30 30) u88 88) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u22 Z255 22),(R Z4156 u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1315,(R Z5116 u78 78),Z1315,Z1315⟩,⟨Z2177,(R (R Z6585 u30 30) u94 94),Z2177,Z2177⟩,⟨(R u45 Z3113 45),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u1 Z414 1),Z4528,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1514 u94 94),Z5267,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3339⟩,⟨⟨(R Z747 u16 16),(R Z4759 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),Z5624,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z7401,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),(R Z5004 u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2003,(R (R Z6200 u30 30) u94 94),Z2003,Z2003⟩,⟨(R u56 Z2856 56),(R (R Z7686 u64 64) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨Z1353,(R Z5147 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2228 107),Z6677,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R Z7845 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z495,(R Z4572 u112 112),Z495,Z495⟩,⟨(R Z1596 u23 23),Z5344,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6997,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4797,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7455 u30 30) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3683⟩⟩,⟨⟨⟨Z163,(R Z4069 u76 76),Z163,Z163⟩,⟨(R u87 Z1193 87),(R Z5028 u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2053,(R Z6400 u64 64),Z2053,Z2053⟩,⟨(R u60 Z2950 60),(R (R Z7737 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z341,Z4284,Z341,Z341⟩,⟨(R u27 Z1416 27),(R (R Z5167 u78 78) u112 112),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2247 43),(R Z6794 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4656 u112 112),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5385 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7112 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨(R u87 Z968 87),Z4875,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1886,(R Z5756 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z4896 u112 112),Z989,Z989⟩,⟨(R u45 Z1892 45),Z5768,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z173,(R Z4081 u76 76),Z173,Z173⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5036 u76 76),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u56 Z2059 56),(R Z6456 u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 Z2961 60),Z7748,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z348,(R Z4293 u112 112),Z348,Z348⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5177 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6819 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z586 u16 16),Z4688,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u80 Z1670 80),(R Z5398 u112 112),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2512 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1005,(R Z4926 u76 76),Z1005,Z1005⟩,⟨Z1965,(R Z5823 u112 112),Z1965,Z1965⟩,⟨Z2777,(R Z7644 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z225 65),(R Z4122 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5071 u78 78),Z1287,Z1287⟩,⟨(R (R Z2100 u112 112) u120 120),Z6549,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R Z2998 u124 124),(R (R Z7782 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z383,(R Z4450 u112 112),Z383,Z383⟩,⟨Z1484,Z5238,Z1484,Z1484⟩,⟨(R u109 Z2314 109),Z6895,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R u109 Z663 109),(R Z4743 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1770,Z5609,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z7255,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),(R Z4980 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1987,(R Z6028 u64 64),Z1987,Z1987⟩,⟨(R u87 Z2832 87),(R (R Z7666 u64 64) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z265,(R Z4167 u78 78),Z265,Z265⟩,⟨Z1323,(R Z5121 u78 78),Z1323,Z1323⟩,⟨Z2203,(R (R Z6594 u30 30) u94 94),Z2203,Z2203⟩,⟨(R u45 Z3125 45),Z7818,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4536 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R Z5280 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩,⟨⟨(R u80 Z755 80),(R Z4766 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u107 Z1818 107),Z5632,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,⟨(R u22 Z1108 22),(R Z5011 u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2020,(R Z6304 u88 88),Z2020,Z2020⟩,⟨(R (R u56 Z2866 56) u64 64),Z7695,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z4232,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1359 u94 94),(R (R Z5152 u78 78) u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2234 107),Z6713,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z509 u76 76),Z4600,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u87 Z1607 87),Z5364,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7005 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3439⟩,⟨⟨Z907,Z4832,Z907,Z907⟩,⟨Z1864,Z5724,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7475,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R Z4908 u76 76) u78 78),Z993,Z993⟩,⟨(R u45 Z1905 45),Z5778,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2725 113),(R (R Z7588 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z180,(R Z4088 u76 76),Z180,Z180⟩,⟨(R u56 (R u22 Z1216 22) 56),(R Z5045 u76 76),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2064,(R Z6468 u88 88),Z2064,Z2064⟩,⟨Z2978,Z7759,Z2978,Z2978⟩⟩,⟨⟨Z357,Z4307,Z357,Z357⟩,⟨(R u60 Z1429 60),(R (R Z5185 u78 78) u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),(R (R Z6839 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3239⟩,⟨⟨(R Z591 u16 16),Z4692,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5410 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7201 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z4930 u76 76),Z1009,Z1009⟩,⟨Z1969,(R Z5831 u112 112),Z1969,Z1969⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7648 u88 88),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4138 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u91 91),(R Z5078 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6572 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z3067 60),(R (R Z7787 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z390 80),Z4465,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1503,Z5245,Z1503,Z1503⟩,⟨(R u109 Z2320 109),Z6913,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩,⟨⟨(R Z693 u16 16),(R Z4749 u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,Z5615,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R Z7262 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z4984 u76 76),Z1042,Z1042⟩,⟨Z1991,(R (R Z6066 u30 30) u94 94),Z1991,Z1991⟩,⟨(R u56 Z2843 56),(R Z7673 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z286,(R Z4182 u78 78),Z286,Z286⟩,⟨Z1337,(R Z5138 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2212 43),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3141 109),Z7833,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z470,Z4552,Z470,Z470⟩,⟨(R u27 Z1578 27),(R Z5298 u112 112),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2336 45),(R Z6977 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3382⟩,⟨⟨(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),(R Z4779 u112 112),(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112)⟩,⟨Z1837,(R Z5638 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7443 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩⟩,⟨⟨⟨Z152,Z4012,Z152,Z152⟩,⟨(R u87 Z1185 87),(R Z5015 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z6332,Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z331,Z4252,Z331,Z331⟩,⟨(R u27 Z1366 27),(R Z5158 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2240 107),(R Z6736 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3195⟩,⟨⟨(R u43 Z516 43),Z4624,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1614,(R Z5368 u112 112),Z1614,Z1614⟩,⟨(R Z2457 u16 16),Z7018,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3455⟩,⟨⟨(R Z930 u86 86),Z4851,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1875,Z5742,Z1875,Z1875⟩,⟨Z2670,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2670,Z2670⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R (R Z4913 u76 76) u78 78),Z997,Z997⟩,⟨(R u109 Z1925 109),(R Z5791 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2736 56),(R (R Z7600 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4100 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 Z1221 56),(R Z5056 u76 76),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2068 56),(R (R Z6489 u64 64) u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2990,(R (R Z7773 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z365,Z4434,Z365,Z365⟩,⟨Z1450,Z5197,Z1450,Z1450⟩,⟨(R u45 Z2306 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩,⟨⟨(R u45 Z627 45),Z4732,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5599,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7233 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z4936 u76 76),Z1023,Z1023⟩,⟨Z1976,(R Z5856 u112 112),Z1976,Z1976⟩,⟨(R u56 Z2789 56),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z244,(R Z4148 u78 78),Z244,Z244⟩,⟨Z1309,(R (R Z5083 u78 78) u112 112),Z1309,Z1309⟩,⟨Z2155,(R (R Z6580 u30 30) u94 94),Z2155,Z2155⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7791 u30 30) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4516,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1509,Z5262,Z1509,Z1509⟩,⟨(R u109 Z2324 109),Z6942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4755 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1781,Z5619,Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R Z7282 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3902 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1093 u86 86),(R Z4990 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1995,(R (R Z6134 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u56 Z2850 56),(R (R Z7681 u64 64) u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4202,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1347,(R Z5142 u78 78),Z1347,Z1347⟩,⟨(R (R u43 Z2225 43) u59 59),Z6658,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u109 Z3150 109),(R Z7839 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z475,Z4566,Z475,Z475⟩,⟨(R u27 Z1585 27),(R Z5306 u112 112),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2360 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3394⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4790,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z5646 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7452 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩,⟨⟨⟨Z160,(R (R Z4052 u76 76) u78 78),Z160,Z160⟩,⟨(R u87 Z1189 87),(R Z5023 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,(R Z6356 u88 88),Z2049,Z2049⟩,⟨Z2946,(R (R Z7734 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4272,Z335,Z335⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5164 u78 78),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u43 Z2244 43),(R (R Z6784 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3205⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4644,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5376,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z7036 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R Z934 u86 86),(R Z4863 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1882,Z5753,Z1882,Z1882⟩,⟨(R Z2678 u124 124),Z7526,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,(R (R Z4919 u76 76) u78 78),Z1001,Z1001⟩,⟨Z1955,(R Z5802 u112 112),Z1955,Z1955⟩,⟨(R u56 (R u22 Z2749 22) 56),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4115 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1266 27),(R Z5064 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2082,(R (R Z6498 u30 30) u94 94),Z2082,Z2082⟩,⟨(R Z2994 u124 124),(R (R Z7777 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4445,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z5203 u112 112),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6868 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3294⟩,⟨⟨(R u45 Z634 45),(R Z4738 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R Z5603 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7246,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z4946 u76 76),Z1030,Z1030⟩,⟨Z1983,(R Z5984 u88 88),Z1983,Z1983⟩,⟨Z2827,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z256,(R Z4160 u78 78),Z256,Z256⟩,⟨Z1316,(R Z5117 u78 78),Z1316,Z1316⟩,⟨Z2178,(R (R Z6586 u30 30) u94 94),Z2178,Z2178⟩,⟨(R u45 Z3115 45),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4529,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1515 u94 94),Z5268,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),Z6961,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨(R Z749 u16 16),(R Z4760 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),Z5626,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2574,(R (R Z7402 u30 30) u94 94),Z2574,Z2574⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1101 22),(R Z5005 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2012,Z6214,Z2012,Z2012⟩,⟨(R u56 Z2859 56),(R (R Z7687 u64 64) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z304,Z4216,Z304,Z304⟩,⟨(R Z1354 u94 94),(R Z5148 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2229 107),(R Z6685 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3163,(R Z7847 u64 64),Z3163,Z3163⟩⟩,⟨⟨Z505,Z4584,Z505,Z505⟩,⟨(R u87 Z1600 87),Z5346,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7001 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R Z5712 u112 112),Z1858,Z1858⟩,⟨(R u60 Z2636 60),(R (R Z7456 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3684⟩⟩,⟨⟨⟨Z164,(R Z4070 u76 76),Z164,Z164⟩,⟨(R u87 Z1194 87),(R Z5030 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,(R Z6401 u88 88),Z2054,Z2054⟩,⟨(R u60 Z2957 60),(R (R Z7738 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u87 Z342 87),Z4288,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5170 u78 78),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6796,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3209 u94 94)⟩,⟨⟨Z567,Z4668,Z567,Z567⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5388,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7113 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R u87 Z969 87),Z4876,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R (R Z7536 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z4897 u112 112),Z990,Z990⟩,⟨(R u45 Z1898 45),(R Z5769 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z7573 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z174,(R Z4082 u76 76),Z174,Z174⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5037 u76 76) u112 112),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2060,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2060,Z2060⟩,⟨(R u60 Z2962 60),Z7752,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z353,(R Z4295 u112 112),Z353,Z353⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z5178 u78 78) u112 112),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u107 Z2270 107),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z587 u16 16),Z4689,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z5403 u112 112),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2513 113),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z4927 u76 76),Z1006,Z1006⟩,⟨Z1966,Z5826,Z1966,Z1966⟩,⟨(R Z2781 u120 120),(R Z7645 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1290,(R Z5072 u78 78),Z1290,Z1290⟩,⟨(R (R Z2101 u112 112) u120 120),Z6552,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u107 Z3037 107),(R (R Z7783 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4452 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1489 u30 30),Z5239,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R Z6905 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u109 Z664 109),(R Z4744 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,Z5610,Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z7256 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),(R Z4981 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1988,Z6034,Z1988,Z1988⟩,⟨(R u87 Z2833 87),(R Z7668 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4168 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1327,(R (R Z5122 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2204,(R (R Z6596 u30 30) u94 94),Z2204,Z2204⟩,⟨(R u109 Z3134 109),Z7823,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z455,Z4545,Z455,Z455⟩,⟨(R u27 Z1573 27),Z5283,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2333 45),(R Z6974 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩,⟨⟨(R u80 Z758 80),(R Z4767 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u107 Z1819 107),(R Z5633 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z7429 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R u22 Z1111 22),(R Z5012 u76 76),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2032,Z6312,Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R Z7696 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4236 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1361 27),(R Z5155 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2235 107),(R Z6719 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3185⟩,⟨⟨(R Z510 u78 78),(R Z4604 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1608,Z5365,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7006 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3451⟩,⟨⟨Z923,(R Z4833 u112 112),Z923,Z923⟩,⟨Z1866,Z5726,Z1866,Z1866⟩,⟨(R u56 Z2647 56),(R Z7478 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R (R Z4910 u76 76) u78 78),Z994,Z994⟩,⟨Z1913,(R Z5781 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2726 113),(R (R Z7597 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z183,(R Z4092 u76 76),Z183,Z183⟩,⟨(R u56 (R u22 Z1217 22) 56),(R Z5046 u76 76),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u56 Z2065 56),(R Z6469 u88 88),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2979,(R (R Z7770 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z359,Z4308,Z359,Z359⟩,⟨(R u60 Z1431 60),(R (R Z5186 u78 78) u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2300 45),Z6843,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3241⟩,⟨⟨Z618,(R Z4701 u112 112),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5411 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R Z4931 u76 76),Z1017,Z1017⟩,⟨Z1972,Z5837,Z1972,Z1972⟩,⟨(R Z2785 u86 86),(R (R (R Z7652 u30 30) u88 88) u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4139 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1305,(R Z5079 u78 78),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6574 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7788 u30 30) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z392,Z4466,Z392,Z392⟩,⟨Z1504,Z5246,Z1504,Z1504⟩,⟨(R u109 Z2321 109),(R Z6916 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3323⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4750 u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1775,Z5616,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1082 87),(R Z4985 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1992,(R (R Z6068 u30 30) u94 94),Z1992,Z1992⟩,⟨(R u56 Z2844 56),(R Z7676 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4184 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1341,(R Z5139 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2214 43),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),Z7835,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R u27 Z1579 27),Z5301,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2337 45),(R Z6978 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3384⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),Z4783,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩⟩,⟨⟨⟨Z156,Z4016,Z156,Z156⟩,⟨(R u87 Z1186 87),(R (R Z5016 u76 76) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,Z6334,Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4269,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u27 Z1371 27),(R Z5159 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2241 107),(R Z6763 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3196⟩,⟨⟨(R u43 Z519 43),Z4626,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1618 87),Z5371,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7021 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3456⟩,⟨⟨(R Z931 u86 86),(R Z4854 u112 112),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1876,(R Z5745 u112 112),Z1876,Z1876⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7507 u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R (R Z4914 u76 76) u78 78),Z998,Z998⟩,⟨(R u109 Z1931 109),Z5794,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2742,(R (R Z7601 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4102 u76 76) u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1254,(R Z5057 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R (R Z6490 u64 64) u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2991,(R (R Z7774 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z366,Z4436,Z366,Z366⟩,⟨(R (R Z1460 u76 76) u91 91),Z5198,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2307 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3261⟩,⟨⟨(R u45 Z628 45),(R (R Z4733 u76 76) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,Z5600,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z7234 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,(R Z4941 u76 76),Z1024,Z1024⟩,⟨Z1979,Z5862,Z1979,Z1979⟩,⟨(R u56 Z2792 56),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z247,(R Z4150 u78 78),Z247,Z247⟩,⟨Z1310,(R Z5086 u78 78),Z1310,Z1310⟩,⟨Z2175,(R (R Z6582 u30 30) u94 94),Z2175,Z2175⟩,⟨Z3105,(R (R Z7792 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z406,Z4520,Z406,Z406⟩,⟨Z1510,(R Z5263 u112 112),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z6945 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3327⟩,⟨⟨Z724,(R Z4757 u78 78),Z724,Z724⟩,⟨Z1782,(R Z5620 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z7283,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),(R Z5002 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1996,(R Z6186 u88 88),Z1996,Z1996⟩,⟨(R u56 Z2852 56),(R Z7683 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4204,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1348,(R (R Z5143 u78 78) u112 112),Z1348,Z1348⟩,⟨(R u107 Z2226 107),Z6662,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R Z7841 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z478,Z4568,Z478,Z478⟩,⟨Z1588,Z5312,Z1588,Z1588⟩,⟨(R u109 Z2361 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z5652,Z1850,Z1850⟩,⟨Z2626,(R (R Z7453 u30 30) u94 94),Z2626,Z2626⟩,Z3675⟩⟩,⟨⟨⟨Z161,(R Z4056 u76 76),Z161,Z161⟩,⟨(R u87 Z1190 87),(R (R Z5024 u76 76) u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,Z6364,Z2051,Z2051⟩,⟨(R u60 Z2947 60),(R (R Z7735 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u87 Z336 87),Z4276,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1413,(R Z5165 u78 78),Z1413,Z1413⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6788,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u107 Z551 107),Z4648,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5377 u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7073 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨Z936,Z4868,Z936,Z936⟩,⟨Z1884,Z5754,Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7531 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R Z4920 u76 76) u78 78),Z1002,Z1002⟩,⟨Z1956,(R Z5809 u112 112),Z1956,Z1956⟩,⟨(R u56 (R u22 Z2750 22) 56),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1267 27),(R Z5065 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2088,(R (R Z6500 u30 30) u94 94),Z2088,Z2088⟩,⟨(R Z2995 u124 124),(R (R Z7778 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4446,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5206,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2311 45),(R Z6877 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R u109 Z657 109),(R Z4740 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7247 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R (R Z4947 u76 76) u112 112),Z1031,Z1031⟩,⟨Z1984,Z5992,Z1984,Z1984⟩,⟨(R u87 Z2828 87),(R Z7662 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4164 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1317,(R Z5118 u78 78),Z1317,Z1317⟩,⟨Z2195,(R (R Z6588 u30 30) u94 94),Z2195,Z2195⟩,⟨(R u45 Z3117 45),Z7808,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u65 Z437 65),Z4531,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1516 u94 94),Z5269,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R (R Z6962 u30 30) u94 94),Z2329,Z2329⟩,Z3352⟩,⟨⟨(R u80 Z751 80),(R Z4761 u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u43 Z1802 43),(R Z5627 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),Z7406,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),(R Z5006 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2015,Z6218,Z2015,Z2015⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7688 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z309,Z4220,Z309,Z309⟩,⟨(R Z1355 u94 94),(R Z5149 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6688 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7848 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4588,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1601,(R Z5347 u112 112),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7002 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4827,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,Z5715,Z1859,Z1859⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7457 u30 30) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3708⟩⟩,⟨⟨⟨Z165,(R Z4071 u76 76),Z165,Z165⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5031 u76 76) u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2055 56),(R (R Z6414 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u60 Z2958 60),(R (R Z7739 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4289,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1419 27),(R Z5171 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2249 43),(R (R Z6797 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3210 u94 94)⟩,⟨⟨Z568,Z4672,Z568,Z568⟩,⟨(R u80 Z1657 80),Z5391,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2509 113),(R Z7114 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨Z972,(R Z4878 u112 112),Z972,Z972⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,(R (R Z4904 u76 76) u78 78),Z991,Z991⟩,⟨(R u45 Z1899 45),(R Z5774 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),(R Z7576 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,(R Z4083 u76 76),Z177,Z177⟩,⟨(R u22 Z1213 22),(R Z5040 u76 76),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u56 Z2061 56),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,Z7754,Z2965,Z2965⟩⟩,⟨⟨Z354,(R Z4296 u112 112),Z354,Z354⟩,⟨Z1425,(R Z5181 u78 78),Z1425,Z1425⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6824 u88 88),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z588 u16 16),Z4690,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,Z5406,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,(R Z4928 u76 76),Z1007,Z1007⟩,⟨Z1967,Z5827,Z1967,Z1967⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7646 u88 88),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4128 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u91 91),(R Z5075 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6554,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7784 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z386,Z4462,Z386,Z386⟩,⟨(R Z1490 u30 30),Z5241,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R Z665 u78 78),(R Z4745 u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1772,Z5611,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R Z4982 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1989,(R Z6054 u88 88),Z1989,Z1989⟩,⟨(R Z2834 u120 120),(R Z7669 u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z269,(R (R Z4170 u78 78) u112 112),Z269,Z269⟩,⟨(R Z1330 u30 30),(R Z5125 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2205,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2205,Z2205⟩,⟨(R u109 Z3137 109),Z7825,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z459,Z4547,Z459,Z459⟩,⟨Z1575,Z5286,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z6975 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩,⟨⟨Z776,Z4768,Z776,Z776⟩,⟨(R u107 Z1827 107),Z5636,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7430 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,⟨(R u22 Z1114 22),(R Z5013 u76 76),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R (R Z6314 u30 30) u94 94),Z2038,Z2038⟩,⟨(R u113 Z2921 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z326 u23 23),Z4246,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u27 Z1362 27),(R Z5156 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2238 107),(R (R Z6722 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3186⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4616,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u87 Z1612 87),Z5366,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7007 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3452⟩,⟨⟨Z924,Z4836,Z924,Z924⟩,⟨Z1869,(R Z5738 u112 112),Z1869,Z1869⟩,⟨(R u60 Z2648 60),(R (R Z7492 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R (R Z4911 u76 76) u78 78),Z995,Z995⟩,⟨(R u109 Z1918 109),(R Z5782 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R (R Z7598 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z186,(R Z4096 u76 76),Z186,Z186⟩,⟨(R u56 Z1219 56),(R (R Z5049 u76 76) u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2066 56),(R Z6476 u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2982,(R (R Z7771 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z360,Z4426,Z360,Z360⟩,⟨(R u60 Z1432 60),(R Z5192 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2301 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3242⟩,⟨⟨(R u45 Z622 45),(R Z4704 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5417,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z7225,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z4932 u76 76) u112 112),Z1018,Z1018⟩,⟨Z1973,(R Z5838 u112 112),Z1973,Z1973⟩,⟨(R (R Z2786 u86 86) u120 120),(R (R (R Z7653 u30 30) u88 88) u94 94),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4140 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u91 91),(R Z5080 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6576 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7789 u30 30) u94 94),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z394 80),Z4467,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1506,Z5259,Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R Z6934 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4751 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1777,Z5617,Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1083 87),(R (R Z4986 u76 76) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1993,Z6074,Z1993,Z1993⟩,⟨(R u56 Z2846 56),(R (R Z7677 u64 64) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4186 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R Z5140 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2216 43),Z6629,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R Z7836 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨Z1582,Z5302,Z1582,Z1582⟩,⟨(R u45 Z2338 45),(R Z6980 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3385⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),Z4788,(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1841,Z5642,Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z7448,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,⟨(R u87 Z1187 87),(R Z5019 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,Z6338,Z2047,Z2047⟩,⟨(R u113 Z2937 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z333,Z4270,Z333,Z333⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R Z5160 u78 78) u112 112),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2242,Z6779,Z2242,Z2242⟩,Z3198⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4628,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1625,Z5372,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),Z7023,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3458⟩,⟨⟨(R Z932 u86 86),Z4858,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1877,(R Z5746 u112 112),Z1877,Z1877⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7508 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R (R Z4915 u76 76) u78 78),Z999,Z999⟩,⟨Z1939,Z5796,Z1939,Z1939⟩,⟨(R u56 (R u22 Z2747 22) 56),(R (R Z7602 u30 30) u94 94),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨Z194,(R (R Z4104 u76 76) u112 112),Z194,Z194⟩,⟨(R u27 Z1255 27),(R Z5060 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2076,(R (R Z6492 u64 64) u88 88),Z2076,Z2076⟩,⟨Z2992,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z369,Z4438,Z369,Z369⟩,⟨(R (R Z1461 u91 91) u124 124),Z5199,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2308 45),(R (R Z6853 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3262⟩,⟨⟨(R u45 Z631 45),(R Z4734 u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,Z5601,Z1742,Z1742⟩,⟨Z2522,Z7238,Z2522,Z2522⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z4942 u76 76),Z1025,Z1025⟩,⟨Z1981,(R Z5868 u112 112),Z1981,Z1981⟩,⟨(R u56 Z2795 56),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z249,(R Z4152 u78 78),Z249,Z249⟩,⟨Z1311,(R Z5087 u78 78),Z1311,Z1311⟩,⟨Z2176,(R (R Z6584 u30 30) u94 94),Z2176,Z2176⟩,⟨(R u45 Z3108 45),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z411 1),Z4524,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1513 u94 94),Z5266,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6947 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨(R Z746 u16 16),(R Z4758 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,Z5623,Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z7399 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1098 22),(R Z5003 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2000,(R (R Z6198 u30 30) u94 94),Z2000,Z2000⟩,⟨(R u56 Z2853 56),(R (R Z7684 u64 64) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4212,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1349,(R Z5146 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2227 107),(R Z6669 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3153,Z7844,Z3153,Z3153⟩⟩,⟨⟨Z484,(R Z4570 u112 112),Z484,Z484⟩,⟨(R u27 Z1591 27),Z5343,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2363 109),Z6994,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4794 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨Z2628,(R (R Z7454 u30 30) u94 94),Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨Z162,(R Z4060 u76 76),Z162,Z162⟩,⟨(R u87 Z1192 87),(R Z5027 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2052 56),(R (R Z6366 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 Z2949 60),(R (R Z7736 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u87 Z340 87),Z4280,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1414 27),(R Z5166 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2246 43),Z6789,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u107 Z556 107),Z4652,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5384,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨(R Z959 u23 23),(R Z4871 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,Z5755,Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7534 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R Z4921 u76 76),Z1003,Z1003⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u22 Z2754 22),(R Z7638 u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4118 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1279,(R Z5067 u78 78),Z1279,Z1279⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z6534 u30 30) u94 94),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R Z2996 u124 124),(R (R Z7779 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z380,Z4447,Z380,Z380⟩,⟨Z1466,Z5207,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z6883 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u109 Z659 109),(R Z4741 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,Z5607,Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,(R Z4950 u76 76),Z1035,Z1035⟩,⟨Z1985,(R (R Z5994 u30 30) u94 94),Z1985,Z1985⟩,⟨Z2830,(R Z7663 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z262,(R Z4165 u78 78),Z262,Z262⟩,⟨Z1321,(R Z5119 u78 78),Z1321,Z1321⟩,⟨Z2201,(R (R Z6590 u30 30) u94 94),Z2201,Z2201⟩,⟨(R u45 Z3119 45),Z7809,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1517 u94 94),Z5271,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6971 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩,⟨⟨(R u80 Z752 80),(R Z4762 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1807,Z5630,Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1105 22),(R (R Z5007 u76 76) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2017,Z6226,Z2017,Z2017⟩,⟨(R (R u56 Z2864 56) u64 64),Z7689,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z315,Z4224,Z315,Z315⟩,⟨(R Z1356 u94 94),(R Z5150 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2232 107),Z6690,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7851 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4592,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1602,Z5351,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7003 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5720 u112 112),Z1862,Z1862⟩,⟨(R u60 Z2642 60),(R (R Z7459 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3710⟩⟩,⟨⟨⟨Z166,(R Z4072 u76 76),Z166,Z166⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5034 u76 76),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u56 Z2057 56),(R (R Z6416 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u60 Z2959 60),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u87 Z345 87),Z4291,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5172 u78 78),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6801,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3211⟩,⟨⟨Z573,(R Z4674 u112 112),Z573,Z573⟩,⟨Z1658,(R Z5392 u112 112),Z1658,Z1658⟩,⟨(R u113 Z2510 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨(R u87 Z981 87),(R Z4884 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1889,(R Z5763 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z7560 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33431 ok33431)
