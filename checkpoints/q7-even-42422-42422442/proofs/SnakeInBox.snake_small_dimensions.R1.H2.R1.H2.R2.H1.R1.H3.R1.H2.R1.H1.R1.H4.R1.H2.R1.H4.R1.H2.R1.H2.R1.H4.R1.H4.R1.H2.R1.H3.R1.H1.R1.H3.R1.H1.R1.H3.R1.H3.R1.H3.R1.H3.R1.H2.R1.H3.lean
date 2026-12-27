import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s38254 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 127555966795880) (lf 90117)) (node (lf 1279072873654468620) (lf 1144037463741677664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 46734412161093) (lf 116011094310920) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 8781713105571002810380) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134926016521) (lf 3457353) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 927825091356753944) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 1062965521542905892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 114360215797796) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819194023) (lf 927836086473162780) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 846754804398145544) (lf 1712209) (lf 1712209)) (node (lf 8523735147) (lf 114362363281476) (lf 8523735147) (lf 8523735147))) (node (node (lf 3422724115) (lf 139651063988252) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675118133396) (lf 8265006128515753967656) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12617996333166321254422) (lf 1153002877862707212) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 17249034429) (lf 882808892198256678) (lf 17249034429) (lf 17249034429)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1044949475376562256) (lf 1597587)) (node (lf 352291) (lf 918813493921284112) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 950363984509779982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 7231862345302922264590) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 122608164356138) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 954875276826345500) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 134149546344456) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 17181802604) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268876947) (lf 900827139132686376) (lf 10268876947) (lf 10268876947)) (node (lf 1414197357364723738) (lf 8265006130714777223212) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1777753) (lf 6493992581253686394892) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075870) (lf 882808892466692138) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 11342749829) (lf 9371702673355143708688) (lf 11342749829) (lf 11342749829)) (node (lf 15503777927) (lf 140751649538068) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 8560226076996030562318) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 7600959361861928157208) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 116011631607876) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541313192) (lf 114361021104176) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766697) (lf 9371702681051725103134) (lf 106114751766697) (lf 106114751766697)) (node (lf 941365585509941392) (lf 846773496096096264) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846315699) (lf 8560081973902582349860) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546503) (lf 918841539252813888) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 7600977398250670227520) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 8707628891700623392780) (lf 14564270233) (lf 14564270233)) (node (lf 3162371) (lf 855787295105073200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 9371846788543219826704) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 15839420524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 846773496901402644) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 918821190502694940) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806735) (lf 140753327775852) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 15839199340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 105557613084700) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138213) (lf 7822338308443889827870) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 8560145008904202862600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25233883240) (lf 140750106165284) (lf 25233883240) (lf 25233883240))) (node (node (lf 972878684850667668) (lf 1008916280780783688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115557171377) (lf 9371954905720602493000) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056413) (lf 140749837533196) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 8707800048277673082928) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 140750240546878) (lf 1138821)) (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 1071972718918615048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 91268994875406) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3375437) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 1004399485067329574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 134151425392676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583339) (lf 900825483422728220) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 7674512142180183867400) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735119) (lf 17181474884) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 12013707411) (lf 12013707411)) (node (lf 170427658059798) (lf 9371846801737359360040) (lf 170427658059798) (lf 170427658059798)) (node (lf 2023641) (lf 96766418878476) (lf 2023641) (lf 2023641)) (node (lf 17248985277) (lf 1071960076548161574) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1062977068025610344) (lf 1409359877)) (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 14161182740) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 828759097989267470) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 7379472332187444281368) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 116010826219570) (lf 59928820162629) (lf 59928820162629)) (node (lf 860263) (lf 107763548586026) (lf 860263) (lf 860263))) (node (node (lf 10671497359) (lf 954852740864573456) (lf 10671497359) (lf 10671497359)) (node (lf 3288702993) (lf 1008919572671741980) (lf 3288702993) (lf 3288702993)) (node (lf 6510223377) (lf 828752500516749320) (lf 6510223377) (lf 6510223377)) (node (lf 7315726385) (lf 828753601907441700) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108257235077) (lf 1008898686447255592) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 7231862344203410636812) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953199) (lf 1071960076816597034) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 8781695128555888640080) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 8264916043329066860560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 14966669354) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 7822338305145354944536) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 130856045215854) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 134152230699056) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 954870333587488792) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446778294416) (lf 7600833264370896437278) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728595) (lf 8560081958509419560968) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 7674647265562168016932) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261056275853262868) (lf 954870336271843392) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 17114325151) (lf 7822347334334842257472) (lf 17114325151) (lf 17114325151)) (node (lf 1007709) (lf 7231916387398939181068) (lf 1007709) (lf 1007709)) (node (lf 3293443) (lf 1062952877964492848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 7822347307946563190800) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 2097235) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 7674728321559367811092) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1144001175226662940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 140753864646772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 12752224318) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697059465) (lf 112161125400604) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443220153) (lf 8265096195010743402526) (lf 16443220153) (lf 16443220153)) (node (lf 134704470204565) (lf 8781695088973470040072) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715971502168) (lf 8707908128071660404772) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 9371954907919625748556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056403) (lf 1044938477039058956) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 8781695110963702595632) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1062977067757174888) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 7822104113566684741648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 1071933684510777356) (lf 125907840344261) (lf 125907840344261)) (node (lf 778319) (lf 12617629710) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 3490125) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 7600770210677578252312) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996939) (lf 950367284655325222) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 97867675353126) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 1008911876090232860) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 93467615510536) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 134154378182736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 927848736225869854) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 8265069178910537269288) (lf 12953526425) (lf 12953526425)) (node (lf 1728663) (lf 107761535320076) (lf 1728663) (lf 1728663)) (node (lf 16443613373) (lf 846773498377797674) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 1099008064067895404) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 7822131135164449013776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6912860231) (lf 116010825973780) (lf 6912860231) (lf 6912860231)) (node (lf 1153045214564942040) (lf 8560081961807954444302) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379454317793767399558) (lf 3539287) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 9371720692151699734552) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 116011228921918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 130853293113386) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955787) (lf 1144021517400522768) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477585) (lf 1144037459110920220) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 8781388844198808289288) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577299093589848621104) (lf 8781397866791225835556) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 729161) (lf 8781388846397831544844) (lf 729161) (lf 729161)) (node (lf 9445881521099197104318) (lf 8560090987698906873904) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1153052360450097232) (lf 1105927)) (node (lf 15503532199) (lf 7600923328666862616592) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 1728696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 114359142055956) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 9371873814539030609944) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 1062965523287736382) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 104465550524466) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 89620801110044) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 882808890184990728) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 1062950678135930916) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 9371900858127027437632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1007699) (lf 9002803818478277361676) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 7674701315354766327856) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 9371900831738748370960) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 950357388916310052) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879669903) (lf 918826688060915740) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 6493884492663606050824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 15839232108) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844559501) (lf 116561319460892) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684927125) (lf 7379472340983537303592) (lf 12684927125) (lf 12684927125)) (node (lf 9002984002601856041108) (lf 6493893502061884063756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 846773498109362214) (lf 1007723) (lf 1007723))) (node (node (lf 221203) (lf 1008919579315667022) (lf 221203) (lf 221203)) (node (lf 1153027620096901296) (lf 9371954912317672259668) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2056347) (lf 140750105968652) (lf 2056347) (lf 2056347)) (node (lf 3375377) (lf 1153051258790969392) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 936856487249707076) (lf 1204363)) (node (lf 999903581552427150) (lf 756683904920027152) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125907571875973) (lf 950350790370050062) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827023) (lf 134149948997646) (lf 1827023) (lf 1827023))) (node (node (lf 110510650499205) (lf 3457359) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560081976655523119240) (lf 6346436649659320827928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214411) (lf 1062965521677123622) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 114360350015526) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593089371192508422) (lf 89619861569552) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 954873077803057180) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448841) (lf 104462731952136) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983758) (lf 134155988795496) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190542357) (lf 1144021518340046878) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228276267) (lf 7379562415175108132908) (lf 4228276267) (lf 4228276267)) (node (lf 2023623) (lf 134149814779916) (lf 2023623) (lf 2023623)) (node (lf 1153058959399813308) (lf 8707664936990316838954) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 8560226103384309628990) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7084306408210998558736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 1044951121959649300) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 882808890587643918) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 7822284261949826400280) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 130856045183086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 12349472816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13892706439) (lf 756694357796782104) (lf 13892706439) (lf 13892706439)) (node (lf 11879686289) (lf 7527028273677414498334) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 8560036922513145774088) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679219) (lf 846770199440212004) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 900825483422728227) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 7600959383852160712768) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 6494019602851450667020) (lf 14564368585) (lf 14564368585)) (node (lf 17249067201) (lf 1044936280431722544) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 1153052362329145452) (lf 2617368583)) (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 14161526846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 17181081620) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3244397) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390243469) (lf 756691601501437980) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1071984268823871592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 12752191550) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429028706310520840) (lf 94568939094044) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416606357) (lf 8265006123018195828766) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 1071960074534895624) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 1044938478649671716) (lf 17114783987) (lf 17114783987))) (node (node (lf 119309428007061) (lf 1144021520621748288) (lf 119309428007061) (lf 119309428007061)) (node (lf 21475369008) (lf 9371864833728054919240) (lf 21475369008) (lf 21475369008)) (node (lf 1007643) (lf 103366442188812) (lf 1007643) (lf 1007643)) (node (lf 3211529) (lf 1153025970023153712) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104984289447) (lf 774702701744455704) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668971721) (lf 950363985986175012) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 12349374500) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468647) (lf 1144006672784883740) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 1152998479547695112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 107764890763326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638247921714299016) (lf 123158389325852) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 846777896962130068) (lf 7379562412976084877352) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 729159) (lf 7674485122781442850828) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 7674647266661679644710) (lf 17114816755) (lf 17114816755))) (node (node (lf 51129237020685) (lf 1008922871206674499) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 950340894362599432) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 8560226075896518934540) (lf 6510321741) (lf 6510321741)) (node (lf 3490065) (lf 8560226096787239862322) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 129754990051436) (lf 90119)) (node (lf 10478164980977407000588) (lf 684626310076760080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 950367282642059272) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1153055654421626892) (lf 15101305045) (lf 15101305045))) (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 954846689523630104) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 1071972720797663268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 127554355527716) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11476983951) (lf 954857684640038940) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 7010402333927667777544) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960527) (lf 127556503011396) (lf 7449960527) (lf 7449960527))) (node (node (lf 82814444134824463330082835) (lf 756694358199435294) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098981675520786580) (lf 9371810772940340330536) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1777875) (lf 90169349013516) (lf 1777875) (lf 1777875)) (node (lf 16846332093) (lf 936852087726800934) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 1062963873886077008) (lf 7158066364012550996100)) (node (lf 417827) (lf 927820693310242832) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1062965520066510862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 8781388847497343172622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181017131) (lf 8264898033328603856920) (lf 7181017131) (lf 7181017131)) (node (lf 8634004080183119200394) (lf 116011094638640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 96768432144426) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288703017) (lf 1008918473160097820) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 17180983304) (lf 6510223433) (lf 6510223433)) (node (lf 7449944113) (lf 17181818990) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 927848736896958504) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532353863706) (lf 9371810775139363586092) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6510288981) (lf 6567779557548658819084) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884831944766) (lf 936852087995236394) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 15369314469) (lf 7084324422609508073488) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 14161313828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 8781713106670514438158) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786292772) (lf 7822320290746845429784) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 127555966140499) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108407095464) (lf 127555160834096) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 26939175854093) (lf 918841536568459288) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390276241) (lf 7084324430306089467934) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322190992) (lf 7010555456314998652936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056519836713138) (lf 8707655926492527198244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 927847087293972544) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 7822338327135587500096) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 828759097855049740) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 882808892869345328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 7600977371862391160848) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614661) (lf 15973638254) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 8560081965106489327636) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 927828389891653660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 1099009165123027054) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 15973417070) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 107215269134364) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443138197) (lf 9371864810638310735902) (lf 16443138197) (lf 16443138197)) (node (lf 102762974708232082422267924) (lf 8560172030501967134728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 25233883224) (lf 8781532974780047196196) (lf 25233883224) (lf 25233883224))) (node (node (lf 7969822186296669536392) (lf 1144024269602144328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197728441) (lf 7822347340931912024140) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810587) (lf 855787292689154060) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 8781587024572645507120) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1044949475108126800) (lf 1204357)) (node (lf 10551960982613777399830) (lf 7379382255796850196496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1098994316682887176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810645) (lf 93468018163726) (lf 1810645) (lf 1810645))) (node (node (lf 92918464454791) (lf 3391821) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 6346391613663047041048) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 116010826121254) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 17181212708) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419471) (lf 918839882200645660) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 8559955857719852957704) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 127557308317776) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12013723795) (lf 878307491057238046) (lf 12013723795) (lf 12013723795)) (node (lf 170428463366166) (lf 8265060171711282511912) (lf 170428463366166) (lf 170428463366166)) (node (lf 1777815) (lf 12349177868) (lf 1777815) (lf 1777815)) (node (lf 17248919773) (lf 8560226090190170095654) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 1071984267280367720) (lf 2483101701)) (node (lf 1466531) (lf 6198817656675055681552) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 14966489108) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441489) (lf 846773496498749454) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 7527046284777389129752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 116011094655026) (lf 44535388872717) (lf 44535388872717)) (node (lf 860261) (lf 114360618450986) (lf 860261) (lf 860261))) (node (node (lf 113810124972175) (lf 954870333050617872) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 1144027563506122780) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858317001) (lf 846766899026231304) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315529777) (lf 846768000416923684) (lf 7315529777) (lf 7315529777))) (node (node (lf 14295441557) (lf 1008913530189774888) (lf 14295441557) (lf 14295441557)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 6510288969) (lf 7674584201973245181964) (lf 6510288969) (lf 6510288969)) (node (lf 141304358887615) (lf 1098981674580869162) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 1153049061915164752) (lf 13221666949)) (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 14161412144) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 96766955749396) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 8265060162915189489688) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 134154580099188) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 17181311024) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 7822194193255813709854) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 8781442887394336833544) (lf 696403) (lf 696403)) (node (lf 1675403390463279188) (lf 8707664933691781955620) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573011789929414664) (lf 1008911876090232867) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863194270) (lf 8265069192104676802624) (lf 139650863194270) (lf 139650863194270)) (node (lf 761883) (lf 7674638245168773726220) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 1071960077219250224) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 8265069165716397735952) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 950350791846445092) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 8560226080294565445652) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3178869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 774711497837576220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 5239505895649074839560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315497005) (lf 13154877508) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844559503) (lf 112163272884252) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416491669) (lf 9371900839435329765406) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406084) (lf 1153049057083326472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 8781695104366632828964) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 1144026466477916236) (lf 2080612379) (lf 2080612379)) (node (lf 9445602264933595545776) (lf 8265096221399022469198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728667) (lf 1062952875548573708) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 9003056039848619868208) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 140753059119208) (lf 1204359)) (node (lf 999886538786652302) (lf 8264825971336519286800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 140746884276236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1040479) (lf 104463134605326) (lf 1040479) (lf 1040479))) (node (node (lf 110512261111943) (lf 3359055) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 7822131139562495524888) (lf 128105521160329) (lf 128105521160329)) (node (lf 7181295691) (lf 950373881725190182) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 12349390886) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583311) (lf 1144019866924613660) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 96766150443016) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 17181573200) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074131) (lf 954870333990141982) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416524441) (lf 8265096200508301541416) (lf 12416524441) (lf 12416524441)) (node (lf 1827015) (lf 114358605185036) (lf 1827015) (lf 1827015)) (node (lf 1153058959936815324) (lf 8560081977201117233194) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 140753327587436) (lf 4630618117)) (node (lf 10773348923201055662114) (lf 8264852992934283558928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5302181895) (lf 116011094409236) (lf 5302181895) (lf 5302181895)) (node (lf 1153045214564942032) (lf 8707655914397899292686) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379454317793767399556) (lf 3359067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 7379562404179991855128) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 116011631575108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 134151828045866) (lf 7047028777) (lf 7047028777))) (node (node (lf 13892706443) (lf 89620398440472) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 6346436652957855711262) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858284177) (lf 6494001586253917896712) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385143260282928) (lf 6494019616045590200356) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080579607) (lf 1008913530458210348) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 5973286937) (lf 1153011673955860492) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 103366442483760) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 8781713156148537688168) (lf 1006706695)) (node (lf 127004935774343) (lf 7822284257551779889168) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 1507423) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8265096191712208519192) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 1071972722542493758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 127555295051826) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 107212987154460) (lf 44533509398537) (lf 44533509398537)) (node (lf 133052920774802) (lf 7527136360068471586846) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728707) (lf 936852085713534984) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 855787294299766820) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 1144019866924613667) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369022) (lf 9371954901322555981888) (lf 21475369022) (lf 21475369022)) (node (lf 679963) (lf 846774595876175884) (lf 679963) (lf 679963)) (node (lf 3514795) (lf 8560145030894435418160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 9371954874934276915216) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 116010826104868) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 93469494558756) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040468651) (lf 927833887449874460) (lf 16040468651) (lf 16040468651)) (node (lf 131405532717255) (lf 846753704886501384) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 15973449838) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 123151745048604) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443220133) (lf 7822194198753371848744) (lf 16443220133) (lf 16443220133)) (node (lf 9003002017000365523092) (lf 828740406157099020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 8560081975002093977638) (lf 2089211) (lf 2089211))) (node (node (lf 10671579283) (lf 1144027568137027662) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 116009617580070) (lf 565315) (lf 565315)) (node (lf 9224371956932425629850) (lf 7674728317161321299980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 1153052358302613552) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 1044942878306795588) (lf 1335435)) (node (lf 8191210140077751713934) (lf 774698303697944592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 950357387439915022) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 17181032462) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325701) (lf 3490127) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 7084306412609045069848) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 1071972720931880998) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 129753513033766) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593097067773902854) (lf 107212047613968) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1071961176731369614) (lf 1008916274136809500) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 114358336749576) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976937) (lf 17181769832) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509573) (lf 774711505823563816) (lf 46731190509573) (lf 46731190509573)) (node (lf 3422904347) (lf 7527136367765052981292) (lf 3422904347) (lf 3422904347)) (node (lf 1630359) (lf 17181016076) (lf 1630359) (lf 1630359)) (node (lf 1126034063100707004) (lf 103366442434602) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 8707908142365311565886) (lf 9463472261)) (node (lf 11611218085) (lf 7379454313390888255504) (lf 11611218085) (lf 11611218085)) (node (lf 13490512007) (lf 1062965520469164052) (lf 13490512007) (lf 13490512007)) (node (lf 827459) (lf 936852086116188174) (lf 827459) (lf 827459))) (node (node (lf 2885804043) (lf 3539291) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 134154580066420) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542568) (lf 12617908272) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892837519) (lf 878294296514854936) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 7600815249972386922526) (lf 12953460905) (lf 12953460905)) (node (lf 123709085556881) (lf 8781397851398063046664) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 8707628904894762926116) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 900825489529700416) (lf 10671562903) (lf 10671562903)) (node (lf 516127) (lf 7822320312737077985344) (lf 516127) (lf 516127)) (node (lf 14564368537) (lf 6567806579146423091212) (lf 14564368537) (lf 14564368537)) (node (lf 141304358772929) (lf 1062950678941237296) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 7600959357463881646096) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754491495030974873608) (lf 14161576004) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 846766899831537684) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3211631) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577765) (lf 774706000279355420) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1099005866588143720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 13154844740) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 107213926793244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443187379) (lf 9371810767442782191646) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 140750105935880) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 1062952877159186468) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007049) (lf 918844288233209928) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744829) (lf 7822347338732888768584) (lf 141300197744829) (lf 141300197744829)) (node (lf 104576584825608356753915930) (lf 936849886958714892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 7674728336952530599984) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209157) (lf 3375433) (lf 40133852209157) (lf 40133852209157)) (node (lf 101716168335497) (lf 864774695634042904) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 950367284521107492) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 12617809956) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243151) (lf 864785690750451740) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 78074452492296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 114361960628286) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248256140) (lf 139646432731164) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1098981675520901284) (lf 7527136365566029725736) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 729111) (lf 81373255860236) (lf 729111) (lf 729111)) (node (lf 17114816747) (lf 103366442401830) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279038238836817932) (lf 1008922877850550356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 950349690455752712) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 8707800028486463782924) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 104466222612542) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 17181409464) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 5829855753602429288464) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 42336097181701) (lf 1044909887320645640) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305037) (lf 81373390077966) (lf 15101305037) (lf 15101305037))) (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 1008889885857382424) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 1098994318561935396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 129753378816036) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419495) (lf 1008900880973791260) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 81372987424776) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 129755526299716) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 864777994168983582) (lf 10134659219) (lf 10134659219)) (node (lf 4228276263) (lf 7822320299542938452008) (lf 4228276263) (lf 4228276263)) (node (lf 1827033) (lf 91268860657676) (lf 1827033) (lf 1827033)) (node (lf 17248985325) (lf 1044938478783889446) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1071971073140834384) (lf 1089541)) (node (lf 1351843) (lf 954842291477118992) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1071972719321268238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 846767998940528654) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736873683535806474) (lf 9371702677753190219800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 122608164405296) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 12349423658) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 1144026463994478620) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 6125057697579801018376) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449747505) (lf 6494001601647080685604) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295408787) (lf 954855490918711336) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 7822320301741961707564) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 828752500785184780) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884026638398) (lf 1044938479052324906) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 1153049061109858372) (lf 11074117765)) (node (lf 11611185285) (lf 7379472327789397770256) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 14966620196) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 90169885884436) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 8265042148516679974936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724033677) (lf 127557510332520) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 129754184122416) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 927848735823216664) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766673) (lf 7379472335485979164702) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 7231916385199915925512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 8781442902787499622436) (lf 2007157) (lf 2007157))) (node (node (lf 1261021641035644936) (lf 927848738507571264) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114341567) (lf 8265060184905422045248) (lf 17114341567) (lf 17114341567)) (node (lf 761939) (lf 846773496364531724) (lf 761939) (lf 761939)) (node (lf 3252619) (lf 936852088397889584) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 7822338300747308433424) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 16376291444) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 1071960075340202004) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3457393) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 954849988058529820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556239) (lf 140753461166163) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742797) (lf 16376070260) (lf 7315742797) (lf 7315742797))) (node (node (lf 114908697059469) (lf 109962102112284) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685090981) (lf 7822347315643144585246) (lf 12685090981) (lf 12685090981)) (node (lf 134704738771141) (lf 8560226073697495678984) (lf 134704738771141) (lf 134704738771141)) (node (lf 206715971502168) (lf 8560226089090658467876) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972878684850667656) (lf 954875282128011340) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197728433) (lf 8265096220299510841420) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826971) (lf 882808890453426188) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1153035865627951152) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1062963873617641552) (lf 1335429)) (node (lf 10551960982613777399822) (lf 7526956208386795044880) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 14161117196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810637) (lf 96766553096206) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499207) (lf 3440973) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716705222793) (lf 7084261376612771282968) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 116011094556710) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 93469628776486) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161231) (lf 927847081589604380) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 90169080578056) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 129756331606096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 900827138461597726) (lf 12013756563) (lf 12013756563)) (node (lf 1396149972701069334) (lf 9371864816135868874792) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1728711) (lf 12617613324) (lf 1728711) (lf 1728711)) (node (lf 17248919741) (lf 8707908129171172032550) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 140753059151976) (lf 4630585349)) (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 950349691261059092) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397716005191888) (lf 7010555459613533536270) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7379454313395251101828) (lf 3473751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 7600833261072361553944) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 140751649783858) (lf 59928820162573) (lf 59928820162573)) (node (lf 860233) (lf 127554758180906) (lf 860233) (lf 860233))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 13892722831) (lf 13892722831)) (node (lf 4362477609) (lf 1008922871206674460) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 7231862342004387381256) (lf 123709085573325) (lf 123709085573325)) (node (lf 7047094321) (lf 7674593222366639472676) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295408773) (lf 864785697394393132) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 8560027917512914272268) (lf 794713) (lf 794713)) (node (lf 9445881521099734106334) (lf 140750106214442) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 8781713142954398154832) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 7379562399781945344016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 14966718512) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 12349243412) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 9371864807339775852568) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 17181597884) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 12349489202) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 26939175837705) (lf 1144003925751349272) (lf 26939175837705) (lf 26939175837705)) (node (lf 417811) (lf 8264916051025648255006) (lf 417811) (lf 417811)) (node (lf 942163) (lf 103366442156040) (lf 942163) (lf 942163)) (node (lf 16443662549) (lf 103366442385444) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853262856) (lf 1008911880586788928) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 9371873836529263165504) (lf 1581121) (lf 1581121)) (node (lf 778315) (lf 8707655913298387664908) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 1098981674983522352) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 9371873810140984098832) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 1004393987374891044) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 1153049057888632852) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879669927) (lf 864783491727163420) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 76974940848136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 13960183888) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316510998665) (lf 113262784528412) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187365) (lf 9371954882630858309662) (lf 16443187365) (lf 16443187365)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 846770199574429734) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1144026468625399884) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 9371900865823608832078) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056395) (lf 1071960074803331084) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1153049059767681072) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 936853188714823742) (lf 1335431)) (node (lf 999903581552459926) (lf 9371630615761105649680) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 950340894765252622) (lf 125908377215173) (lf 125908377215173)) (node (lf 778271) (lf 114358739402766) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 3408207) (lf 84122371432581) (lf 84122371432581)) (node (lf 6789194545579406164104) (lf 8264852997332330070040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302214667) (lf 1044951123167608870) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 12617826342) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794823) (lf 734170311808974864) (lf 43432789794823) (lf 43432789794823)) (node (lf 855780697633505422) (lf 918844280247222300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5436465169) (lf 12349145096) (lf 5436465169) (lf 5436465169)) (node (lf 16040911055) (lf 129757942218856) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509587) (lf 1008913529518686238) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288604825) (lf 9371900844932887904296) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023647) (lf 127552744914956) (lf 2023647) (lf 2023647)) (node (lf 1153058959936815292) (lf 8707655929791062081578) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 9371657637358869921808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 950363984912433172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564909264) (lf 936849887092932622) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 7527136356769936703512) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 127557510299752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608430249) (lf 17181261866) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480967) (lf 107212584484888) (lf 10671480967) (lf 10671480967)) (node (lf 11879686313) (lf 7084306415907579953182) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 828753600028393480) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657385142991847472) (lf 6567806592340562624548) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 204823) (lf 1144008874291871788) (lf 204823) (lf 204823)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 729113) (lf 846767998806310924) (lf 729113) (lf 729113)) (node (lf 9408965512754617893054) (lf 855785096081817648) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 1153052362060709992) (lf 2617319431)) (node (lf 15503515783) (lf 8265006115321614434320) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 1728700) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 129752305074196) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3342691) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884139) (lf 9371900836136794882072) (lf 130304812884139) (lf 130304812884139)) (node (lf 8117504253868195217548) (lf 1098994320306765886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 17181327410) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 92369915805724) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12685090995) (lf 7600923336363444011038) (lf 12685090995) (lf 12685090995)) (node (lf 1990867) (lf 1044938476770623496) (lf 1990867) (lf 1990867)) (node (lf 2007253) (lf 882808892064038948) (lf 2007253) (lf 2007253))) (node (node (lf 101715094462601) (lf 1144019869408149568) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 7600977402648716738632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1007691) (lf 8707664920497642422284) (lf 1007691) (lf 1007691)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447402149) (lf 711652306021744664) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 116011094540324) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 96768029491236) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3408249) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243175) (lf 954855485616750620) (lf 12819243175) (lf 12819243175)) (node (lf 131405532717199) (lf 7010393326728413020168) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676941) (lf 16376103028) (lf 15906676941) (lf 15906676941))) (node (node (lf 792713258540826760) (lf 123156241842204) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443220117) (lf 8264916056523206393896) (lf 16443220117) (lf 16443220117)) (node (lf 729171) (lf 846754804666581004) (lf 729171) (lf 729171)) (node (lf 2056435) (lf 8707655927592038826022) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 1008922871206674467) (lf 10671579275) (lf 10671579275)) (node (lf 581699) (lf 116011228192830) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 8707745985290935238668) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 1044938479589195826) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 1071964476071067716) (lf 1597579)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 116010825924622) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 6125057700878335901710) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 7379454317788934766616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758980235) (lf 1098994318696153126) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 130853024677926) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 864780748316999696) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731336846) (lf 1144024264971190300) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223437) (lf 127552476479496) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 130857722298476) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981044251920580612) (lf 864783498371137576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8254808107) (lf 7600923344060025405484) (lf 8254808107) (lf 8254808107)) (node (lf 2023575) (lf 6125057699778824273932) (lf 2023575) (lf 2023575)) (node (lf 1153055660864929980) (lf 1062950678538584106) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 8781695118660283990078) (lf 10000343173)) (node (lf 95119098552453) (lf 7822176171160722800656) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 1071972719723921428) (lf 15503843527) (lf 15503843527)) (node (lf 876647) (lf 1044938477173276686) (lf 876647) (lf 876647))) (node (node (lf 5033287691) (lf 3318163) (lf 5033287691) (lf 5033287691)) (node (lf 59926672416805) (lf 9371810764144247308312) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 17181597880) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 104465416306736) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600770206283894702214) (lf 864780748853870616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 7822176178857304195102) (lf 11879653521) (lf 11879653521)) (node (lf 123709085524113) (lf 846770197561163784) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 828759099465662500) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 1040447) (lf 8265042170506912530496) (lf 1040447) (lf 1040447)) (node (lf 15101272265) (lf 828755799320117260) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 1071957878195994672) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 7822320286348798918672) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 15570985064) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1597603) (lf 7674593213570546450452) (lf 1597603) (lf 1597603))) (node (node (lf 42334217674763) (lf 3285391) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304007577741) (lf 864777994168942620) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 140753058463827) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 13960151120) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750792) (lf 105557411520540) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041829) (lf 7822320294045380313118) (lf 12685041829) (lf 12685041829)) (node (lf 102762974726248130400632900) (lf 7231979435594699227144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139654554599654) (lf 1071960076413943844) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 828746454143238280) (lf 927851487487967304) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810643) (lf 1044936278015803404) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 8560172052492199690288) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3408201) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 900803493189877784) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 1044951123033391140) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 104464611000356) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583345) (lf 900814488306286620) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 6051171642093026263048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 129755123646526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 139648916504604) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1098981675520901268) (lf 7600923341861002149928) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 680007) (lf 6493920523659648335884) (lf 680007) (lf 680007)) (node (lf 17249034485) (lf 1044936279760633894) (lf 17249034485) (lf 17249034485))) (node (node (lf 10478164980977407000588) (lf 1144030866671910996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 950350789967396872) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1153035863212032012) (lf 6241820749) (lf 6241820749)) (node (lf 3358995) (lf 107764757495876) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 936853188446388286) (lf 1106053)) (node (lf 1302559) (lf 6198790635077291409424) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 1062965519663857672) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843421) (lf 90169483231246) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605864921497911300) (lf 3342667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 1143997876691763224) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 140751649669156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 130852890460196) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819193999) (lf 1144008871808172060) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 846758102933078024) (lf 5436465229) (lf 5436465229)) (node (lf 7449927759) (lf 134153572876356) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 864780749256523806) (lf 10403094675) (lf 10403094675)) (node (lf 170428463464470) (lf 8265042157312772997160) (lf 170428463464470) (lf 170428463464470)) (node (lf 1777863) (lf 93467883945996) (lf 1777863) (lf 1777863)) (node (lf 17248985309) (lf 1062952877293404198) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 872488965) (lf 3178789) (lf 140751448539216) (lf 872488965)) (node (lf 1368227) (lf 1008885487810871312) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 140751649488910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 846770197963816974) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 7084324427007554584600) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1044957720908464176) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 12617859114) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 927848735286345744) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477613) (lf 954876376337989660) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 6493992579054663139336) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 6567788577942053109796) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268876933) (lf 954870334661230632) (lf 10268876933) (lf 10268876933)) (node (lf 1581245) (lf 8265042159511796252716) (lf 1581245) (lf 1581245)) (node (lf 729173) (lf 846766899294666764) (lf 729173) (lf 729173)) (node (lf 14093884496544365527102) (lf 1062952877561839658) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 8707908152260916215888) (lf 13221601413)) (node (lf 15369347237) (lf 7822194185559232315408) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 14161362986) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 91269397528596) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 9371846792941266337816) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 129756533588076) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 130853695766576) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 954852741401444376) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751733905) (lf 7527046288075924013086) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229187940496) (lf 7674638242969750470664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852679253) (lf 846774597486788644) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573011789929414664) (lf 954868685058244672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 9371864829330008408128) (lf 140200686117023) (lf 140200686117023)) (node (lf 761931) (lf 7010555458514021908492) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 1044938479454978096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 9371864802941729341456) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 16376389748) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 140750106034196) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1008893184392282140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197523471) (lf 140753461993582) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742765) (lf 2097336) (lf 7315742765) (lf 7315742765))) (node (node (lf 97316511015049) (lf 109964249595932) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685090965) (lf 9371873817837565493278) (lf 12685090965) (lf 12685090965)) (node (lf 119311307415701) (lf 8707908112678497615880) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233784920) (lf 8781587017975575740452) (lf 25233784920) (lf 25233784920))) (node (node (lf 972878684850651272) (lf 954875284275494988) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197695665) (lf 9371900864724097204300) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728715) (lf 936852085981970444) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 8707908134668730171440) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 140751448506448) (lf 1597573)) (node (lf 10551960982613777367054) (lf 7600743184681767469072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 116011094343692) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 12349194254) (lf 794719) (lf 794719))) (node (node (lf 92919001325703) (lf 3457357) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 7379409281792660979736) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181279307) (lf 950363986120392742) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 96768163708966) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 954868679756480540) (lf 16040583335) (lf 16040583335)) (node (lf 44535523123217) (lf 91268592222216) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 130855843250256) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 918821190502735902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 7822347321140702724136) (lf 12953526441) (lf 12953526441)) (node (lf 2023635) (lf 104463000387596) (lf 2023635) (lf 2023635)) (node (lf 17248788669) (lf 8781695105466144456742) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1071986466303623276) (lf 1409392645)) (node (lf 55528357437477) (lf 7084261372214724771856) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528711) (lf 950350790772703252) (lf 4899528711) (lf 4899528711)) (node (lf 1013431976714764496) (lf 7674638246268285353998) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 8264916047727113371672) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 14161510584) (lf 59928551661581) (lf 59928551661581)) (node (lf 860201) (lf 129753781469226) (lf 860201) (lf 860201))) (node (node (lf 10671480971) (lf 1144003925214478352) (lf 10671480971) (lf 10671480971)) (node (lf 3288670225) (lf 1144030862041055260) (lf 3288670225) (lf 3288670225)) (node (lf 114912858316945) (lf 8560027915313891016712) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260479568) (lf 8560036937906308562980) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954846693886673028) (lf 878307491996762156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532543) (lf 9371873825534146887724) (lf 532543) (lf 532543)) (node (lf 6510288921) (lf 8707601870102859120652) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099733975230) (lf 846774598292095024) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 1153051260938453072) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 7527136352371890192400) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 14161428530) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 12617678868) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 8265069170114444247064) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1044951124778221630) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 12617924658) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 942131) (lf 9371720695450234617886) (lf 942131) (lf 942131)) (node (lf 679955) (lf 1044936277747367944) (lf 679955) (lf 679955)) (node (lf 2007283) (lf 1044936279626416164) (lf 2007283) (lf 2007283))) (node (node (lf 1261056275853246472) (lf 1008911876090257472) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 8265096213702441074752) (lf 175926223028272) (lf 175926223028272)) (node (lf 680011) (lf 8781442889593360089100) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 140750106263600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331913224) (lf 8265096187314162008080) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107132035269) (lf 1004399484933111844) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 1153052356423565332) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098442) (lf 3309941) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243179) (lf 900812289282998300) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929432590) (lf 6051162634893771505672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 15570796648) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 116559171977244) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443187349) (lf 7084324435803647606824) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406036) (lf 6051171644292049518604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007731) (lf 828759099599880230) (lf 1007731) (lf 1007731))) (node (node (lf 253979) (lf 954876383787122766) (lf 253979) (lf 253979)) (node (lf 1153027620231151792) (lf 9371954909019137376334) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1663131) (lf 1098981672567603212) (lf 1663131) (lf 1663131)) (node (lf 3293455) (lf 8781713125362212110384) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 140750240579646) (lf 1597575)) (node (lf 999903581552459918) (lf 711647907975233552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 950349690858405902) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454789) (lf 3440975) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123428) (lf 9371657641756916432920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291179273090748661770) (lf 1044957720237375526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 107763280150566) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961376916589078724614) (lf 878285499884830736) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 927851479636181020) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395977) (lf 12617580552) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 130857453863016) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944596496389) (lf 1144003926154002462) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532782744) (lf 9371954888128416448552) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826967) (lf 129751768203276) (lf 1826967) (lf 1826967)) (node (lf 1153058959936684220) (lf 846774597889441834) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8560172060188781084734) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 6346436645261274316816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 950367283447365652) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 1044936278150021134) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 7600923333064909127704) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 129756533555308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 97868346441776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460909) (lf 7379454321087469649950) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 846767998537875464) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657384043480219696) (lf 828755800930730020) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 253975) (lf 1144021519279570988) (lf 253975) (lf 253975)) (node (lf 8523358271) (lf 7527172407557188288576) (lf 8523358271) (lf 8523358271)) (node (lf 15101272277) (lf 8707610877302113878028) (lf 15101272277) (lf 15101272277)) (node (lf 17249067233) (lf 936849889374634032) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 1153055660595642472) (lf 4764803079)) (node (lf 1035920284480454790) (lf 9371810759746200797200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 1827004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 130851816718356) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3391851) (lf 42332338626571) (lf 42332338626571)) (node (lf 130303739125901) (lf 9371954879332323426328) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 140751649931332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 1540280) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389073414974177288) (lf 107213658325020) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416606373) (lf 7822284265248361283614) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 1062952875280138248) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 936852087592583204) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 1144019866924638272) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 614427) (lf 1153019370537369612) (lf 614427) (lf 614427)) (node (lf 3178761) (lf 8781505959779352690736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716705222823) (lf 756688302966538264) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 122608164306980) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3424633) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879637135) (lf 1008898681950502940) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 7231754255613330292744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 2097340) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 123151745310748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443023509) (lf 9371720700947792756776) (lf 16443023509) (lf 16443023509)) (node (lf 778329) (lf 7010402336126691033100) (lf 778329) (lf 778329)) (node (lf 2056427) (lf 846774597621006374) (lf 2056427) (lf 2056427))) (node (node (lf 86871821664394) (lf 1008922875703066708) (lf 86871821664394) (lf 86871821664394)) (node (lf 614467) (lf 130856044576863) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 1153029266142167052) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 140750106279986) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 140750643232836) (lf 1335443)) (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 116011094360078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 846766899428884494) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 7527028270378879615000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772278987) (lf 140751649685542) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176328683662) (lf 927853678659469340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395921) (lf 129751499767816) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976881) (lf 134156257230956) (lf 7449976881) (lf 7449976881))) (node (node (lf 10182981046450943836164) (lf 878307491728326696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414197357364789274) (lf 7822284272944942678060) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 9076798002143725928598) (lf 6272631652368769122316) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089087) (lf 855787294702420010) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 8781713133058793504830) (lf 11074084997)) (node (lf 125905692598437) (lf 8264898028930557345808) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 1098994317488193556) (lf 13893165191) (lf 13893165191)) (node (lf 876611) (lf 1062952875682791438) (lf 876611) (lf 876611))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 7527172385566955733016) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 116011228954686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 107763951239216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 878307490654584856) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8264898036627138740254) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322191048) (lf 828759097586614280) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880243) (lf 846773497975144484) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 9371846814931498893376) (lf 8523341855) (lf 8523341855)) (node (lf 15101272217) (lf 846770197829599244) (lf 15101272217) (lf 15101272217)) (node (lf 141304291655872) (lf 140749837828144) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 8265042144118633463824) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 15571083368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 846770198366470164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 140753059340392) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772246187) (lf 15570763880) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 105564055535644) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12013838485) (lf 9371846796239801221150) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 7674701293364533772296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206715971502168) (lf 1098981674178215972) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197744817) (lf 9371900862525073948744) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810635) (lf 1062950676525318156) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 918817891967795224) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 1044957720103157796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468623) (lf 918828887084204060) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 6493893499862860808200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 17181425726) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248239752) (lf 139646432993308) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098979476094877844) (lf 7822284270745919422504) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 581655) (lf 846758103201513484) (lf 581655) (lf 581655)) (node (lf 17249034477) (lf 1062950678270148646) (lf 17249034477) (lf 17249034477))) (node (node (lf 1279072873654468628) (lf 1144037461594194016) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1613893) (lf 116010825875464) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1153049057351761932) (lf 6241820701) (lf 6241820701)) (node (lf 3391763) (lf 114361827262544) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p38254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476631291d7918e232443291d5875e0f4a8e2c61d238a474c8e08b74a3a7184c2d685fb23a318948e7c8bf239b242448391cb877a4726309876d0f45471e1a58386a38b46645b751c396ea1eec31885e10bc61ebc2ce8214a3831ef48de51bf8f6e46f63038630a37706ac2b751b98b6246de35687668c4316ac2918620a36b04ac84251b38d321af28d8d05b004546be3ba8796a35b0ef43d1511b83fe446c48351ab825a42128d4c909120e452a8a3c5fb228d44062a89100a34f451c0d988cb041620964348824a34b181429d862e90a723e442951a38bf616bc8a381c92343230c8cfc8f9101145664849158a3331db48cc519d90ba219448488c91036231c10585cb0c49466e892820aa10f10ac2469086a3330edc8a2d145229544868908906a32f186c1e382150be21eba8afd15f103546563bd87790cbd464e2aa87790e854646484881b20c9463e09584f8a31b1544304856ea31715442b75189881e15aa8c3c52f093213528c2c1b72281460e24584daa303034c100517f8aa215aa8bec8c9118d45ee36790faa2f306d40e4517783da07fa8bac1ff22e744b4403511f83d606cc88f820aa2e341ec0e440b383664502058c0b1000e02ca8b7c61b22db0f243d7516b8c0e1e5a8b4c81b1212459e42e83d4a2cb19d435e51638e1e1c4c32f51338332152c89951618c1e418c45f8909103641828aec61322b9457e48488bea2b3184c8ac515d8c4a456e45f890922b3241c3d1515783ea047410951358b52152c89a515587a6454e46388c910c9454645f914f9212241a8a6c909120e45228a5c613076e1e8a8a4c61307821e8a8a3c5af0c494516483890910ba0f4a8a1c437090d450630a83b103de082a89fc8c120c544f6230913b914221f6482887c914723e445151398a96168c2b09137a13a418a89ac561039222844828806a267158445188f9102a07fa898c6930f59208e4648822a25f423c0ff512d920a204a895c7632253231c46488fca24f0ed4832912587a6448e40d91219212217288fc1ff223b206c88dc9091021431e30b90c6a23307d410a4235807208d288bc609081e15b288ac5b5039920ce043883312021f5a889c6a30d42167a037c2270d4601ba888c0430215443e154865ea21b23f4885c8c91019442634c90e2a20f20ac3f644658cf2119287dc6750df90b4e11480c305a60aaa874c1630205210636a80c305ae0aaa086c0cd0be504260848009021918f6115873f21d2095a31cc6750d3209e435d46378d92440a119c059043a18e412686370c7a08cc87d91028c73087441988351202240c4138841046618e4881510580ce167a881c0bb05494406301856ea1ff1a5c24050fd87e612bc20650fb89ba209a439c8bd10e543e646a8826a1ef191c32a86fca1eb042c879c4c109a217ca878c439090d1bb636386eca1df0b2415550ed8876008a875c3f30ab6102a874c01306a5439e05b814301d143962dc859ea1c719d435d446588ca1af2870c6770d7501be0378256a147012c85147e392061f8a86fc8430f8a43123e0c7c1000943760a18332884f0fe42678426a1b70fcc337855b081923be2dc856e897b132c25e85f28fab1f5440747cb8bda13623cec74b033e1f2c47747958f2a17843ce50d987f2109a86bc3f3081a23b63a5887111ba23b241fc83f120221aa46ac901106520de34986ba8f8b1f1441b47cf8c821f3c46a46d18da21b4c2f947e189ba1f8286ac3f9009a1a1c21150d38f561efa401c3f9009a1a1c21247cb8f96200a26ec901107d135e26e85df09ad434624e84d88fcf22f43f350cf8fca21be478886ea19b08940268687049120ae478882aa19719b401a8238a1931b7c06782aa91a31f144688640a18f180c2db862ea18b088402c824ca1871fc4860c909103542fe34986b8a17b19e435c4bd58cfe1e4a531c581103e23e44554a5b94b6149c28c8a6294b72f54531850714b52f56290851517a942ee28c86ad208d298e531850d14b142e602a868d049942de3b390b587ae42ce47b88f910c11f4e35686af166d1f4647d88fd0fa21f4c440880d08be15fc0e550b191f642be4738880a15b185c2de853d0c5d1b0e3568a8e8d831b0c32186c09a5f098c12d8d2ea157185c296849909f1420630c9080a153030c164810288cb11cc232859ea02342a4396872b202142a67dc87271f75429e36c8718a14b41cc10d848983ea008a241c4890b0e120a851c3f90ad21a0c21346d98db21b5c2f950a18b82078a84fc5c103c94276460909b920a228284cc5ff0abe425e0fe90959146424e47c8814a12317ec0fe8623211f204c48288c0a11b1234259508b894213fa844cd830502362214dc225044e0a6a843c709122213a444dc7d31135421630c8437093214ac27c50838c2e14c4840c43709f941fe21b86170a6213e283ec6170a6e1814316507b9036242440250798c2a07bc3b6820d20ef1e8c0f3c823119224420eec1e70b16077283ac0cd055541ce0df81f3043541c633b86b8a0df1bbc836c6f50cbd41ae198852101c2056a832c61503d64192834c6f10dee197a833c5b50ec541961da90608b871c8438e90288aef152c2bb85c30ac1418e30785a30bee1892830c1b70415417e30785290b5e18a282ec5af0c41416e06080c50be536a610e823499ef36a4018802b19ed36a66d480271a59) (ReplayFast.packedGroup 6 0x16fc2e09220a4af421c91288a1254646645da832d0c0e42b41a49256a54b0ec48cd857b216d495e303861724ae18ba951c8a123322ea419686af0b624922950c7770eea197a94fc52f09a54a762f185f10f3521fe47c887e879f0f3c94dd23703994a664659177103321a440c52978bfe06640e2917322ed48869108ba6a52b06ec05181dea52707ac8305291825205f2910cbb50d6616c43b683b3243b1d9c8ac88f2a37b185c8de51a98c1e1db431291a9117d48568e68804a35b183c8e79146a2bb17ec3b681ed077e45748b6c57b20ed456e309915b0c41421e4509087154e16d490a8ba10c0e1abc4838ba30ee61edc9108b430c2e18c42c4916c920f184c3b6876711e6242448391aca42b2a9c30785b50d5e231c8a3508783da22848438b430c2a485490e8ba10d5e1edc5d1876d077e1e8c483890911e641dc2bd8766a43b421c5a186152439460e39784e90dc6460a90ad087114248545d092438c2e490a90ad21516854a3e2d6921f8eda0efc8ae5087a10e2e8c9128ba10f6e4a128c7c61d086e14cc8c748c7a43e231a946c6b301021004230528b8b7646ea941c0d3096d49b630e85e307920852908c89310f5421e0dd861d11424a2c30386af0b7e18bc280908714860cbc90889071212237c39a8709173a14c45cc85b1010249b2908c76d0c2618743d187a1075a1c249088218a10f18742df862f0a021db430990ad250614d429d8b990f462e748438b9aa517474c5d0528981fa008a943c5fb1da9157e2a5855ea50b1874921c60724854a0e0dd92298c3a0eb40948218901348a440452818bfe44d60cc9134a3230ed48c89166a3d718548f552578a6e042492b8d88a4ff0ed485b527d90c249ee47c88f70ecd49e6896885ea47f0cb491f527790fe23e43fa527588024112910caa70d5e16d49109273a43e2032938c5ff241d49be215845ea4db21ec3f8845f02ba057c214842b021e03845ce90ab173549ae44987f0a4d3242440d9060a40b180490252678e6e499647b88f911c5498e112837aa4c3100422b525f8a3a148c2888b9b173242145ce525186f649441be47c9800a22f43e451a78bf607ac30a91a6a3771d548dd525d8cea197a92dc1b30391496603e81cca4af292c0708baca42b17ec2d686152429418630a83c120c149562a581910ac1204e460890510260802929c6b30ecd49460248248a44306cc910524f81a607f2926c59b03bd492e89687f2a4931d9c923c8f7245323e4914522f8ece1c2491788faa48b185c921c5bf0c611fee43487fa9a7735a4698825f1a75224e4848892a4831a4c38c523f8d5e42da91ec07d01022aa291dc03b0205073e91d8734838b073c2bd81c4901f203c30884ed10d2227291dd14f11bd48e62ec85c903fd48de8cf8860a31315448c4523581c214240ad51178aa2445a919c047020548c61db83d2a45f1cd4916c8e711c948ae5cd80e10409485e30687928ad7183c90b4415882a15aa914c86107b1489e3a9879aa44b183c90ed21d1141488e307921ca44307240e681910332020c5cf8b9911df1544305875511dd487e46488fd0ecd47162d491c4a377154430591baa43b16b44cd921b918e232447e9212a433231c464886507b1485e8e8899aa42b189446388c911fa16b4909c6af0ecd484609d8b9ca41f06640ff519b8c2a466a8a0c5512375448e1d881b307a6448c8a0520d877e41de3099076a3f316d48fc50938c020384404909303f947968f28762a41706b40d28022a4131ab422f52078c161e6a902c0e103f9480e2bf81c8a40312642f951ff87fe10ac3568456a3fb17bc26d51fb8dc61e6a8fcc1c9221a1d8a8fbc811040147d62ff8199036644d283bd077041547ce3608eeea3e316ec0f04b738c361ee45b9456f8aa21d542b751ef8d5a1cd28f6c12502f947ae8b4820aa24344841ea51e9832207fa8f3c0a3213d479684d88f4a3c702540448022a3c30e1c1cf885110b3241442c51df8076041a427c909109d1c3e3879184a3bb453c47951d9885622a648488a90b0146163ac875b0cbd44961da9125230947468a983d6a29317648a44c538e8a1d8a433c86910cd2dd6487889991ce22625b9c7730f5d2dbe03f81cc96671d54305879695d7218454cc33107b1228657588a1166618540f581b716de16848e88b750b7e16dc54c8b73033207246298804a3a3168488cc1eb0c2a44628e2c19903912dbe575912716de47145ba91c18c2e47028e2caeb238707ac30a85ad223317ec31288bf18a7242440d83bb20c12dde0708d9696e30e440ee4a37874e0e441f8499b8b5a17ec31248a195d6266c2c4858b0b4228dc5ba85bd0b7e16dc5b88a9916e606d42a585ff0332072489a8805100e1d144848905120e2284303855f18a61ef41d391970f2e2ddc3b586132359314e54c81b50392203446488fd100a2424454839718a616042248766946f16842c585890bf628dc76a8b770f72465a76ac60f23a128de2fd860f23b22dba4cdc61d15d647145bb91dd078e470c8e28b77078e18744cd860f0b5a17ec0f686251182230c48288f9102620243dc8ed50be2085410b81b10b3a06ec09487b3153228dc10082ff039a05347654ed59dfe18743d787b10b3a1d64387821522320aac0f98eb506a60e6476a51dd95d647145bb861d23ba46fc5ba51dd96de476e30785ad0bf6)) (q (ReplayFast.packedGroup 6 0x4a4624c84f6a17301cc85292cf1dba2bec85c8607168642b45cc86ad1e160a3c94851e5a3ca1582967d2cf214a4bde76e8d1b0526029497b8f0aa607175c27552cf954e4c0c5cf807317424b3c57d5305867a05f2981cba1154e2bec0cc85f7154e16bc31188c32603467c8bc509d8c4642742b052ff837e063a97ec57321aa0e0a97dc6e30f294be63b987b08adf06442b752efa266230c8cf85b5238a07249778b9ea5ef1ab45cc52f58f9222ca979c5b70add49a609684fca17342e45cf85b720f21edc5d18aa703d616d42db8aa70366181c3aa918b032207249348804a1732a9c0d98073214a17fc0cc91c503d642e2974c67908454b3e89988c3233e22ac460888b117e224c2fd85b525de07242bf87630ece1d1435386ad25d22e641ff85b923124b3c5cd8b9d091a12c4978c71b09d14bbe30585b50322468c5cc875525db16e48c552eb91564aba974c6a70d5a120c5cc52e78186042a85cc805100e430489690b8a5cb1ab423052e38e8a15ca970c6db05554b7e3b987aea5bb44a431452d98d5a1da2946d0c123ef22fc31451a3915646da8cec5b50c51460e3b987aca273123427451338bf64b6288fc04b0845440e24580d3096543f624c84f8a17308240fe810f01a642e2877c70909d1435e33c841ea197090c12090d8a1730cf40bc50a591ca2bea84cc03d008215b2848c0650b3d41e6301862c9a5f12c427488931111266e3089182921316ec8fb49058c1e468a481c60f2339240630a911e91f317fc89948f78cde435a3e8c5b30fa123c630e90a491cf152c84c48dd8c1e424246bc5a52519234e2fb9138919f16b476a48cd877e41e211ac67304692326307899a917b08a487748bb843e440a45cc66b21f922de1308d2e916b099485c4869843a432a106c615041918a63078628849b087c12642a584420a92204c3f30811102e1f9840a881b0fcc20645638a96158a11cc21d047113ae30884ea8ac3152c2b0455d8a961572313c60f0c4d1e8e30987a28423185410842098c2a0822107c615041d1e8630987a08f4f184c3d344f18c2213c2277c61109dd13a630884e889db18442764237843a08da118c21d046120f6434883c915b23244564877919221da3fcc8c90ff11f0e47887c28fb723c43ed48b1920622c2436c90310d920a64818828911f239c447484991ce21223fbc8e70fed21e647c8878915723e447b46cd920a1b32443c905110d1f3648287cc911724144454847920a211a42dc9091155060e484818290af242442b47ff90b61ffa3fec85b0ff921d642d8874886b22f421a47ef917a1fba3eec8bd0fb9200646e88008c83240432047c192021f023f4c9010fd11b3646b86cc8c83233432048b391a61902458c8cf0c81176e45d85da915f22dc2ed48ad9172176a455c8b30bb5221e45a85da8b0322b42c048859162160243cc8ab0b0121de4578580892f221424b47ff910e125a21ac87708691ff643c843483071ff40c147cd8ffe060a002c7cd00091f1e3e380048f871f0c002520d8eda07bc90646218c1e188296dc1b70417185410552d98b5e188e3078622a31316e43049188a5af06ec10a47a58c261e9220ac60b082944c630d9130a34b185c8d252958b824a528dfc61b237d18f6350863ca1b700dc86d4637844218da845c6192115107e1fc841e884b0fe421247438aaa1d0a83ac22920e9063e2ab818e849308941244257844e095a319c6170c6518c630b86308c5f185c317462d8c2e18b22b9c5510ae515b62a8856c8ae315442b844a387fa128a210c3f90841108e1fc842289f3186427c46358c2e18d2221c3fb08850aae11482aa89f7186427d44f78c3213da27ec61909f913fe30c84fe8f6b186c3da47ad8c361eb23d8c61b0f610d4e11583528433187410c42138c3a084a10ac61d0429085e30e82168f5f186c3d747b38c361eca953c5bd254d464e3ac9192908308a442050c98452432283ec5bd20f941ce30e9072a5ab06e40ef528d8a364a32969c12d21554b4602080a88437187410d52cf886e14cc243525f8a22497c0968b9ca59b1234258505d8b5e183c0e691a120b94b2e24c84d8a59301cc0e552c78a721202962c64f0d754b0e0da838a882b15443a88414a2631d6c89851f783c207940d191e2a2af18748ab481b903624248fb52a78c2e4a9a960c6170dfe1c245ce84370a6213dc2ef862ea57f0cbc39a48919192224295ec42b211a116443ec87d11154aee5a18191257307ac0ff52b7a276115a8a3c60f228d1176041845ca56b0474959c12300454a9e30285370c5d220624184810cee1a5c35d480d8b5a1abc46386258c1e189222ec5510b6a1acc91287670afe23ec47e88e711922204406845d038a0ffc0c8856ca44b16d404186b324e60732910c4992377181429684d2a10f23d43af48e5a10e22849539087114246ec9109225065a0f64472886111f223dc45092b18d5e4abe2da876691cb218c47388e510c223e447b87730c362abc35786070f6e18b428087370dc61e4c3a28760a55b18540d9820aa55717fc0cc9176a553142c93751bba10e22848dd92a78b424a8e357832d249146ee8439221244a186c8df88a1065a1abc1ec886111f223dc3b391bb0b4e2ec2923c5b10ecd488684388a1244246649238ab0a4af06448c55247865a16d49239212a443421c450922524ae) (q (ReplayFast.packedGroup 6 0x225a5a1c6ad0b62241a57dd1cd11e5290e08783ad0431082e2b78ba10b7e26b4301856d23161d143418b9f15f646fc5d18a431732108c2d886ad21324e3c0ef881f036206ec5a183c103d6082a521c56f174216fc4d68603237e2e8c5cf8afb173618042b683ff218e1404856853114862e74070908d239a22225cfc56f174226b430185bf2316431c2b692a7173214b45ce842b0e8a0ffc28085b10d5a115c85788fb0ebd26b62b78ba10b7e4f445cd8607237e2e8c57d93d5032223945cf85a70ade2e842df862f0a0217f44d68393168644745cc84010d5a4adc89e842b173a14d452183c1277d44760f5856f174216fc31780a7215a14c40f28a43173a06c4070811122394f569e893d4a57b06dc90649ad91ca15bc0dd8b9f0bfa2e842df8393135a07948ab81f500e6029c52182131732038428d81310b4a100495e8b9ca627157498984b8a7af22444885087a10e15729eacb9b173e15bc57d88e50726077405080a70136290c0848b9908424f4e07084011b214f465cf856f174216fc30292a70c5e2e64280852d0b4a2e7421591bf174626be356870924f6225c486933c935b15bc5d085bf135a26bc0d081a715f6008c472808f279f0e4c0f2412f83ea04bc10953cd8ac2421e84d9086a7972274412820ca79321dc47e53c787fe136a9e2c8112182224c9b6d36d04114b662d892d8a78710fc09c90aaa78348d438f84b6a77f17fc0f5855f11ce227c0a090c104194ef60db8208a76f17ec2d693b6a777209447f53b9a11e18929dbc8fd276b45f431253b3817e040a9d8c599090d2e862b7928b17414ebe29993ad886e13da895d12b0c454eae4558762a7531d143af53a78baa12da9d2d17d0c4d4e8e246885aa74316242ce81dea73f16740f0539d885644e2977c5f70b46145c20092eea737049c0115399884a19fc26c539784364e56097813500454e4e9ae879aa723230c9c7c8ab0ebd4e361278070a5771b8c39b4ba197422e7c95d8b990bee188446188ab0b4646da9c5c0a103b94e2605081e4a70f13bc0a38734a70b161c2cd81e28fff1ffc0025383893213fa9c0c68721b14dfe7858e9904be3a029bdc89911894dc60dd81e4a6db15fc27553338a0a44e295dc56f0b822e845cf85f70b462bec47280a70c4a2304896839303ca07740dd92baa5830eec0f792daa4571c2427784ed0afe480e2eb8208a14b10dc2a14aa789020ffc2af480f8d9e1bf22b7d22b214a290c2b785270a422e649538b9a8adf203c2b79332912b0ffc3a2917e8adf48ac2db91bf1746181c3188aa715f615bc8639371214a290c953853125822e6c0848b9d01c222543c48d8c912b03848bf8d9907fe22549be8806912b12343a2917f07fe4df444a920309d1203e407933397322a9c8528a4300fe4dc4999480f973e48ac30393710b7a46fc3178ba3214a290c57d922b254e2e6c07085bd0bfe2a9c0cc9375101e201c0f4912d03f944ce8d09132a5c701fc991522ba6f62e7c5538ba10b5e42945218afb0a5244cc46188ab10fe467c30592e317424dec5cf860b154e2bec8528a430a5244cc460912d0bf616e42b7922b17422a9c57d90a5148614a489988c311564dec5cf85af26d94df60709344a6f72a9c57d90a514862e84294913326f3230c9bbd19f26eb06d48e253738bda1e6a9b8c5b5154d4d9e1ff84b2901f42945218aa70a624b045ce848d101e2d0c9b881c9100a224c8a784ed26ce1e929b8c1b10afe085427483ad26df226448787a4901f06cc088880f039144f620085fd227a157a971cb9900fe4b8a9b6cc5323114dae1df92aca6d3011c2115367821e0eb410b536589d22dd43d053638b3a08529b0c1910ad94d7e2d987450ae60ffc995d32b08b14d762f684daa6b7034c26d535998a6462a9abc88f102d45be3b9916ea6ab01fc2d9842b0d5a117c44187d526454d4e02f80aaa6a32264410534fa54217ca92ac74524a94d3638487a0a6971a9c2425349808200ec26b523389a602fc9195347a29e21ea9a2c601225a222c0fe85d709654d0e0218102a683126c32f533fa0de126c269533d89d24cee2ea87a0a673416c0835337a182453c8a4d14920c116062c090af08bd41e62db9078a66b01fc2d993338d5a4cc69399322a65f00f4055513ba2761572996d323221a419a995c57f03994b8e356846108be0ffc2bf81c70ebe064497152578dc61cca36cc74524ad13d636c84f509454ca621b84f8a64f1dcc3df5325893a1352991c1b503994c8621584eaa5a70104210525f8792086a852d0a524be4b4c5cd8607215a14645cc52d3a4be42948d28587254e2e6428692d317394c7e09684faa63b04b40be531b836607ac10453198bf618940f588bf2182082292fcba124be429288ec1fd223a082298bc4010abe12c4989c88f11494bce1258298a5df157c84d88c10c454ade2fe92b6a14b4bbc852853b173614f45cc8535173a2a9c2d986ad26264bcc8bc52b788024adc2af5315915a2442989c42b091a20144058893215e13a422b870908022e8c5cf93118b6e46fa44dc4e90e5e226c47452f38322181c57d819925e62e7a43ec45710fa12c2987c42b24114bbe55381b5154e2bec9778ba0a61b06fc011530b8bde13fa984c10f01a60cf40ba530790f224343d352f790f2112c2af52cf8d06108a85cc10f02ed429685290b925ed) (ReplayFast.packedGroup 6 0x6241a954fd874e1ee43a987948e1f2dcc3dc87730e1d5336a7e94cd1b7e0adc6d354cd85725332a7ecdeb1eb60ad47d354fb8572408aa7cc7b90ee61ec417c94d4a9ef001c00981aea9eb2034450536b871e4daaa79c01d001e042aa78c2430ea60deaa77c6ad13c153b62648542a9d707dc2f954e9807e539e3408248a9cb0cdc1f754e3a9c2148c28e89daa9c3278428689f0a9bf4b044c9509d8b464272a6ed4dd074e1ee480b54dd874e53743dc83991f5953761d387b907de536e3dc877305e61ec2a6cc0e102bd535e1a283eea9ab1ee41d383eea9a714b431654d19be20ad47d654cfa7ee1aeaa66c2c11e714d0e82d934297ab182c3a88bd522fd5086403912d03f53e6679082b91d693d2e86486db1e6b41d42f94f25a8421d9a6eac2b71ca936ee1328f249b4736ec6d182b7056a37526d1cf4b0572368a6ddcf991e6a0b046dd54cba0b6521408154c9a1e6040ca2881f6a98f18040738202840b180c2db863083f707ec2e58204a98b14a428e8a0ca987012c01154c18b5a1892a5fc5f90c4552f63be85f2a9770f1c95a54b98bf2147431154b78c1615caa5acecb07c63aeaa59c047296302fc08254af81860412a56c5af0a4a01fc31491a1264552ae1138225053152a60248572a94f0124026856ca83f06dc2d683c1239e507c31254a58bf216b49f854a3a30205e2a50c17d098a05d236cc8ab233e1b6296ec5ad0a464b748db549fa45a1ccaa4ec5cf09d1526e2da81c8a9230eeca4846d98b6a1b648335499915646e2a4bc5b723811b6636c81c8a7af123438484b727ae1e82a4ac3291b11524e1de9016a92316d496081ef103e45c4455935983224d629f5c3c127d64a4aa47c2510d4952362508022a91713f427d859b291317bc10d51178b72445a369c6d30945521e2dc8486a90b010c023856ca56b51b495a8489a8da086410b81c10911520e8c287b2a903047c0928022a8ff025c0458022a26744cc8e253078f5e1c3e38787b0891f149498344358b9e123424788a91166015c21a547d8b5e1892a3dc33b0f720fbaa3cc76d285151de2f684d2a8eb162c2cd8484a253419c894914689bf0eec8d344478366501a02dc1b50bee152c2d7860f03324dd40f58805100e467c86088a9225a426c461820903fa157c9f684df00b602dc0198145088e12ac08c87eb881221b43f55473887e049c27c52f38d4e4bcaa38c6671b5243e4126546fa3962daaa36c1f3037e0852a35c83108114bfe125838aa0db07cc97f46cf8d9e41b2a34c60d28cf1bec3cc52fb8b4617fc28f80e10c46237446085d71116426c25b92fb0ac1519637d84daa8c707cc2f95461891a13b298bc7090f494c360e0930ca1df1464246842b21dd4bc628c848d25e24c5aa2fc129042d511e3029446a8bb03846bd545b833216a40f59170a8b3472c56a54578a6a18caa2ac5a70b622b0a8cbc7bb232d514e2de91c0a8a30f0c9b1c1290431465e9b186310b12162c8cb53c9a7921d9a9b1c5e30bc20f1c9b183c70f5d50462da9410a89f0f0c10c51d98c224762a26c5bd0a7a18d22c0c61108561602a25c6ad1e3544d62ff81b52269206e08780d310360822a24c1eb2559511e29d8632a88b03843008200a5c716d497154438b6a01cc991544181c6363a96dc38710aa208c96d53138bfa1004989543f90561f92a1ec58b0c61229e453943f287a3e42a1fc2af057636faa1ec2b51b89229e79f88a71e7150ee15782bd1f4d50d615b8fc8914f0ac46d3444d8b5a50d2224c54b0892227c453909b11521f5447a81cb089a1d928b8c1b322e24ab2a1cc04b21b14c1e03f905c8aef10ac9834563a3ba1d9a224c54b0aee158ca1c81cb100a1f5445488ff089150e62258453115223cc3b254378b921892a1ac5a70b6a2b4a234c47908d2167aa19c6970d2a167aa18c719063150aea1584f8a85f17dc2b0542d8a3244f2a15c31309ed4fde33b93f6a853502c3115427814a0a62a12c6a7053147962fb91e4a84710042af5421a252188aa0fc5cb0b9241daa0ec34105d5506e2de8630a8332bec8335215a42a4dd2a0bcd6d19f6053470654158a52189aa09c5ad11b94ae62fd92b892070ed40db890307a550468cf9322a81f07b4100540da2ea071aa05d159117d44fe896913ea813147c07088dca80f0664482540582764212a01c1b512094bee3a292faa803169498b53ff83d64ff60cc85ff22ea4dd29fdd37520f64a4a9fcd3e91021234602281028e0b032401147018126008a24bc7050e02234424b5379a6f2418a9fbc6750f29446e88d91caa25f06642ff912f228d4f663a293d8a7eb4cdc45f53f387fa17ca224c4490ec94fc69f18624a7df02040ae53ed8bee188a9f5c1e70f494fa686092c0a7cf167410d53e5a0c64f8e1dd81ef117e430496d53e183de0eec95653df8cfe12128a4c90d22914f7635a86b70cbd4f6e1278294a7b322ac83353d58d9e197a9e8c8b310e610229e5c6b7082211fa901c111240613b29dfc11102ad4e3e08882089743230c8cf88bf109e06d40e481cd032201cc5d0536b86760faa88ec86f08112e8e0f7936a97430df414e834b173f092c1c4483190ea20c2388c7110e1a197a5cec67f08452e6e3d687af0dfe0eb49e584ee935b008c098c1f50262084a2b7c6ad0b6212342158709173213a2105c56f135a06ac1054b99a4f6)))) (q (q (ReplayFast.packedGroup 6 0x17dc84e41bf837e084a991c2af28691ff62da93228f9b153c3e641838a9e060a1fac3f50ff955a63419568ab331a4c87154d38c0a534a367c0c30d9d51562da9454846b087411a48b9806622e2ab5c5b72ad5565e2df91c0882b16e420a55958eda452a8b4d1690419523627e84fb087e5232ac9c6210a4623149168736a1cb154487244f58be6032c27a559180ca119c2214d2f891a34baac7c1bb03ca455c8f1558d878a0faaac5c17f02ea04b429f4f4187f20fec32886490b723d02ac4c6510c921aeaac3c0a10d794f5e28393d6a3770fe41fe91baab0b16dc301917eab070ff41fd85352b0304b427c557f87f20ff4302853b09a552f61fc83fb0ca219242de853d1e8311fc24080a50d753cc61a283a507e134ee7a08d3b04ca09ac79850498a723dca823c0a72af93e3e8238fdf0e3e41227b5c2830491250635689409e8335a47c7825d1ed53cbe3c282e49a730fe41fe85530c1652f48bf48b79a4e3d0445b8f2f04ce34e2abec3f907f61704242557ba8ea427aa81d5031f454c4e28d93129a171afc05786b30106342a7b9c3f907f6028c2e084809e83349c6a48f4104ba3dcaabcc5f710264fb2abbc2852aa555d616586fcaae708ec1a0829eaae3270420089c8aadf27b44f1840113f922f606188bcaadb08ec1bd44a18242128427c52f1885618042d984010332157c95b889f11264bc2ab5c6030ad955a62b4842491f316a447c46d78d261b5c32f55678b7e46faab2c5970b0a02940f25563888a1512ab0d3f50c4d32962da8906994310942694c77994a31dc6504427808e19fc21353db81164f6aaafc9d913a2507c4c5555d97a22f3ca0f8b56a9db186430b94ecaab70bb435253898b2e16149c448b5843e22d2aacc16d0691555e11482ab0cae008a63bc2af18ed5556006810aa9cf0114a734c45988a31341578c48aaa719ecaa8c0450491553e13482bb114155360f792acaa9719ec1459549807e0922644c27f1911551e04395458fba20baaa1c64d0df955061538022aa7f0ef4597553d806202dca9dc0e9047154e63288255004554de34c8256aa6b1a6435d553385520b92a98c7bf0f2d329e5ab840116a1325e1de83bb16b5322634c8c7f80c6095a637c87f24dd31b66378c7f18da09a464b4c7f84c6096c63f4c6f98de329c12f8c88aa5f079c3d3552d871e0fa2a95c4450a7d54a687c951eaa4f08ac12794ff0cb6008a14bc251052d50fe2d58bbaa7130e4c9c440e9a87e03a2a8dc0552a35549605d82a4aa47186c30b87be8d931b241525521827e0412a8fc0592a35547602c824caa371a3c12646f38de6197aa8cc0590d1a0932a8bc1eb0bf607f29f6c5a327d9502ea058626aa2b204c3135513806208c2a88c26904d634fa075c0330812433c075550f805636a2a86c0311b51542e86a842300820a7aa84c47121a91f7e04388750fbd541e05c82a4a8bf0f0ca2f55058b7e4692a7ec51109d953e64f389e5004552c601d816129614d3e306934ea9e311dc33c804108494efe28493bea627169498954dd830e031c01154db8b5618a2a6bcab323122ad2a6ac7a1121e244444c917d09d215e431154c98e124dbc877500d8bf645543124ff99b8a3cfc1608fc89feb010433c847708453c9e8068fb70e52402a6d1c6d50d020b4437e4b738d5e1ab45c349579e3a24ee76387291e2d1b3e167804502150fb6356896687d72dcc3ac83a70f720fb43ca8f270d9e1dcc3cc860b0e8a183430385f529ba1ec47fc83eb072224ec7fa43eb87d60cdc2fa800f00420074324810b04920bcc1a98da3114220344d943ed87da1834a64493b901a269c4ab93791275532679386cf0cae1924a6a83370df9527e3578ff79e9e353c12e8f7c9feb252c4bc913513f53e5e2d68ff50c510fb63b983a70f721e5c7cb835b07d93fd6a4f88c49f2f53741d387b91fed3c9e7938f969eef182c30690d89e4f08a4112800d00360e9c7fa8f771fea0ab41d38b730eb61ee41a094cf1e4d3fd61d387b929ad3e5e7cb8ff929ba0e9c5b9875b0f72533c45086af1fe93e5e11483a704561964112801f001a006c32594dd16e6163c2ce87b90ee6186c7cb94db0f32532437e54db801a006c306810aa8f7111435c4ff9874e51ea7a3c00d0036040a793c3a729ba3fd41148225001a006c7a383211e4e22847bbc2e505c61bec0824f27844a089c115826904c63c9a7a3c3a729ba08ac1128ff91eee3d1a7fcc3a70456537445083371f5d3dde7fa82270456097c7bb4ff584563fd2367c3a70f721b3c1f74f798cfe1a0c3ca4d338d5e2bba693cd2704d2098c1368d249a4f349c135825f1a6536ee7bc8fce9a4f36ec6934f799ec20aec6f8470f9eb237a415d8fc68d9f0cdc3dc8773074e1c3c7a4833f0d9d3d2630686f50f313b4e35788a094b739dc748825f1da51b3ea7c870f0d9e1ee43b98b730b120e9c9fb94dd0b321ec4a6d87530f2e1e5430386810cfe1c5c19d8543114211fc52d8f791ff2097c7a454dba9f21c3c36787b90ee62dcc2c483a727ee1d642cc87b10ea61e5c3ca86070d020d4ca7f94f10026002c1c188a107221c5c0548543090e296c9bf46cf8e1e2dcc3ad87590f721dcc3d882ad29fa1b3ca6d833f02113e5e7a38f97056a374aa6dc3a70f7253f434094db29a353447b055039eae0ad46f354f1871e53c4a80c38329ff) (q (ReplayFast.packedGroup 6 0x5bc624c852f09b15bbe1968af4addb0cc41ea56eb94f208ec53b56e981be0802251d05b09455b9e19383d8adcb521408254a7882e4264a4294a7009d4e76281939cadc716342f956e181fe135ab6fc40f0b7243b40468480a16b16c4356842b0a964f223b0d0b50ec15b7607f817eab43181429695a1252145a6198811122d15b6e296862eadb314f486356d78b7e18bab6ac5ad225523a608888e8ada70a3c3604a0f941e14542938ac0941f282c2868a0e95d7526457556d1a9322182b67c7170a815b367658d2304ce3a2a9e2c111091a4f1410056cba0ca5b26a4c881ead8f180407083312d8b080493c83d89e331ab478c567b876a06dcb3d56c3814a05dab60c3b107a50cae19583d6ad7f16b4481527f8b621ab493f56bd8d5e1ab45bc56b388025acab56c3b92d595aee21593c8ad7317f420086ad210d5ade11d8380ad6b08ec175470b8dca1ba438556b38b4e17f42ae56b1ad6215ecaee56b187625a52b57c48d2d01597644f88a5229e223cb2e87a2ad5b45642bd9694ad574a2c5f85339855a4ce2b54c8ab22915a9e19692a58d5e4a92b52d0412d4719fc20f50878b62421ab50c4370a66570ab4fc7530e9e197a9d5d3ab10c1233630a81ef077e1db446687a3021e242c83f848b110d1f163e287e4a4c31464930569dad1e2ae2b4dc0e30dd6365ab4cc5bd0a6218b2941c2e505c61b8c941519b836e466ab4bc6af0ec15a5685a8762ad271b7c25156918a124232b47c40121ad5a36215887cad1701cc14c56898d5a4aba880c5b7220148de1eb923729355a1e11d8396a1db0fec87643f5849a0fd441d54238bfa508c84d88f52371236e0c8956a8e17236c38548958fc61f623b4c8ab10fe1da444a8456ad0b21841eb56838d5a1cdab40c52101c659fe37584b6a187430c0ad50d79e02435c785457d8afa221ab3ec887103959ee19891eaacf319d435c5677891a56f2419c8b500aa20cab3acbcb091a141c25b56738ea61d3c8b156718a664202b37c6ad0a321cd2b36c5431df549963b092650e5d59ae246889310b615f489c566987620efc5e956678c86191c3ae5665a226095aaebc6510cb61d74aeb5431844e50c2b31c64b0ca61ae2b30c6490ca21ae2b2fc64b0ca61aeab2ec5d50965596e1d691c8acb32a840408a10acaf0e3c1a083f0acab1ab4b2356538d5e3c6a9c0c04d270159463569274ac9f1004781564d891a56f448548af90f222bab25c6b32c8d59267bc841eac8f1db41df921ca99f44c4a6756458c8a193435d56438dd61cda458d0c1229e22c2b20c47b0d8158fe299931cac7b08ec1c15501aa020deab1dc51924cd158e2b187a2ac73192c32c86fc8ac71abc2b15637827201c2b1ac6eb1dc158ce2389099084558c6375962f8652038c6e6562da19217cab15c6d5055558a6112822905c5588614f93dd2c4112e63dc8798896b12d42e384b8ac4f419c9dd92c0ac4b08ec17156238f7257fa97ec75525f9588614f82950d3241c2998c07d0d5e4cc28eed1dd2371587e11d941ca5d311bc974561d86760fc2b0dc33b07d1586608884eaac2f017c05446858d0a0b64aa856158d06584e02390d8ac2306cc9c745858b0a17cab07c67d0cfe15cab06c33707d1582e2d385b117b9582621d8486ac0f01cc0be514d87824532b02c12702f9452640f9148ac0722ac4299067070e1d141a5837cac0310fc27f55ff8ee61e62afec6b30bfa1004ae855fb8272008aafcc5ef09f157de12282eaabeb0efc8e455f3875a0faa852c485214a120a5cdc111173557c633f9438abdf10dc25055ed89f613fc21b8546a5fb462c2dc92fcabd71acc23055e98a3e52faaf3c22506f157962fc947cabc71a143cd5479877e51e2906c1b3241928ee35686af1475450e2de853122854a960f792a4abc34d442755267a4ce1d9aaefc32d064e22828cdc3b9233617648a2514d836a07248b888050bb24532aeec1ef076247aa9d3c5c9274d45661dc83d723d621742ec91588e0316f4298843708fe121c020870091631e8c2ec92ac8dd31ba437288b0abb70eccaecd1212b2941ee1d881b32a9a41ec88a48e983de0ec48b44891912223a296fc7b725bd50c632982290cb250c2aebc3fb0aa6167aaeac6eb0e65574e07a80fb00454b562dd81a325a9432ea3a90cb053d57462d39086ab9f438c33a95429ba30be417a87b49afb37442ad8d7c831f06e40c7539f8b124e7aae6c1bd00e1572e09295c988764e32ae3c4010d664112926c5872499571621d8070aafb028cac4957cab87121c24095c18cf24362adfc05f007602b2535c5210a3a141c53555bd8a9617f444355bb92de25c40114d338d5a34ca89dd13b08ad56e60d595b4ab6f1c243d28b7528c156d61c9938aab670e0c1bc873d06a556c6099908aab5f06f404881deab5b46f42c4916ea87b085c10c85e3287956ae09693298a664ca2ad4c76d17ab1c249b247af8ee61ebc983858917a9569e19383d0ab4b16f4298862eab47086410b858b0bc618baad0c5870c5d567e096871709f95676309914f115217443d1559b8a6a18bc2c3858b09f217bc109521f8bfa508a808c5fb243d3c9e8088f26a85b1694a16532d8b6a4cb2abac5ab236d4cc62da9330a27b169489e52b78b4a4ada3b2c5b50ec955ce36a9574aacb0e3cab95539872a5592a83c2272a7150d61589506a13b) (ReplayFast.packedGroup 6 0x5d82b4ec1b90342077aacfc5010a0e5cec5e55119920207ac223928b224a2edc5de8bbb0c02418c45f88c1218244b40db880d04122de408780a12b6a0cf4b98510d8e122c32480d125088e21f42d3854b0c2a2c2405185c116162c442fe851d036e52fc45f88c1118622a484d88ab08522404353972b090a56d41ff81910abd24062d3876690fb4a2c587444792021834892887d088e443455c854b0b4e446455e959f215a2acc1e081b70c2a4a4c8a48879104a10ac4898ab72e0e1e92acfd125088e446443e910d1572169cb8f8abaa2332404baf887d224a111c8868ab90bfe169c2a5890103d6185455d8625117e430488c8ab3036e22a4214842b2b3e2ada88cc5392ede06dcbb9510d888e240443e91252df212943aa94d70b62446455d4447888e240429d90c7288e1edc30690ad10fa4494bc0910d17a21ab4bc1560783321582886d10d26e94fc638987b4888f5d7422352738df603fc86bc3ab2e25111e480887d224a435c9f88539088e06cc0f5927326ea20148609772a4e716d40f59125179e451c45f88c32182467c19e9606888f449443e90d703665a74223927317015a765e7922316fd4fc60f58bbd225e2eea86bc87d12024494b9b84df1779240689289010c0e42b486b8ab51566146435693f1157a524455b8535218e5a72a48c5190add4fc630390ad15661ab428c87730f6e46fc10286330b122ae429a87ad2d722adc37f8745091a10ac3c986e31135435e480887d224a4fc4a4890d7178e4fec5e150d7a24a21f44808607215a4fc4a4897810d5a435cbc1d2eb2291435e28c8bd108024bc486b853517995e065df93fb177549ce2da86af24e64712a48c9010b6e181ca485775970643bc5be53f18b6a06cc30390ad03d6449430a87730f6e46fc96f82050c6631a42c483ad0a6a1eb495686ff103a207c41088252136467c44c93f1176e2f042158884a7e316d4bba939d1792066490f49019202449443e8abb0b5a4fc455a563d875658f29f8c60127e15dfe1d5820aaefb416c08551a3832223ba480c87d120216d40f583bb255a468c40f577b91565a22bbcd49911852406480887caeeb4dd45dd4901a24a5dd426f8bc5179e18040cc8900aeeb449426f8bc5177a1804477819112030eec480571b888a59be3df966ead1f0eb43da5239901a2de2253c4a72b7921f68928a7b10fa183491c90ad288e14ec8d28b090f6e431c2c386ad16262c3c2a585b5036618541e092af2e224874479842b0bb24304108971b161948e68928b1110fa29ec91c968f161e418c45f88c311565a248608b090a725dd2bbbc0a506865b72bbac1b303de5dce104810f26095a3e89285b512c6257c99f8b090d5a5d6c97588c2a67f183429c80a52312103c3a684830d6a4cfc9ee487da24a29ec2da81b30c2a2c2c43e8b132ee6181c8568b090d5a14648778b0d0a6a431cb478b0ea1df14648778709091a10ac44b93650ba221e2bb9d41f162157968c585730b72435243ed125161629ec2da87732bca181c85687b71612081431986ad0a322c3c29a85fd08025ae45868745091a10ac3c986e310f957968928b0b14f62c449f195e4aee3148c28e8bb68537598c14d5227a1b2489cba8c67f21b148e68928a7b15da06cc91c8607215a48945845239a24a2c4457697712ea248e4587575196165cac3aa91892ea22c22bb8c5f910195dbe54d92391571590e1919642aedb0adc753576b880227a2934c53524d15da646a824caecf44c4bb2d67920e21e4a9cdd39b09f15d8e07f8174aec3574c0ba5569809655a2b54d6a923715d7e3db9446aebb5b24960575b8a4618a2886d10d23715d662c384f8aeaf06448bb53b5a76a2192b78c60d01fe1becb785755a86e0f4aba9c6ad1e05567e297959eaea316c429188c729b50486b50812121095d3e0c888dca86f16b4a1b54a78b8206a4a5351e9a3d2462aa1bc85d10ca453c8be9436a47317dc406514587a6451442f912d24715d368aa8628ae971d5488052dfa37e162496f57498e8a4402ba3c7251db95d16130951aae870e5c76b57418d5e1d82b9fc7bf1ded4c160529304ae7b043c84247358d5e0cb439a573b886e567ab9ccf7921b15cde3aa9188adbb14e4b6e52ed8c164bb2903c755240d4bf630592fcac0f06ccb03573585f61ed2b99c457216342c48dc573182ea06440699516ae5f59bc360965316f14ae6460912d25715cb608f817cae571abc57644598856140c22c5729a15e49bab46c6ad091a5a32b93c10f27795c960348256ae470844245848d021e4ca45e5521ba436188ab90c67f0cfa45fab8fd01115795c769298b82ae37043c85552f7a5ee071ab8cc043035d5c5e44e882504115c5619c8174ae2708ec1a182eaae2316d49e4570fa22e0dbc8c450fd8a5e43f2b86d5d305c55c2e1a18174a59b14749665367891a4d9ab37c6c12895592e291851117b558eea408174a20b14e420784d4812f025c0ba406b80d64412afec5a72c951c2e35795fd2c7610acb3787470e1558ee2d8963aa4a716c492957098d5a29f2b83c6ff2b415c161ea927904015c0e0f588e6a86f50dc3d1570183de5bf29ccd39909a95bfe04d81a703b95bf61da81b723d55bee93c96f4adf314ec86356f78c8223aab7ac60101ce0802b79c0f702ed430e861820cac0f08240e6810f2c0d106e3ab841b0ae5))) (q (ReplayFast.packedGroup 6 0x446283bc1b720ed586608885132d1e18a42e585c70af208349a89618ad430444b8b84eca9b71494a6d568f8a26189c98188beacd71c5427f55b18dfe4f2a8afc43d2b61369e15f8da6970b457c3134a3d947a01fc5c24e2f87fa0fe426d4d799af20534717565d8e2e4f2ab21c74511a5240e2d78902a8fb20148cf90c1118651f2b1dd08505fe2a9aafec4992c0124062918900a7b70cf49ed55fba2fa208ca3ed47d0b964ab29d2d3a512214c0e44990c10222083c106857f260557be29491530c51579e299973aa1430e4c85055dd8a6657ba913c047244d57561da83d6a7e7154c9f955c383665772acfc5290c51562e291852914995606356872ea063136c26b84990a893f368188fab05663f32a8bc22b2bcd52869458a52a79704b49dcc52f2737126427d53738df61e6a2b4c4d709b215a49b94871900221c29c4c5f70ab94dbe2ab855506a54db624c96e309fd4cfe12795cca143029c85053098b7211fa900c61924014ae620e856ca4570444915525789224bd2926c1332bf548e6371872ea407044488151ed86525752895c0732ac9446624c852b154e136437f9256a207480c2bf84eea1970ca439b4f8ba55e1a9c5d04f658e2e2a9a6b2c08108bd2a9e24c852b275926be246856f82224db2203c5fb2572188a08fcd651eca09747c540b5823e16c422380b52a0a449430a928b0ade02842038bcf170206dc2a586b3279210a42158bcb0a5e1264ac0456f888e02d49459505224a101c5e7854b0add21f619e91ec8adf047c35681b70b62111c05a9505224a18549e4842908562f2c2978499252213e417f931c880f047c2d884070bf65de431244a1867a58ea203c447016a4a2c08f85b1224a18544b18b0f12be06dc2a585f70c4222fc46188a9115610a42158407161a0e4cada96ff0a5e126425081a1273504862fd93b92a2d047e05a89af0a72111c82485c1014615bca8291250c2a5a74090887d139a2f3c0db85ff023e06440d38aa722062e02553c5a70a961abc553411fa24a111c05a9505014617044e6969d0a724124ad7924d0902104c01180f7023e05da43ec12103d6111c4d780a3016a14e42d685fb0c4a22fc46090c1225a21f40c8951701a65c9c0bb487d81461704b4e8539209256d4ad781df249a06c424384810412597c209810f2de6008a090c447135e028c2e0969d016a14e4824856f2a0a449430a887d1622257c2fb81b7024206440d390cb22070e4c9c491e70b22166c0de84872796008c35a849d01ee4d3c0638176a197169c2a58aed2e562a9e90993c911ea10a484d8aa68243169c4af95051622028c2e0969d0a724124ada95af249a2bb42409213082623f4011917d02424fb42888b0c935f44940db8447016a54145de856f177617dc584923903d6418c05095b5117e23040c890c1225a08249849516920314445dc488187265bfa2b7c447016a541489285bb0ade028c82485392312103c440874509024cfc21b89cd1386257c2d685110bf644aa2b7c4470b7602d43069505224a2ef42d681b7161207ac2fd92390c4a028445f88c3218222ac1048763021e1d1419e94a122fd02d6223912521964dbc2d880b5178a181c2df95670c5e2f1c2808535178210ac4d740b5888e02d42df936f2ace181c31785010a6a240430081eb224a16c488186ad2b3e4464050958b0ade2f24ada8401036e0f040c8921f113e597486080d301ce0844105810f2e15562e5e88bcd2b1656d2acfc6ad2b3e15bcafe8bc8ab3f16c430a8bd1179a152c0db96baab1710ac0c892b6a6df440c22391250c2a02d430385bf2ace42b43178bbf176e2eec29a8bb916121c2424681eb07821e94485876d2b7946c62c881bd236144662d88615036e5dd2881d28b088d24068928b130ade2c3228bc5170bf22402865c61f0169240631188a5918622acaba470b8e124dbc89c4561a8661aea05ac0b5224a15845e2844725162f3c200870b088a1efcb8d83932dfe1084784470b816a16c4223928b224a15845e28bcf08021ab428c870b00e602842308b810f9b42bc47d92528e174494223928b0ac22f3c05a8bc50a321ab458884010c021dcc2d884450e162e04ada8191243e4adc45284290856223c5e5812d067a1c5cac5910309fd1c2e28c86ad036e10042a589cf13961e7c2d8861524a623cc47d94232792213c857922d032210ac216846127422f2c38582610e2e5a3c1c54561a5ba02d2203d25315d902d6223928b224a240405a84072231139e37f87092ce22f2a203c1eb0c2a470c5e29669179e2f4c3b691cb036e242c48895bd10465c8a05ac9012232111c05185c12d3a07ac94591250c2a470c4e889cd1396273c5e28bcf0c02152c2d383bb036e139c108881d103e208484d88ab10f22264909842917020e4cada96ff23ce0644b5095c3037a15842af8bcb0a02008c3a38749080e10cc2189461016a1c0c97a834d0f99139e89284470146470c1dd928b179e169c5e2860103d6043c27388f31022484c5c095b503220cf4927817489cf043c8928447014617040db928b179e169c2a58bc5139a2744b4e8615109e22a4214959f17020e4cb7f91e72d42570c0de8bcb0a02008c273966b067a05d486580d301ea1a9c10586eb274e2244397559f836e44944e689d1088e028c3578767071623ec125922d2b3e5734b21820b0672) (q (ReplayFast.packedGroup 6 0x312623486c0800b200417b82f505da382474b8c4718921a6474e84651d5200d40c09537000e004402880051b0e429425284a91d5605c40824e9d8b1601b274bd7950d8e0adc41384dd07320a9405d8e129c1339f41cc8e7290032004a9a482d9dd20e6475348018cea0bd41768efd07323aba0cece95033a3a6c3c68ea0833b3a540ce83691d3d0676bcc86611a1e39c401a8e091d3a3a541f08ec9105a20041cb81c3033a156c74b86c108de5e6a764cd0f1ce200d47048e9d1d2a0f8443482ad058236141a481712f353ade33c96129c131a4c7044d0f86ca3a5441fc67b2a691986330883e80db01bc12b806d0b3d20fe74786992f3220fc12b83970b9a1b0241fce4b1cea00d47478699189a312c31e979900de322412b800700220144034806d0b3e119475f8ebb074a0da41aa8ec91d6e06040028d8902065e3c0be466186ca3aea31ec66119125e642c4859d03be0e5ca5a869507c21aec33d86770c7a0e02330d7991c8e3a3c41f8d0f00521a548718e9b0b32162436086bb088a198433d86790cee39c474b84811d3e156c2058873105e21a415682c11b0a3a540b883e1069138268718e9b0d821aec22286610cf619e433b8e711d2e3a7c2ad840b10e620bcbca82f31d1920febcc86951d1e438c74d8e472f123a5cbce82ff05e6382436086bb1d1a11ec33d86770d8e3a647388e9f09520adc86d883f2a495e76bcc869521c63a6c74e86c108f65e6e38e8e98af330a3c13e8e8eaf1311dcbc45529aa5208dabcbcf211d961c7c7915795856e21a20cfc2b7033d5e4e08180c104255e460088009015921d6168954a90e339ec75d825b1d291f1e0a28d888e7f3b2c70d81431b35087600880090151067e3368239104e137436388ba81bb1cec39f838081b705b401d90a8800b156c10e866f07e6036c11c80dd000a1f1c43a880121b6039c0cf40dd81b20374438819e81b7156c1f98827105a20bc3e0880110e6067c06d90da833b06040ce578f88f21b02aa2c671006a08da3f7c02d2a8a021a31bc0bb0c6e04643f78844af1b199c11b578b8be2086aa45c3c90e2e04eca4557898cf21afabc3c53d0c5b16f43164b6f8b662dbabbac5c121da008c0488480ab1f06ec0f2958f2ee705a40f98212935f224c86081eb135d566e29a959aa94f06f409182128347028c2e08609081e445c29c94a70902068c87680f726495b760ee9633218d1bb615b86ec90e321c420650a58ab623de39c88f6a03f42942a34d5b9ab6114c80f56058dd61022adbc49f09fd1c2e283870aa79b141cadb4f31830e07da797c5a72799101e0518345080e0e3c0ee960501f603d41d28f3104760fa414a952706023cbc1bd5605880e0d140518175071e0ea41f4838f068a0c3411d829493071c24b8f440781460d14203957d130606f40dc95d302ea52040d38b70aaf717dc2fc85fb164154e63578f24a5ab17e479249838722479a20ac5fb1e49101e20380a3068a5b743258653001a34e486c839101461aecabd440781460d1420a8d392db2101c4c14d39844a089c1ca82949307089411386530c9626a435d88b6880f5d7c20a80a3068a0e4411282270ca6192c2e0909f03ba0a542cd81910d76121c45b85011306101c4aa441581464b541a285c1082a55f4a9c83952e1634e2aa2d545046934e600e83a907e207dc69c441581464b541a296dd2eea03ec07a95d321da17340de91e7072a1054305977321460ea405183452ba658140de91e701f603d487694812b9a541c950879b0f2e1bc416b87b907ba1c6418d4f258b5a3c92bc2c501290205f2b02c5332c095e0e25b935704055e064559212880f16b420357798b5a4c62bbac0a3068a05d496a860b294e5202bb9c0a30b82120424281650d761a64ae64b7181462dc21e3c3c707d55dbe76c8ea507323b329c8c5ad0d5a4e44310576183ca078402f803d29b93fb6bb08fed0e423f92bb0c7250e46412aa27c1bb289d5d7e0dd9450aebb06ec8ab821302fa07cc8f153bd83de4ef2ba4c053004e0504043573b8cca22d4204886d10693fe690591009b4f3fe46d357318af615fc22f51418b764502b95c3bd24395c9e36e82aaae4716b4314571f9126453c276571b83225d22a86c2692a195c5e79e8f4f04c63ca27fcd7171ff20aec6f5571785820af46e24da79eb6369c7fc57138ee6181c3db8796ae1706ec84f456f912643042b75119a10a043c1989118ae0f17e428f8626a4d749ac91a533b879a02d2276d33b09d9566e095959b0bbe178c27c859b042513c627887a3121a244443c88232d43174c10844f18bb217445318210841f083c106857f0bae17642788b750f4d4f0624685090222180407081eb04125a8440e882111161fdc9e056ff837608621f2cee71d720f9476b56f3827e562c2938bbca3ef219c8ea507b876207bc2d6907b255a570c860815323ed5b8e2fd862496ef04245bb56bb827257f28b6c1ef0eda45b43145303877e0ec45e65103822243044499303075a1ecc37f9102ac33144c98188bf2c314a36946954cac17024cae455cb814a572aad6c7b72b5950be2d1942ea713168c9c455bf8b5a582a90fc5a5243d56be0b095be8b9b1704ad741bf83e606fa21ac5cd086911262d98448a70f14549c354cb8aa2532aa93c1892a4d4bc628392f08e631bfc398568f89361b8288cc15b01a6) (ReplayFast.packedGroup 6 0xac1568237105e1f74bcd8085027e011c08493b3098a382c0a48eaaaf37014c70590e9817e43a2bccc7891d6939267248e7eaf2b39e4b85c2b71d4958161408d8a9e3f21b4b024eb3ae163632754ceb3056e3c7a724cf05056e3aa26eacdd51c915db675682b71e295d86bb68ef0adb75a14bb082b52db53dae01f8f6aaec35a1473982b92ec15c7e0208b9c9f333e64b42971f05720ad4bb0ce850f1a3a2ab8fcf992d0a39ccb6dc2c12db63abab42cea7056a39ea7ccd71f1f324e04bc496851dd60d9476d5685ae3e3e64bb096851c9e1e3472c5685ad0a3bd41b28ee4ae63235445a571fae160d94b8f4f99ae625e24b8587891f315e263c887851ded5dce78a84531e095cc6b98976186e25d361b58ed6ae63182caf2571f9dc20ae4752570b9de20ae475356df9b1a0ac475356db8f1a3ad2b50c3651d715a162ad892901be038c5905659855a0422b0dc4450155584e2ad80370f3b060439c879c91ef156c01b88f693d72c944f59612ab1f16d48bc49eb875e2c941e689eb17d2586c46449eb93d62b3459285b52b1e581e1e99301a6022182ac7c1992c0d529e03f85270d5a0f5c430887f233e27b6b988b6e93d72c944f68a6713d62fa44649229919647ee4338a9897b34e5447849ed93d62fa446488cb10ce06ec91449eb93da27ac30385bf0c5e2f6453391fb135b06ec4408393169607940f08541011e06844d651fba5162f9c2d38b8d15325e044304bd98b7e181c8568bd90d5a16c431789eb13da563c0dd91a303be455c2808393034e5a741b78367171a008c19694a724ce17c48fd5229a4520f4ab0dd1d7178d584e8938b62ac1b06ac880560797ce54ee0c8974a8db306d436c55158bf607b406f951489db209448988211132044438484ec9c33386437f87a4906320c411a53e7a7ce487aa54c04d295154961dc933722cd533e1a380a102e913be215850f09dd348669093eca96b16b42ea85c7285152ce38f872919b151960cc855ea87717ec8bb53e7913e224c9ce509982524ad4a42909902e94f462ff9606838b50840e253bf81c226bc3f893bea78b0e3cb0d5393874a58329b4c03b01560044082535f8bfe06640fe53238f7a18ca97bc60101c25a4294cd2990c454afe9af8191038949b60f69444a4d7182c2f951b18136078a8d4c03f03b9468e0dd91572ee6478a532c1bb14c945b60f580e10a124f128acc9af102145160d99158a20b467cb4247f98ff2219286fcaa70626421284fd09f0bde178c29c9117220a061c07b96df2415427e2f785e30a72104c07e84d4a107183437d93929faf1834a324f2d898a52ca10ac1bb0429158633d8560823f3f5c7968265023d3f5e116826b023d3f4e246926b09d533de0168cf69eb70f2409d87b50bda17c427f859b04352d2e1c98a71814e427a225c61315b62a2c53885b51696152c2ff8199036a501c5a686070f7a506c5a291cb1216243484d919f25ed072e22581ca94e32a2c56d8f5b074e2ccc3b98a71169d3cd686486d51e6929c60da860b23962434488917d228e29c45a64f5b836a1ef45a692dd120a468c5a24f398d5e4afa799c141038d3c462a191890a893c1e28a922e8ad70edc1eb885d229e46443d288630fee2184455856b169a1bfc8dc8709168a2d248418aa7021e04b45a3906b14591f8634686c70cc103c636380b901e21f841524efd8376084a191d5df04160c8c1948a389d9336240a08d129d433f4c7eb871b1fa9128e25185f29d3f0b04336953a9d2f0ae47994e91844e08a418c4e89837246c2442c54b255620644424a718b6e1b62537d43707a9170e53785c320421c6c8114a6fa04a40ac393902e94d329a4a1d93231f2129a679f8f5b05663ce252ec0a72e15294e0fa8212948f002c1a94a318ee6533a512c27d2a6d284630296da925716d490e44b9874e181c3b99713230612e43a9880e925324a45378a4714a61ef41d38ef69253291c529892914e20fac4948a71148e0f145294929a39624448be8a4714a624a41c88e89142124a68e5891122fa0ef43b68a4714a624ac4948a2522ba17ec8a38a3114220f0c0dd92d704325d8409d85a10b8229a4a14850b14b93a268a38a24948f291c5378e890b5a475c3124e89948e29bc2fd8a249c8f4ed41ea4a47948e28c48938a24913b185444b889d10f22094b504a65a4da4912523ca251c0a46e452e8e4723aa217c89687b7250a41f45088a6520ce18043a29713281e0eac0738a469c8f46645384e198a5a4e6a10ac5bf042a5bfa704c3b7228938168fb88fe842b5d8410a4d21ae3e22fa687c5ad235134160de8091213d319e9fa916c989316bcba64c2ba30a460a51ed3e70f6922ee07c8101004520061f993d08cc3437c45d463dac1e15cc8c584cf0b724da22e6c5cd147a020c03e8a5c8b9b596456144a98d8e5492232c4a908a21022002d7990cc2343c00284650d3254dc00986c10b9a0e5c1f086bb0c8e19dc31bc3530701119674883551d29067615686fc800b5e6431e86611a1e00147228e47033a18e472a419d85ee38146148c2b0d323a7464495371a0a0bb417c80511c92395c62482b71ca205242708636800b5e6431e86611a1e067434c90e110020bdc34c8181044600146328e891c32319c74e8465006a19b478383f318923c442548c891a42014c228840910d61f0405d82ed1d65))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c56d856b145944ee25c87b71dca512a898c7732ecd43b62438483082643b2882c42b0a1a1c2499e506b821e41aa875c4ed10b943a618584f6a11342cc54c4fd38d5a3c5a3d2d1dd0f493ac6b7b874a97533ac4b834ba5866246425a5c80516dd2d1628a8ba489db453c98b44b98972565c27649b58a124efa276c4ed097226d48748b4517521e7c5a54b4597523f4c51681bb16893f4e10583312bb6082a2b5c3310ad52ebe2df8bad8c0e18ba4dac4ed136a2ea630390ac936b12e42768ba9254e16fc30391bf0c5e2c1c4db89b5169e26b44724ba9a54e2ea4ab38bac9753082c30385bf2b4a42b431785012ace2c1c5258baf02220cc49e0857f1fa52e961dc820e8afb1c242be87a096974a9c10586072b4a286c2df862f0a02256c4ac8b0716022b6caca8709121e48b479c89ad11412d165a588e4955306ec522c129042515f6ad4857d121513b65228ba909da46641054a45aace12e2276d5970971083e38484ed0222083a25ccba5155242245a284b9041643ac52283312b8543ae5d284b9016a42245a250e9a24a082a844cba50972082cad6919917512e9695385bd0972181c8568ba49cb343e445a4ba5a37e04241058ba523322eb25d2c20b174a286c5838d858662576a5d2c20b11ca2e948cc8a4a974b082c07083311b12362c844828f174a199c6ca4ba584b23624844828f04ee0a346ca8d8519da22d487c950e8973514c5548afd097229148e087bd0b6e2e940cc8e5929ee4cbc691923d0f7722841c78ee6897312e45a28631a382162ca2844b98c0e48345d487bb0c62511c2c484b8a18b1ef41f7508f83664f0278fc1eb22b24812772c7732262181ca0d97649dbb1ab45a24edb8b4a1004281842b22752dde09f8b769d9b155ca314eb1a11e51126c3d2931b0e2072754c5e10dc13a8e8b981c69d1f028c8f38d0503ba06e4a614e8d836a4aac8b991c4974f42845d34e7da20a2dba73bcf7d04d23dba6c3d12d288934460f7917091db012c21047df8b5e06d492c468b83b2074c2cf466b803a00840fb93f288cb020c0cc913c87c318048b6421d8f320da43c94037898a4ba2002c037000a5e5201bc005006e3b6c0028d1105663ae415682b9043a3b740428d8a843b0ab486682850e4e3b7a042c17107c1001601b8d1105720acc04282ad000a39ec7758ebb05024332002c365000a39d46c18e7f043a1c9c74083e1898a042210ec1710e4e3a02002c3651cea360c74183e1051e1194740836706aa001473b871d1d0e0bf41c28e7c806f344415c82b3010a0ab44768037043a0d9473a8d831d060f8414784651d021c7474382fd1cfa0e641aa8e7688cb05c41a4421daf2a00dc76f8d1105720acc6c582ad2aa60a1475c403791da344415c82b3010a0ab401b844508a6113c33583651cea360c686821d051a00ec23246858b7645fa335d795006e114c2228d1105720acc1568d151d72362c141803f0fbd08760b681711a3500de4768d110566021401b96a11ce900de34588ed1a220884156821d1b0e0114342824906e20d741b286431d1a3a8c70780bb18fe3a4c02c8ee50cd60fcc72680371c1621ac3e081811d993a3610e88ed06ca345410e88ed06ca3a347248e929d1b0bd410e88ed06ba0d94bb74d879a2223b410e82b906ca362a52dc2651d250876042821d1ce20be438d8e86843b021410e8e491a1908766c3868d010a344415c8d830d161a9c476866b055a05b401d8e791d46381c0848103094a087452d81d71c89296e02c80bb04960fcc110840910d623543e090c503020d5452d4d87810a344415c8d830d160ab4012802d006e3434722816d020608740eb97948d173444042868b005a361c7468d0d051a5e52746cd8705020a0c68a4d87856639d468982871d711a2e68882b3010a361c3468e8f1b0e1a3475480851b0e1a343458eb09b0f344415980851d1a361c7478e8d1b0e3aa40428e8d1b0e381c17b8e709d1b09647468d1105660214862871b1e3e3a3e73a8e8f04e63ae278fcea91d6339c417c8e869d530a041388e929d1b19ac78f88349b0f392468882b9056602141568e8d1b0e0a0c6c18e071d4700ec0b693b29b0f0ab473a8d891c1a00fc6c34e8d855a34346898ced19f6011487448ed9a220acc0428e7b1d7623b4141828504e2345c7778e951c93114c01686eb2e7523b637180851cf63acc68882b31d760ab4aa986851dde3bd4ba68e4f1dae0d5c76787391dae156c33582ad1dee0f9c72488ed1c15392622995591a2d382e01b90ea9bab1ca47564d11810a39cc6888ea69b0f05849d94d1186ca3a923efc16d08cb5e4408140858dc60ab4bb082bd056e0b047518d87010a34440b6970b07c20a341a44085845a0214bca427984f246ca042c2bd056e3a8c371976107c208b40428e490582361c15687df051e0d24232817108a23aaa232c02b0cda0d240b884651d56097474682f90e3a3ac23efc6e31baa5db2232c13f02c605c47058eab00a61f7c2324dd58dc608b40428e4908a60af415b8ea32ec20f8401582c11b0e0ab437587271d5605c41a482772e763a32042c6e32ec20af415b979b010a070c751979d1baa3a941f097991d52551441388d5072e0a3c13b976d2f3f22d4746579d8dc65d8411683672f295e6e12c826b04ba3ab474686792a69021615b82c11b0e0af4751866d008e) (ReplayFast.packedGroup 6 0x6d4b884945a8aa1edc4ee97131ac625143568d6b1be70eac2254d6ba4fa5b9a6b1c3f91282252482b8e6d0ab641124eecd63128227726b1c9450d5a27768098369205926361fc89218eaa56123c1c6570ca21c64b3081c908921e0c4938709124202d47e9898c924f27744cc83b122d202d449847838392195c32887190c2e598422483fd0aa6181c3c185f303d2358c3b695950e1224844858fd31de63c8c30883f90f1a1e24abf9585124e276a6b1d66113c61ab46b18f1a9ad302ac03f8d6a9ac7278c35684490a1a2604303966107f2003c1fe801d1dde1e343c495851ac60eac081844b09b649a42a0956f1be5358e1fc957f2ade3c0a661c1bb2bad1e0e66189e30d5a1e0c3c08eee8f0726041fc800f00424a14816894f0f0656144fe81af033239b2661c3b32b2a1c24489886719863c8c3c0877f205e1ca41eb4cc3a0aa1e048154921ab2a2434a4c83b312420cc4aec4c118a1a47ba602c7730cd527ce0408d1a933f0ac46cd46bf9f5a3f3c1599032882b0f24094831a83931afc48f8415133e11240e489d10b5a144c4f9921a83933014ab38c050d7e072448f4c058d7e304448f46bf882a30144e88cc30f6e267c1fc800f0ca2192400b9243289a511c102893f137a1afc05795710d66020c6b14cc3980a274466186171ad2411e0dd85bf2bad35a62248c0513a2276420a899f001e195c3288649002e24fca5e86bb0e321abc38489bd015e020c6b44cc3816a262a602c415133e488c4b144158892105448f8c05127e330c4e88511208e4c12661c6170b7e02d44c581bb2602575a602c1b5180a16d420a891f089218441fc93092cc226f4215850d2792152c2e289c91e4a2744661956b06ea5612984c449297a2744288930593e63c92899d56b06ee5612602c415123e11241fc83fb0d4e1ab44de94bd014a274424285110b7227240da913312c510566088415260207263db81c891b730142c041c9927e4c142da83f912c606d495788fd22164dd40e488db13914c1649f813f07f2003c1fd801d0d4e1ab44de85bd090a41f403989c112c6041407093052b0a1d14996530592c624fc0078021139206bc0cc8d80a603186c30387730f6e4a143354415889214544e88963260224fc20a90478d4e1ab482389bca603258c4e885ad089214542fd86231186467c455813f07f20fec89492e326ea4abc3a289bd13921a9c78893089823112428a89d90eda1c243d0891122fa3044b9189d0982311244ec87090eda1e84486887f121e22649168d0b137a242c32b86510e3204fc308800f003a258c0f6923d1382041424680e10c023044443523d87f2003c1fe801d0c0a14dc8c8c4d509a61bec0814d0b8a2a16c4356842b247927ce2fd896293e34b044a949efa74a472a4eec1ef03da254a4e2c3c325ad26461d9931692db24c47b989e2928b3a344ef4927891a56f44ef444992da264449389450892271498289a38b6a4c048ea4991934627c2493c96d13ba264422489c5016a4644198892693bb268c4f886170b7e06ecaeb89a32ace27c24d1c449138a476c4b64449889256344f94449a70e27c4acb8945036a181c3de83a70042196c1a9800f0ca2192400b861312da4c14102941b13de06bc4ee84490e8a0df41c78d0b13454e1e9c389f3119e17ec4b65387874e0f1c1f587730f7226441d68b3303de45844f743a5874a587a99ed7611cf54cbe8e68810a60b0fe40c881992ad627ba954c5ab255136f607e809902fd36966d28dbd056e377a970c1110fe248d293fc60b22fd49a607380df14cd498e0739578a4b31b1ca1a52518a52545291ed38724dd48460a18cec88b310ac200848d08b24844275522583da16cc20080e10332239a8d0c1b529364684a6051f1872247760d591f0a3671db43d19151298145ce3848f22a2e3498c928516d9a56098479551678786456630e812928be514419f91590bd607d42c5859d00da193434f82ab06354566094945f067e0c5418e81f525c144f619f8229044e04a41e18314a2770d1ca9650ef8c1a4802844cb071a43112c58291cb121a24448cf917d1a4229e42d7906322f25d6c772cb03032223bc57e4d21a39624448be890d115604a49458b030b5a484c8dc93ed11422bf42809304968f14443848d20897317e48e5891122fa1414313444b8972112a3ddc1e503c2220404781a100464e5452944b989722d1c8cb87bd2b2e47042d08ee5036a1eea772cab116970ef45254b498d5a48725a3c4b904162ab6b6891d495570edc2d88a4b8d5a28b63b6921c8f4b42243b3456b86620edc27691668897181c25c8445089628b476e85b114962d1c5558b4f155a1ef410587a523722a2c2b588f2955b184c25c92450c662a2c29a81b521de2d22555c6070f6e44c478d4a4b8972511ca8287bd0f6e2a2c10587a5169d28b630a84b90c0e16c405a87bd2b2e515ca2381b70f762ab455586ad21de3c6c7728ab08f7748943dd47a5836a46e4479914f112616c41db87a5220a567437f8b49085249a22b5d14f112612e430395670b7e2d3c31791050a6a2d22225c44b2ace12e42b58a2d2d52292a2b5d5970416559c5a58adb0ad62d3a5a5d597041612e4198927e88972d2c25c958d22b24af42254b4b8972082c89d913d22b245b45a596cb14f145b6b658a1a969706cc99b8b4aa2b3292c99a8ab0a27b)) (q (ReplayFast.packedGroup 6 0x1c6c7614d6b82520c72221c445088535a632392c49ac71c5c7ad4ce58e2e06ec1e4813b1eb6086c2cc930a99bb08ec1c982949987181c3194c678b12460a62fc0df02b5314ea0f8980980b55ac1b79584912f225c486910494bb06d445449fd833247924f8c1bb26c526de0dd85bb2bad26861db9754841f1454107420d83d608324a2c3c12a5e4a4a4a1c0e31bf5202640491788f0716ac4a244498bf21234a6a42e18d6249ba0e4c1c908921e0c1708511128622fcb914943a182453c4a08981078e27c2170c44903921e0c2d681ed0bf6144431188bf118243048a7912d12820b844d085fb07f225b40ff89430a170644305850a934356344a7496d8bf6483a4a1c9fd078e537a170c1c92b1a0b8422481c90f0617ec2d685110c4622fc8a789410c3e24c4a8a89b70752250cb30854513c61ab4810494388921e0c2fd85ad0a22188c45f914f12820b844989515136e230489681ed0c3e14fc2a1860d0df64604717453f8b820fe41fd847f0902029cac442e1889207243c185fb0b5a144431188bf229e250417085c12092028c203957d29e60e5453894cf26e206c408797792b1a2662170c2e1089207243c185fb0b5a144431188bf229e250430f853f0c1a15c44a189e28ae3186c2b849438f0611242fd81c90b5a144431188c310fe1ab495482e10c3e14fc306966107f2195c3288719067e5d7c78d8f1718be3b0c335871f0efe5dca170c1c908921e0c2fd85ad0a22188c45f914f12823dccb3082e1027e25b43dc8f1292831db49a647838f0611240e489410cae19444a18719131a27f43de9172928729740e449419286072422489a1001e15640108943035e072422486570ca21ef452e871928a659846028199129e250466e4c059cda39bc356870913c529763038617232e30124d0c7bd134225aca2983f92cc2259c1f69274934324d4007801720fa59844b383ed0a1a412c29d8d691235250eacb81c88f071e0c0e4958d12864a2c4fd494392f217fc2a5878303da195c0e484490c22194438c8a010eda1c249a6890b121e24444438899245a208c24689e907220e9c4a1966129de40aa4a1d049125a14549018f39132a29744d5478392f2195c0e48449001e0084328894b0f061c64500876d0e124d34486894313be06bc4fd8199074e39924a1c8ab0b6a53bc3b3457d8c221db42be478392f2186c1e383eb0ee626541d6866b0c16516c4fd4571878e301220ac6ad0d5e2682170c6ad1e15072620a81c908920b842b891db0a220ebc3c18c4912691e0e1fc83fb0b82028c824848512d61a9c96a45718392105417094bd08920fe44bc81ed0f0627ec2dc8f410a7227a424686011286314c4a589a323aa064443093d90ae1314e893899512e306ec6b149438392112430886570ca21c6450087bf0eda5654384890b19ca221a3c1c9790f061704746894a8f071e0c4a5957d224e26541c989278376479a3c1c3f907f6250a170c415039211241fc83fb0f0625c462981ed05c224b42de89272602245c4a1d2ab252e205497580732695249e3088931247a1db4aca964d12450b8662985ff03da0fe41fe82e106620ebcb8280d301c2037c4f48fd713650b8662985ff18220cc428a82e10b7a0cc4aed861712864c04661892698234aac93c8a98928707b4608894298a725e448d851506620b844b58c530bfa123419883d92bb6217c4c0888b2e265a041d5895a98a70cc42d3874513c34eac1ec49718f0627844b8898d12f127863c18415039211240f689e1125227ec198851505c2279c3008c1181c25b12170c5bd07f2003c1fe83fb003a181429b84d508fe120426981032b120a441708fc493c310544efc5b90a2f0fe430585169327217c8ea4783882a07243c191db0b5a25c448d85b92b3e230c45585ad07f2182c629917e8f07072422485f723b6246c28883312432189a28bc75522fd105620a928b03921e0c20a96610a2e53bca7089930a7e15144a592eb10c25b9c1ec89b3065a49cc4d549938c160fe4825902120161e241b385728a2f11242d685110c522304896851703224b74a1d89668a2f182c1fc850b8eaa15ca20ac783082a538c29f81c92b7e598428589e1075e40344b3450b87f21ab4820850b0a2e003c010801d002e53e445293ec928b52e49bd939c8a175dac4fd44158f06598422486570ca2142c4ef86ad082a1c643df8cdd13f910560e487830c1a142c4fd964b128a18744ef86ad07f2003c1fe8021003a005c3cf877320664fccadd81e9119217ec46088c5225a48b4100841526b525164fd89930762319c4fe861b1809142e0e487830892142c4f0851123ae4fb2285c54b0f060724adf9661089225146b585f70a16188c45f88c5245a3f4c819861d229e5654224850b0c1a18441fc83fd0cae196c010801d0d5a105426d84d301fe05c40b2898112b60aac3b9832727e630447c98e3106a607a42728fb1073a216a20ac657003a1b8c37d95930e5e0aac19083270dfe10544db50338c1a0fe400783fd003a15148c84fd383921e0c2248d6b0a1656fc31188cb10ce5b044a94d6b8f0625e24a2c1c90f0625126b1c3c926c533763849054928b476cadf94e129de17fc224842b23aa217c430912d115621fc8bb84570ab61d8a3c1c1c908921e0c98096610c22003c01087b7131a06bc4a2896707da24d42158cdd13bb) (q (ReplayFast.packedGroup 6 0x144623839907360c4c12c826d03020b341b290cd197632dc65982bf2435060601780d3198e332c6578cc506ae0c0c1ce8cab183e33041118181016e014c1f9855b0f8221ac45c43e386e60db4657439d8bce15442ee9381100611bc26c439b845215542a986d50d02197a1ccc699073209b465a836519890e665ff864304b2014462382290aa6155c01f80632a820922189c051188e0c4c618836518650c4e11485550aa615441108c2d057609a41338c3917f20c0c34c94f1182a30dc05b81430ce608e441787e701da0c4c08bc6d524b901660288c47073a045c616805904b60e6a02cc051188e0e741108117185a0aec1cc8c150dfe08c4413882f105223543f487e7109601641cdc305185d0e66028830b188d045e0288c470616045a1c2c25b24d107e61319518822f0e741108051188e07e41cc839b18860ab437f825b0462209c417882911aa1fa43f3884b00b2307c1aa8c1b070a18ea02cc0b702860164a8e90e701da437408b81190d224194246850726a213a21cdc2ad18e63074657825b016e050c02c82d5046232dc41388291d3e1fa44258117224e43721ccc1f9055a0e741108051188e0e6c16a830518d6306464c80b7028621a4413882f10521fa43f387dd109603b425684a5095e324c648839900822ff4184826700a6437464783b1022d0e662a892e908423254222847104d246ec5fe41f9873a014462381f9073615241828c6b0576327c1f1820b075e0e622a4c305191507e61ce822100a2311c0fc8caf26de0dfc3c48cbc83f308a406985e70aa217740fc825b04c2098c63a8c7d17f60da48eb94f1190a46443658c8083f31b6c11481f90a9231d431f8c1e8a93034c2f385550aa615442ee83690a9218fc6428c7d0d26475c32f9191190219e4365c4db23d631ea31fc059028602dc15d82311142209c417838f0fd21f9c1058117224e439a2a4cc1705762284613838f23ca082c1d78c2083f31a342a4835506d207e460b82bb2a9e0e3c10583af0c770c2461041f983f21a34a8e88351052412c6388385061231e22a4cc75183e0aec11890f92a390e760288c4706120e72254c087241e33021cec39d06ca0d5c0288c47060a12a226ec2630f8a5462254ccab197e0e14646439d80a2311c1ce8cb1195e0d741828ca9070a322a1cec0510612311a1cdc30519190e661848c8e862730ec2578c36854b0aec63a4233998e1ca46624051a6de0142110c031005e30b20fcc6670cc63212028c051189d02e665d855b1965014615880b9073248f40188051186630d40fc8369187e19c411c882709ba1b2461e830f185e096c1198313182907e66188051a47a00c415880b9044206040fc86c910862114415823104720964134825b0c7619c43e4805107360a94645953719690a961b482a487373234a9b8cc4854b336c5128c9c83f348f431f8c63073207e41528c550562544c41384dd24b231641898c230f1a309a152c25b2552323a0fcc031056207e412c826904b632546458c8d06d232743388239104e13742549599193107e6018839b073a0ac405c85492a2608cc413882f10522fcc26e87e710960a9487390dd0d9607e48fb463fa47a00c41cc839b073a0ac405c8549044e18fc6588cd317ea32fc1b48cd50ce208e4413882f105213743f3884b24fa12a487382a519a207e48eb92b9199d18fe91e830f030200c41cd839d056202e4110854917ee32e4664836919c619c411c8827105e20a426e87e710960c3461290e703f20a9431f87c100a2289466c92b984d20ac436590dd23ef47dc2ed52a98626306293ecc210622334a93cd105004548f691e8c42a4d3098c63e523d98a20d9462a4bff97fe0d94600521b81a617741ff85e709b6154490d522b81a617741ff85e709b6154460391eb17f1486e8f58cb6a433111435e520f888a200a901c0412ea147be22280b0a3db0bf410d51d78d26475a8f5c55b095e2eaa8b9c45322e5396672c978ca3cb1eac22587bea3af15542a9867527a946ee0298147010d3f262f385510bba4e642104f3b8aae5c622c2c5830b0937067e48dc505723e426cfcd9f05760afc1588f3a9b3f367c6d782af1b81367e15982bd1b3d464615d82bf190146064f58bc6a2f340c42a34dc9831206ba6becd7d1b91317e1948c5e9d3b167474e4e9f80623a7a8b9c02d2e753c8e01c8f2293fb168c4fe4dbd8a7236f28b4c66f2c253b6e2fe8edaa20b023c99f50578b525192376c66d0dd9412e15d950c881b19cc20644a9856612a267bc07319ed3cb60b28f2ca09316a49e84e0b8cde382a822d583039140ce16c95769faf0b7ca7340cf819e5a4a21ad1bb03910fde1fb84348ed316c43b44fd3836a580a2b4c60b0ad13ec628a922a9f27169ca114f7d8c324db27b9c52123d93dbe2fe940096eb16acbad487d811621f2206c039081913be3d08b7509dd3d6e19891eb07aa15ecaf74f4186625bf41eb85cb10ca45f4a0a4f2980764eca791c67328d608d25cec047084e133ca438b9c9e2f19b46d444ad806212b40a280ec9cef3c8c790871b1e3534fe30492b89a6b34fc69a8f6f04da3df269fcd3f04c2098c6a74d3f9a7e09947dc4e6f9cee39bcb8b4e779cee3ca2737c25b04be3ee2736d4c5142614845654e658452002400e80c9091138c600482aa92af255c6fdcdfb0e3e1c8c78a4dfb9d8a) (ReplayFast.packedGroup 6 0x173eacf91532dd915ae59083c7043a2f948ed8bc2843b279c5b08c8f17861ef42b58ac9036608745f386130c0e2dbc49494572f0e2f8c8de8bd70e12143421585a1112e21e42e885ce93cf08745f3860716de279c4944b6f843a2f9c2b58ac9266a2f5c2de91c11b0a2f0a2b5c21d17ce565c5e183b716de24a4198856b07322f5c2d886ad216d15ae494856b17c52dbe10e8be72b2e324c5e149e7ab3642b45f18bd713cb526444b421d8f6e087456492852b2e2d846478bc2843b08748cb8b612c4e1d141d39712843b070c3b987b70c0e279c4f28bc3191e2d840da91d5075e32444308929233e0cc45b78bd70b7a0f248b7930720123f642cc8397043a0a3c14693de992332445f38c93876e323c5b0959b17c643ac9184c91991e56b45b04c8fa24e2c82645c3cd20f602d44944c87a242452a642c60726450b8628690b105c121ce4398a9c990740a47ac82c11bd1173e2e7936499035ca447d4c7d877e4c5a170c5b301060b82418c5bf0376077a206c831081931eea39849918d51d5e3ab8f9d1b4a0ad47a84c798aa25214bbe473b8e761d72639c395271531c61c78fd698d7001c008810a98cf161c2c486a498c7114c1cd4c339f9e30cc7d64c619cf6316675382af1d75313e1fd83fd09ee0722144c2892aa5310e7d98dd9057e400a620d29316d130fe06188412e4e1e6261ed2bd176930760618c1c987703240bd4c3981860aaa01cc0390ce654a261bc01b2aa930d6308967698670ac46f84c319b8230c461982b11bd530ce7d38c31857e0acc6df4c2f8032002c0854c2d8aa249aa613d095298d30960028ee098474e542444a25844a513c09d81c9144a4e5204bd1590252025a610c519080212d260ec03b0215306e0028eae983300ec7949792905b367c4164c178276072260ac7bd288d302e0c681f6905b20b460582c11d2d302e6d082b71b713026005818d21e9301e00c800b0205300e99b8810980312347b74bff8dd64f5a5fec32102a6051c6bc4bfb9e2a3c142278f0c97f319ec35d4bf79d263b7c12f8e7897eb319c8de4bf38a5a18ca49cc9390e212eae72a8e570e36394a550c6052dad2a7e0d581dc944b01248d448b98be2178ca3348758c1a4dca439ca9f08022a82436c391071e02c2435c09503b921a67dc82671e9d21160cc9093238920e62f785e301fa14bc09584d5008205da419c499253d20b66cf8f431f2a0ad46e647e9a33e3f4c3f3c1912b1d1f161c9837c8f831c743928ec48f234cec5b4477b9b920dea3bcd0752c591d5e6d282b905823cda39cd05b222113d627a821a8d970e4c8d846c5ab0a447c880468fa12a487a31fc5b310fe467c995463b8c76052c0a98cfa8c77344c0a48e0c8c6f3b0468d8553829a364a2a4c0411f9113a6333826b1b5112be28e8a84895b0ad463a44a98c86550a1cdc26507350f8e37d9202873b183426c439b804e20ca1ccc6072b490e1633d82850d750d7630684d486271d5c8c542d58a6a4c7a166c7790ef6458ca4142a5905a3b3a119c22704520c5a110d4151251016602c8d36843f19e433b917e830316bc1d7900c80b301647c24117a3c6077a02cc26b1e550146014879c805f00bc02c8c610e3e318a017c02f0f1a014205cc785070500be017821f00a215542ab87850c6d01466668181005e088405c805900a2311c11982a519ce0b543c88ce92c56032461386712a52327c3918251022e337a152c059054908ce0c0823300b2014462388a105aa0a96673871f19c109ce23892d2817300bc05c805907c502e601780b918e908ce01782bb23220a9405cc78d190d00be05c8051188e08cc01782ad06260b32017c233017206040288c4711420b440174233817209cc017c02f04650b3615f8cc684e700bc02c8051188e16342c7839b0d4a09cc65780b9805e01640288c470b1a163c1b280b9196e0e6ca4782cd06271a0412480092c5502e60178059296500be02c8051188e034c2f385dd005e0e7426d8313059a0dcc1b28cb7057e02e438f8c3c817332cc2a884af01722eaa189c02f043f0164663871f199100be10f8051188e368c25282d10daa19ec11485550aa61544666835d06e658ac004824927ba200c620802f19ae33a48528cac843f01446238da3094a0e6c34c8875030201642a8878d0f0a32346008c331992332c0a680272e8a015441a883910da1f7486d84a88303014462382590302098410f838505a20c4a1c2c18104c2096c0288c470aa20884616838518e62feca788c7506aa0da463883991909087e0c0825b00b20f8c0c0826304c2087c02c8051188e034c5ff84ad186632bc6638cc9198a0d5c1b686c50d1e0e746558ccb19821ce4334855b07e622cc43988b8895b0b341b2954b19690e6663d839921490c4ea748bfe830306041898c9900b21c7c64d4313862609640288c470daa0b443408e3104910c4e0c082590aa231ac15d826904ce322c64a8bfd29e2324418984ab2c82324a189cc6b185e00bc3398239105e21cc86d8c9d06d232320c0c05900a2311c0c083130d32045c25682671912302438f8c06895b1a6408b83e399061c7c6404117845215542a98116873312942578c810daa0b5487d43138302310c1348c5c84472c1c1e08ada830309641cc8c7f00a2311c1cc839b04b20f8c0c08c01180e302c16682bf219a48ac601418187c6)))) (q (q (ReplayFast.packedGroup 6 0x22fc460874516fe064403986a7109e44b4666820b075608ec1c0834b0712092c19a82989923566c8568bc929222eea634c50728c12fb60da85b5170b0ebc8ea885d10c2213c455919f07160e1c9098763255e1ff402a834f0d521aac3a5976911d52896039911493f71844356850d237210ac47989dd112652724fbc5b500fe4c3a3c8c413290118c620a8791179d1056318841513ee2b94512821d2b2e0f1c5968b2f0bf216b428e876d2a7e50a224fc49f0dc127de31884152b2e2cb4512821d0bf24a3c65749c5a95e0b92435c1bd03c9204e0d3886a8c6310543188a25043a2e1449488132b2e474c4fb89fb074e2712409c3c72b2e03840f6860117e2204c6564b858c625d7c20a4b61a25a3332318c4152b2e18c4512821d0c022d845b4851d2b2e27bc5b44b61a57a18c620a8a252b2e56345f8821d0a3a18045c28c928b9b028cb1f44158b9a10545b09197165e289410e87bd0c0e506c58c94910c622c9a5b0c5cd195e17345b04bdb8dd6112a5b2c8210fee055a2e6c5cd16c918c61e1813b2879173620a87bd0c0e506c512821d0c6224a40708d9b02124da41d48d232cae17325b2c1ed16ca56346488ad496cb1054512821d17b631a420a86070f7a28945f68b652d3233449068b5c97db563449484150c0e1ef45f69699199531a6512821d17b624a43008cd32b1a31a2669c5090afb12342be4c69a11e2daa5edc6070f7a5134a2b8bdb18d22d969068b6498d31db43098601091a334c5d18c692cf9334ea488b5c97b71ef43039457289a334c5f68bdb2262512a669c7bd289a56343088bdf0d5a10ac63489dc99a3087449480e100fe366c9b48d2299274b045b54c8b8dd6377a5f1c23b27b65c325d9c5df0bda1e5a538c0e72cfd1056645844d144a087420a94b9117e43048a78a7123962cba538c3c714e11056645844d144a087420a94b9117e453cac69458882b322c2268a2519a208748a388c1225a33345d98c931186467c45585f9082a24a45d9833703da20348d68be3172910561a283a70786514489e945f025244eca3681b10382178c2f881cd0ece01cc3538175244e574ca3a8414976746b45d94cd1944a08748a388c30bf20e9c1e383eb075a469c40687e9071e2cf2666c1ed2de9322e1d38c8a99974cd45ef4cbd8e423f1a65dd32f193931be6378896839f1ab438481cf128128961d38a24997307ec620d24b02bd289651287bd1ded29c69608ae489df1c242774a25894a2bd45968c8b144a2fc41e38b6907760f147744a2593f627dc8e58911104631044e2c391037627141e18a7103e6069c51295b29917322c5b483bb196f3bdc76b83dd1dd1322e64583c717e1322e5698c8b194a0ef41e186af1ff60e3c5c94cb18e12342a648d2bd1525322e569920d16d12d86541920d15c92c862d68bd495eb08741108af516422d8458783af0b9e24a4b5f897115c9173e2d685ce97ab4f8cacf4b2195062c845728b6119162c3a5b0d58d15e92c865b08b0f075e45542d7905f16ea18a4590892896c30f1c57a4b218a222d8458c4af5965e1db4a9f91cb121a2444489914f115645f44338b21161e2f5449485ad242646e4ad38af516325ddc5814bd58a523244a0a959f164e171c2bc8bd4964332c465b8a832ebe2cbc8e5890f113254fc65b8a83196224a4294944f021e04ec59394b5164132de2d78b2f2a7e472c8cc8911161e45f482f89292396243442988ab036a3294b44921307161a9c58c8af50496029465ac38f068e0a72658cae5257a2cba657d58d165d32a6154968e94e351b49ca8218844332a45388221043a32bc8ed820b24a224a465889710bf6326c5e88cb38eda502a657ca711952088410e91db195e24a465688c1225a07b42fd86fb101a2dfc19a820101a60eacb5a4caf92e232ba658c5230a222eec8da8bc8995f27244e381bb0bf6326c5e8876d239624448ad917d177632b449480ff22ae4a540518539034e06849598176995b17eca0a4cab81be0c94b824ca994e2476c64fd1c316ad326e1de83af17a129c6ac68221193606ec8e988c9118622ac2d685fb101a2e541c78a71236e2f7a64dd1d323862daa5e1c0a32b0d08861108c9b193e451c461919f1156230489688bf218217ec10e818125822d5c4069129255e1ff45bf87450d5a01cc5dd860d0ee62f0c4948c9d04160eac9b94bc383da04a419e8bc2993f326c11091ad03022f4264dcc950443088410e4be3871e451c461919f118244b42fd87fd04022b0e0a68eb88443563411091471186467c45588c1225a16bc0f685fb1936324c5618929193a46b45d992af0fbe1ff4353912b17292b0e19f945102522b0c0d8838f039a4564039976295870cfc094913d27260804069809702f64ad429781c884432b548ae8a930bf61db44a4894723960ef4488915b22fa2b0c11083c3067e2f8a64ec1ed2dd1326e1e18c92993318341d486fb2c4532568ed8ab8992717ec31288bf2182453c960946e992314a43f888bf11be536ca0a8b190bea4462643c3930482321a647c1012bed321e04d829497cf13fc0e44be581ee4a225f1cdbd25692f5e26282ea978714e4a514b6fae46567c28889292bce2c9a5b0d1b5164d2c8638494fc8ad75224af6421d8ad62f9c10e8be523a62c82564cc8707ae17249da49e78652037c6e1456b8ad62d84647958d1785) (q (ReplayFast.packedGroup 6 0x49fc3c294d29c134d9cab54aebac162f62278ce972e9613c40c88e0889e34c44ba5819115d627ac30084f122ed2bae988875523125be45638aeb14292ab65568ac69e5346644f5450587a642cc83344498a0a112278fc5091e3d3bd6627948c9d3b164474e49af8a1226ba409c39110252fd63db8bf489d300ac2744ecf82c23ca2764c5ff20ad2c3e20a8b0e835316ec0d44037808e00da4d6cce913592ec65d8962096ef12945bb4e8f87f23a3a744c5971d1129762da8a5c9d8b0cc4a534eb1a82e3b240a392109d5f04448614e9fa0b65b921bad11706ea462244ec89d1a7d3a5e30185b71d2d395e72b8a989d2f475472bc6d910c1394e1e482cc9c6304a46cf909892130d9c4844e1987563ba208fc11f1a3524261b4910083cf079c63e41178376455c48485bb0356450408b835b20d934fe2468d3e822f06ec8ab81169c1746543da4df187f60ff45f347af87921eba166c2cd260d377e1d59069240d32c61d58cb110ea08ac9504ba9975224a26e0c3b51e812ea65d482209a7f140c99041a9835234fa6dfc0df197136f68c989929b73178c0f491e89b4b01342414da189f207226cfc22704520c52671c3ff19c5361e2c58212928f251c31744598b4a140c22c4d858a4e057a67dc1c9290133a61c980a126e1339e30893a299c7122c2694ce1a34618ba66fc5e30be254c2649cc9306f5336e070868e99b30b046c645e78bba179c26d468f8d1e07ea66bc80309ad335634e90a69883310464e4cd38df62b32668c3010529332e349831897c70ce40508bb117c532c61d5956c995f18348c34c9f838e053c9af441189ae13642089340993714842d280810d621004a6c927708c13256655844a992749541bc4c918a5a4a42615c3352c492fb630282e909b6136429b880297d704ec9cd4bdfa68e49ba5eec53b2dc12ec6113822505292e965b18b41174a2d7a13cc67504f12e96358942c972b0eaca3446f38df21bca5c9c7530dea485a5c7c60d0ee63d243cc87970dde59cc6154b6b8a3e0384abc4b5d8856140c95b46cb834e1b2a59ec6410fad2bd6302852d25952b561e48ad328da07246114ad38792358c09d859d04312a4e7278eeb0ab63bd24fcceeb1c9e382c77a49f58ee61ed24e3d1830de246123d9c7b30f621674bc549a78b22416a0e0c1c12b89269625d84c70be50dfe115800d003e08940d7837e93271c5c0e4916292930644b2149478bc6084a475c17309ad1e4e37d92168e6b04ac9dc4669825643f22bdd40f09e344b44c943898a2a1c2439a418189e20e240c0866912520cc420a857b0b7e07b43c995ad23aa0ebc4a4885f254e44b44a347938662576c0f68b6b23aa217c430912d11561edca2291b90c6a087429b8b5c8cd310542bd87932a0a087430081ed11d619a40dd8971025227c410983ad0bc642b44a4c3d110ba21848a788ab2b2a46e45ef48ebaa0a0874190832d167a269c4d289712b3604a4bae8b95171e14042be4793882a15ec3c98669aace19a23c9c0a10e9716fc1c993708cd351bc48688ab0c0e46e48568b5c8af702d4475456b824601c2278c389030213c42bd856b0e9518c60f696c48ad7476c5b489710ad515ee893838889e30e240c08af509e224a4198857b2bb62fc22bdc4f11252449c5b481bb19ca0f245f58515066227e44fa83af23aa21744308863109e22ac916863117261abc90996970e6a1cdc2bd87070e0619a41c3834f1d6118c68ea8861115646e45ee885f225a0ebc198863117620cd41d58fc08c63037c0fd8191214113c6278856ba3322fc2278c9710c610e262b58607030216fc20a838917a227244e384f116ae18bc28081ed2396243448788ab10fe226491687931252252410e89ad0c022dfc2be925317920e645dd4949a54e14b45dd8cb117911e4ea828c91043913c62b5841507122f440f580b5125213c46c3821c89e307ac309906127d606dc1e088250dfe1c244898bc91c3214b4553810f25222eec21485b109e115ae20a8bcf15ea0e245e885ad297222fc8a781810f2606ec4a48bcf0b5a52e445f914f094a14742fd81ed239215f43b683ad17921e8409d86ff0ad52526b2d89f08f271054aae43898302559c20a8bcf15ea16b4a5c88c1225a06041c4897124da24a21c4c415193e2f3a0c0c18107122b4c3c94947a88a08723c9d12715261e4c8cc8ad48f2725244a387730f6e0f2498387b723aa217c896879295a72fb41c447938ee6181c3a997130f260eac37a844b199a08724d1d6fb2dcd060620a8181192a2b4a3a5cba5125106061c4874b089a06040da91d5075e268c42e885f10c20644427912d11560e1c666906724260d2c5d8874517260eacb5b4ba583da5b1a318c63116d223ae5d289288e970e2457a8ad3089a06d45c243898e960e22448cf7311225a023a5c415157207b43a5860111d624a499a85211776324c5e891cb194a15f448686a71792467ca219142992716f48df48eb8e96181c6498b57215a566c6488bbb17922f444fd87b70dfe2fd23a5c1b5043a32bc4949335177641f43db8bd11936472ca0c8ca5121a1aac8cf88530ffa0e1c1c5834f0e965cc44754caf843a181c6498b57215a566c5dd944717921edc4f28bd09927181c90692c117a2207c3db88ab2f0e5a245dd4389882a2ae40da8bcf15ea17ec8a3851d22522034482905d1e4a) (ReplayFast.packedGroup 6 0x1a4402e824c9fb328a48cc8a1c9fa70ab40834fcf82520f24a1e4fc9a21a2c4a7dec3af1f793f0615683489f7b0ef45894d5b9ab640b27ddca7b241a2c4a7dccae115be1004572492b94ea2ba47dc83b30eda24aa7dcc6ad15bd3ea6592840116393e9e1d883bf16253e7651480e316493e560f7967a9edf151c8134d99a20621725c2cb85141136468c083bf07662d4a6bdcd7b1b22156c6cc437386e60dc4af242d3a192134c26c8047084a19141694e55ab0a130c8634e459c96391415e8e549ccb3994b154f5183da13c48e5890b121a44b445594c72d122eda653c6130eda472c0f6890b17b706642ff912d249e2f6a5b0c4f1156a18042788ab501ce1bac3b693d7156e566c54695f516c2242a40ccca716a5176e0f685ff033207fc2ff876d03da184c2788811102a20648a788a30bb625042968a509e9b0ca40e74f49800a395274fc48d0e123a7a63ec76d186a242c63e4ce3980e5c622edc54b1d92338c2ed4e8d8b7e3a3274fc613110e242c3d04e93aad616dc30196dc9d1b06ec0f04deb8dd637aa1f3c0051de10aee75d8d8d057639ea1f2c32107ce0f9270ccdd91e9a0ad47cd4cd99de2336473d4df3ad122efa65bc3c1196d33a60f6857c96ef13c406f80e7149d1fce7ae8ded056a3ea23f8cb5513ca2d422e3c6eb16ed15be0f5811118be1fc43f9856f225a171cb744cab89e2037c0738a572a0a2f1a654c3a91dad32561e0907698d3154474f48e781a60ffc4734c178e1231a25f8c5b717c7181c52f4bdb8bfe152c84d88871d92122c9e34b85970a28e40418a4c970b01fc03e8b788afb141c2be4b69949a27945284a5fa39613ce36c890c89df13cc2cf445f8d5a16c429384ef112e10ac0e7887f028e117a1f7c3c307dd0f7e1ee83df1f6528ce0708b7a93471abc76144f58c3a13d2278c4f10b6a06d47468b848ef71d143aa89fd030118c611d83ab0ef513c68ed919909e115ee1d587852a665a7a278d127134615ec31884f1132a2db4519928b16d2169c52f8393067a02841d78bdb064e2d341d5823b19ba3fec802830117c60b940d080b897b73efc7d98fb507a21e343d588611f763ef44558aad8e361d9a52fc4f10af62cfc318928b16d2169c95149a3a24e07b42bd84f10c620ebc9458b690b4e17fc6558b4d07563b5c9518393167d15ee8cc857b155a15ec31889a317b625c4278928b125217fc2d381bb075e569c91f885f10c228fc89688ab2372297cbab90a097b718c42bd928b1f292e9e37f8d0a934713c44ff8a01134629cc5d38aa9955207cc09481bb22ae33a4440858724f12e9e27889a314e627fc55485e31402045c5f885a725462e5a4d1c4f11ede5aaa2bdd1db0af618c41e4897109e2268c52483af25160eac0c08ffb0b4e2e9a4d1c6310ee6268a5c5cca92d3d268e0dd8a99251606042ff885f225a07b48bb944503222184455928b0302169c278876313461d141d588f910ea484c5c5457b8c6213c450089ff176a06ec5ed8a7322ae2aa4094833903e6478c0ba80d301fe27ac300857a97b713c40f68bb50c620f348ea885f10c244b4455944513d65aac1d586fb0b4e1d8c3a287bf0f292e9e91f8393147d2e4e0048f4893472184455885f225a4a2c0c085ff09e20f344729177237206445d348f9872658f2318d1db09e20f3447c8631016a2a5247cc8f9155a18c409484f1075e569c43088ab23722b1442f912d03da0c9c31889a3159614e45c985ff2e6e06025c9c1ed075e18c4278970522ee034c0c888ef089a4a8cb618aa291f323e427891db155d2ab646488cb10ce5b9a318d1db09e2284c47c8aaf01be0c9c54c885f10c244b445581fb237206445628631199a17fc5659117030123e68cc88f888d311a435c4a0da84a1cba47cd1db11f213c41d79127152a0f2470c49319a2a3a4c12e8e78922f0ffca5b48f989e2476c56b47bb8bfe180410e44f1a24e466427846c38a1a073a278c60709e21eec0c085a70d8616fc85695050c5e559c280853513d623e45af8b670d5a100421592b708ae064485795b511f6484c5a048f9aace181c2df90ad09e206042d388f919d24a8c5c448f989e2181c856950511da0604ab389eb0b7e4914356840119d21b0480d878d07562f6c82148eda5a623b441846c383da24c427881810d864aac47c912d0e8a217cb8996e71be51b0e49886070f761edcbc39131122e1b0a498c91709e206047468a96922f1eecad68607215a13c40c08e8d15592456308842b13b91eee3dd956709e206044988e8d03da1dcc3db8a05122a245c1e48e53075e405c5c983ab141a268c2254c119726394a498c4f103023a3449887b70c0e506c89886c2926307b427881810bfe0f241d78e1919291b0e3618f1a8f7713c460885bf0302169c60b8a35125e24c40dd83af247e29041c987ba982f13c460881810bfe07b47a883af19290856b7f8c1704293d460f684f1030217fc2d383ab06623d441988ebb066a3e7495389eb01c25114b828817075a1fdc83596fe9f3b1b0477786af0d5a2e22608c4f1030230447468a149823304422584f11f2b06047b7c5ff01be0c943184c11866213c40c08c11075613c40c085a71d760cd49518aa48ef71decb1e4f51a5462d041c983351f653d3e28696829e9312749cc4f41a1422d7a278d28b09e13cde3db8cc29d2f16dc1fc81c9086a))) (q (ReplayFast.packedGroup 6 0x1edc589820f05a63eec56e959b215a2c344f28b0885a744ac05a8adc841f0eac50e820f161e5d2c945819106ce29ec16987d106ea2c22107c3ab041628742a585a7041e29ec589876d0c263ef40da91cb194a2d24486890f0d4e2c2443c922d228616f42148fc9090e3dcc29b8b0a8fa328741058b0b0212038c64542d38a4e1ab403f87d123710b066288ee11cf24d0c1608d8a841f2874589876d22562b747d3964716921a9c5849143041e2c32086c2d3021a0da41b391010302169c1d3886313ce1e343c787b70756082c5d5959b215a2a7c5edcbdb179a24545df4bdb8332329c7a84bab97562af49ff8b5a975707b42ff911b257a2a324f3c863225602d41c987b713cd0b4e43183a707561edc3c787810f1a04341b4836722020604169912b07560da41b3910103020d9430b820b0bfe0e5c5d581990bb7176c55e4bab9c8a3d24614828f1e962eaa2edccbb14110b4e10585ff0b4e176c16992a702122f6c9ff8199145e51745a94bdb98062af22edc20b0726279c95e85da93cf2d6c59a85638eda11a61de856286ff4eec90943738b622d22169c5a713ce4ffc55e96551565043608683a710c6185c16985510b6e180cb6c96f906e61e243c6878107561b1463c820b0c8a1de43ab42d3821a0e9c05a81ed10c606042ff87890f1a1e3c3db83ab215a4114105846906fe279cacd8a9f03322f6c29d82d319ae034c07e8203256a204440a83ad229e22ac8e48df299af335c3ab4bdb8302566c54f8199041658d45c2cf5123012a7e55e8ab313ca2ada4f3c5a703da2a345ad8b510332184c3b68b491f2646e46c88bdb11e911a605a9505225607745a991db16a1070630890b4821b043430185b70aa20e9c4318617218e2a7c3c4878d0f021edc1d5898d2e9649fca65820b06e206940d68757045243243bc8c2d0c8a193432a80cd03ee555c9868c23272a0bbc180875d217a279c0e08469170a28ec6a745db94ae4fe464e410d83020e9c431878d0f021e3c3db83ab041604348f281991c9a295c2ed8a4f02122ddc64551e5841617fc2d38abd14121db460191e52c6a2ad28f2d2a71566117c5a48ab7075a14b409d95a2980728245468c031939043630b85bf2d3a07740f281a706e216440de93430eae43240869556a3c74ddc40a51df8102347285ec29f052a11bc34c90bca3b706447c951d78d5e3292726c1c301be362c6718e4c984751b4611511b8332446a8ead53b030147160da91b683cf079c5d151b7833250848e251b1869237328d4c1990439469e1938a7889130f240948f4f1b3e03ec244519b86ea2b7a8cbc3930691464627883270662286a7a7c1292e29218e431912b1e9d461e8aa8ae8a2b30c9ca924f4f8f6e24ae3c784f112562ba4aca83b3121a244c455886723720f4456f8331215a285a495c3cd016a13c48cd8f951451218e49591590f1a1e3c3db8f2909e2461cacd90ad0756112c19386eb22aa0f6458e8b2b10c648b47a751879e52452c1d5844b02125a6a8c1c5b70db145b62789199150d45663db915b13db1edc8ac49438a421bac4a1492b89e20f343db89ed0756112c95396f9016a24acacd916322aa2c745978b2b122b1ab42a58914a2c713c45438a7d15020c9c361515b89e24664891d12315d145662788a87233629d24f6c7b70756112c953915909e2452c19283d910c221fc8cf89ed22a545662788a8722ab0c9caed5153a3322c728a5c4f122834664514513d825205da4f6c6ad00fe149c4f64ceb829605446754d71829e35c252dcd1514b63b7a895c5bf10620d9c9b8512783022c3a274c02b04d61154aa384e8a01b14745274d53899240326a8cd511aa544860d288eea23f389c15a8e1e9a5734ac6794975a23e25d234ec69d090d424e38b81c90452424a80ccc0703ed354e8108d5308a6406269ed2a10e8641a2695cd3d056a34aa7d2cfa5056a3d6288fc4f1139936861fd83fd1b41446606191de805f00bc651507b84c64002256cc47095a303a7cfcf4720de04227a9cf591bd20ad47d24de39ea63e7c15a8de29f675a146c6425ba0f6096c7b849c78dee271a69bcd371f6543e687c8d16a22f001c0088102a22b030c16788d081e703cc75d510d9f4653ec6f351038ee651a287ec4450a8d43e66c681411c2142460309090a1eb0ab4081507b84b641ec79f50eb9526105286dcd171b1a053c77650a78eaa4e023e5c5e10f9540a62f0935c97cf196c1fe899317cd3546814901b08aa3542814c44f08a235526abd0eb20510ade6958d57056e34f2852d0a72045016686d80589f0f42947c350eb9eb20adc7d250dba1b6097c1328d2aa1bb387c15b8e26a1b73d646aa825d1f0942de8118f570582379a859cf55056e3e82853cfa3056e3d5a852cf2b056e3db284cc00f208a0412849c309059941ee12e8d40a0ef0d5c3a150758022002405750578cf620da3a0d30316a903ce82b8e1081df1d041a9400181de00040794027804e021a017c02f181d41ae9c0846f20f141960a88d1aa0c3054c7765057828e345a69bd00104da353212dd16d04ce096c69b504b888a15025f3c3fb17cd410e22284228233014c0a48118a02f00ac07484e8a01b05c416e8108a01314a4510500388de435252cc52914b13dae34082db1ed503ae05b814501d5296628e8a5881d7113c255866501d529662918a58849b) (q (ReplayFast.packedGroup 6 0x72404d87790ee61e4c3c091270d8a270c3d747938ef21dcc2e384f10392026c83e89bb0f021e3e3d791268f0306d42789135236e1d1406f879304151de62e384f1013641f42ed807f0a4e1da489383ab2e96082c0c883291b7d1da6293807f09e217fc1d5820b0652083a2edc4f1177e2ee41d5820b03da250406f890b225a31422e3c09b20fa171c5868b0914f61b1450e45c78c0a026c83e87690b8e280c5408a752e122d143bc8f1a8b8f026c3b4820520fa171c6718cbb144624a40d981c08b8f026c6618501013646f42c485c725be0eb47628adf162e366454c45c78662176c8a285c68ed3072404d907d0f021da44998a0314fa2a0419886c30f5e2a1a3b4c09b0f0241e428085b70392181483e878f123232ec51186ad08561da444b87af14511e3e3c085b70c0a395a3c0c09b20fa1e04501970928aa1e923c0c09b20fa1e0465d8a23122a24a23c0c1c9266a1e023c4c1b5075e39f23c0c09b20fa25943ab877318211de68988a868eaf13c48a946c58a4e4d522edc4f1163a2a1c5148b2b13ee47ec44143a1a3962f1a1b8c48d0e12224216ac76d07410b068918a86838b06840c7410d8276251a04dc7b705aa1ef43c781c509e2026c08680730756112c160959b215a458c2da915516562c74356850d24de220c4338fbd2b4d0b063de83ab0896071404d810d00e613c48aa8a87145216d416042d592560712160c4f11f7a5bb40da929a838b1ef40e287b7013629ec08680731626472ca08890c838b0b0404d87bd021a185c0e285db0f121e343c0878f0f6e0eac10582d5215a1d5c0c085510b6e5d2cb7c90c706e21b1463c81730c8a1de23abd0ad2b362f6c10542d58f6e1ef41608b5b013607142ed878d0756082c16a8bf103010b560f6854b0bfe066416a8811113e531c1018ec916a6034c1ff853b09ad0b563b68613229e216c4a087a109160b545aa45db8f7a04340398a8d0f1e1edcacd90ad157a2adc55985b10b531ab42868c6e838b176c2db87b70f1e16a43de81c514be295a0e2c5db0f7a0eac105974b032216a4086807301be07122edc5a90302043403992968b53026c3de810d00e61e243db83ab041616a40c0974b0322282406f83290bb632e4300852729ad16a610585ff0bb50d261a48a7a85831edc160820722b6026c160820713d90b063db82c086934cd458442c181361ef47dd87b70f7a02d43de83ab04161e3c3c0878d03d6026c08680730c2e0d240d981cf03025d2c1b3837105810d260f58a09157a037c99b881118a1073e2d4927103323a8a0acc3d50ff2057a0aac515162d026e2df87bd021a0554278809b0142028ca8280b50d8234cc3c6878f0f6e0eac31790452bbe112c28081730a6a3f9c2e386eb12d2468a04dc15509e216fc3de810d0f1a1e3c3db83ab2516112c0ac81bb183218bc0e7809b069204c68aa8a28813704340dd8c190726029c04d808f1d1a15041b881a10262555c3ab4349869258c48aa89ea839f16fc317850100e62844953915509e22cbc5958b1d0b4e32020acd1910f6e1e3c3c6810d039e04243f8862f04e605623f8c4f11452549450b415989e2461c278815922b20e644f58b2f1f52038c3758df4839f46443db878f09e22844953862f0a02171c0ac8a1f1452073c51145c795d22b8c0e78ade82b313c48ac88e9165505562df87bd021a055405a815912be258c56e878f19c1056608680a3014216fc3de878d0f1e1edc1d588e50c5e41140b9816f0a6a05648d18225045220b20acc7f116b505563de810d02aa28743c687b707564a2c1058b0f02b22c2c08480e30dd63644b178273069237d4053840116110566589876d143a16fc5088159269a2c320acc90f245a2264486887f14224a9c7e48b0d1a162c220aac7b70b7e1ef408680730f121e343c783ab2516082c0c085a70bfe05540dd8c190c5e14042e38b7704e60564527891f123a1bac4d68df282b3082c2d385ff0a02171c5bb81bb0b7e0ca4521819102b227544ec9181135a1bac1a4962e82b307b40ac820294873a348cb8d7c82b3204440b914f0fee472452181588b8f16fc50892a70b8e2da452b45c7a54e16fc50885c7179a32045df45c781be4a9c0f691cb1216243489688ab0406064474683932d7a1d9a107c0df188105560aa820b041e295c2e39180841f082c5bb928b030232ac1078a4f145e47243758c7d121629444458399184232ea655c10904162ddc94581810bfe01cca4a8349014e36120aad28b030217fc10580731c1e295c5ad8cab0652327440b87f702aa057c08781110a4e2f345df849920fd383e105928b030217fc7078e45a57a28ba707c76d193a20448a78c970f45361606f8329193a204440b93370fee361466b4df3864646c2640c6ad19021d9a6c8cb0b0416250c50e4969937e13c44b44d8b96ae13c45724ce3945e13c450b4cd796a213c456f4cbb949a13c450f47798ef220b216ac6ff05a9329e2d89208862716fc30181ab06263a4a63ec1ef18f9283e5048abd15662adc5078f4c98a331441004c8b816a2a32628c1fb0bfe4752601c5bf26e12eae19480df1c96338c6c44b4988ae10ac55b4a9f800a2a7a561cd131d8609ac73a4a9f9d0a347c78a8e9b005639624f3c2d305f6218e68a8d8b0fa3050470742d39a2a2b0c6c5420f94ae0efc517410d90c60e9c086878d0f1e) (ReplayFast.packedGroup 6 0x451c460912d03224b743aa88ef02520e9c5df83c90ff11ece09481ed0bf62af43b983c90b5a232445f88c111862314449912d115621fc9168ccd04022ad4069860d2cba224455b8a1715661ab4215845707fe266c37f8a3d0f6617bc3c684da942f04a429c92132d862a6a507d2511411072e2a581991d92072c45449f193e20eb41d3928b06ce23a431188bf1186453c45591c913aa2aa4b8e489fa972227a028d49b0ffa418c02849eda7f23332272c5a509c927464bc84f113a115deb3483b316b113960db854b0c2613942bb49ad95d213c45ad4989888e2b724c2c44716a525b6194807f0a4e083a495d3cb179522be5ac84f115cd13960db854b03de16942158879115e207c27293bc924f178c8fe489f956a227c5594915837647c2484c7172bd923b6b808ae691d3168ca1f48e58bc6162c71848918a4614444488ab2913f32b43118a090a2222468da8ab6911b0884442c1ed12d920f641e88fe86cf4a541b3892690bf45d4ac7481984a20a623fcc2170432162c6dc479d87b221848cf885d10ae13c41d78809249227843fe839f0052198c3ce47a5ad7e2b623c9d19b15c11e0640692af2d121ff4ac78a5d0d5200a402b8b3d010d1a3e09586690b360862216c1eb0776458220dc0051e410da6304841a8583149c03f88ab10fe467c95f92d88137026cac682c08137026c3c087a50136490c2d385590f020da427882c10b8e026c21686070756506c22591310d1e039c37593ff1566146420086ad18421e4c446853510fe2d22347c4f127fe2ad2216c7810bfe0da427882c10b8e026c30383ab25be506c22583ad16ee516c55a868f14110da63c0809b0f4a0b04ab385c70f0213c421687f916a6156404d8a8d0c0e0eaca0d844b10320da23fcc09b0ff110b63c085ff09e2171c04d888516a626244c28ce30a42181c1d5844b193a205440b887f1146223c216968119ae123442f48858582026c532878109e2171c1d5844b16ee22148e28a08910b0b0404d87890756112c16088850f02171c04d87730c0e17fc278916f079216742c792f909ea07a4b7a8817111e2244b578ab69123478cb7a478f891a1e3a442c78109e2171c55a83ab08962ddc8e2485fad322d523fccfcf05811e0616085c701361e0430383a717ea506c31980b52d9d10be20085fd085d1e4e35685192d4a42ea3c0c7810582171c04d82050c0e0eac5fa941b0c66112c37f85010ff214d442f8ae515be3ee457185fd0f25217ead682c08ff3026c160860717ea18cca0d85c72d9d1e261e4871725f11e062e383a716161e042e382c12ace29fc04d860728362c54102821d036a1e24510959b03822c7a3c4c5c70136181ca0d8b150582559c53f83a716160eac22583250f111e3e30080e70f1d1fc6acb8a7e8f1f1bacbc1468f89e22acc3758c9d0bb74d5c610436983da1fc2160c2c109e20da42e3809b074e181c1d5844b0d1e295c8c085db248a5e1c5e881ed157a20b45df468f85820eac22583a706d2171c04d878f0ff21e943039787248a2d8407381990d1e180427881ed241a15f466b959b17711fe63039787248a13c455a8b85040a46a23c7c3ab08960e9c27885c70136293c0848b770c0207b43b687f919761e3c4948401105a37dc50488ed1c891e3e04d878e905b10043f847f98c0e5a645ff8a508fe306646138ec88f4b08140c047938dd610be2158d2e85830e9c04d9243085e0b047dd8adc858346641604781a24a2b82217c09b040a1e041d3842e8f03026c942442f86d210bc1d5844b0c0e171c04d8fd9289a566ca2a86330a021e045978b1d165617f47d486eb2d191e0604d944d2b3645545849491161910be2e3918107562c2c8aa8afe86d30e9c1b4442d8d5a16c407086010802336c93096b3184212cc0cd8195085a10bc3a487470dca495a1b4c3690b7e026c8de463f89e22b845a28b1e86e3339c44492f686d30da41b88abd14f607b42e38ab501c218043b6813f013651144088817245a181c1d5820b0212304c6738ab72d322acc28d86eb0d5a432a1b8c3ab0b8e04fc08483690416026c1b88bc701c618fc3c791268c7f2c4c10585c7178e038c09f810901361e021b8c5c7027e04241b4820b013618fc07183710f1f24246f043718136171c09f81090416038c89383710f1e2c249978ccc8f1f01fc2008cf925a637da1b8c5fd0136171c09f81090416038c30396990f020dc45864781833236041b38de08c7f0da4303863f224e19c62db8a5e8c7f0da42e3921516150da68b685c71e520eac22580e3064a04fc08484f101360f646f0885f10c20da41b3835506ca222c7018d811bae36cc3389169006a1e742fe96910f021d5c03f851b0c7d1e0630384f12d324554595477988561da630a81b714c64b022e3c6050136491404d94470b8d1b161d78c96839f07ac0d981ce8bb7026c10245c7874e181404d8bf3013641f42e384f10d8a330c28091bd0b12176c5048ab3156e2a343c0842b03d61dcc5cd45db8b8e13c404d86c5040a449c302907d0bb644c496f83ad28b6512c5a845db89e2176c3b4877914a1176e27885db14991b162e3809b20fa1b143c0877309e224f40e48c108f0313c4507977e8d8b171c27881c9013641f4362891d197629443bc878f09e206d4528842b0c2216cc44247798d5a16cc2788a5724f6225a362c5c709e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c3fb8c5f017a1db41de839f05aa1e9c1a682a30e121ffa08dc4f1074e026c0278bbd17a61db403b928b179e17fc08d8b590aee251427283d4823713c41d3809b009e2ef403b897513a22aa4b3740778136013c1d384f1157601dc5ac811b074e013c04d84f10756082c1dd92c128b620745e7912d06ea33345e2411b81360e9c03b804f09e22d641d5820b0236056e4f68bc48237026c02783a709e22aec5de85b300ee2d640d9811b094a18341108a552cba2f2c215850d07764b0440f88ab10fe467c42986ad0eca563c22b88f7070d01de08d809b074e013c2788abb0756082c103815b02ee2f1430080e7199a1bac40b87f71092223c03b8a552bce59d20bbc04f09e20e9c04d8abb03da0dd49fe8bce82b7013c27883a70136046c1e48773157607b45de83f70d5a2f14306822114aa59740948bcb0c2210ac0da81cb179e1d544fd968913ba1bfc47a85c50f6a28f489687b28237026c1d3804f09e22aec1d5820b17a61db40bb8bc5199a204440b90c1229e1fdc424888f17462d641fb8bbd00ee295409484e70f4101de37580e70c020ca4290968102b6536416284b5091a1244029811b00ee01f43399107046d0fde1d383ab09e2082c027809b199a205c44786eb01ce180455d81ed105a14645e784b50eaa0ffca5b819110bd072e2d99271102220548cf88a3039505de27883a7009e026c5e98abb03da05dc1ba8bcf24e24fec4088b5907b3453ca028941179505de27883a7009e026c0bb8bbc87ab1bfc495422189e20e9c04d804f177a16cc1d5820b01be0ca403f896d2de617fc0af8cb9179e1fd40c8875510fe15cc1ff92e482ef026c02783a709e22aec2d98b4b17a5013e0bb928b0442111c02783d3009e13c4432917d20c62dd458c85ad16dd088602784f107560e9c7de83f702ee4a2c02784f107aa21948be90630dce2cba0bbc04f088e1b3442e90c10eae21948be906307b213c41d58b7502ee172c11083270b5e3b94b03417790ca45f45ba804f09e205dc3c987818a3a5c8a2e5d063009e13c42d697231c8e140428885cb0b92522c3ce8a808eaf13c40f780b31eb64cec50146cd888e0f4c0274447875e013a1ecc04f0756111c1ec86cd076650da373c04f076629ba366d063009e13c45438b2f0b5e2dd4a5c875706ea27aa1ecc3d907ef46641fb4447917e232c8a7886707b256541fbc4f1064e2c1a110c4f1234d05de278885d10ca43048be906315ca02cc541404f82ee013c9458b0f0bee168c1d38221143a14a431188bf2182111c0bb804f25162c3c2fb85a3074e088450e85290c46230c455895f12c60fdc1e4880d15da19acaba8b088cd706ec85081a1034e4e545754493837616242cc86cb272a44145ec43f782ee013c9458b0f0bee168c1d38492809f05dc1d38a7b0b5e088450e804f17aa2b72027c3a702ee19ac58987730756082c1108a1d065214a453d85af12be183c1fb8b0b036a5c8ca56933111862c2457688ab233e0dd483392af0ffa563c58786a700e606442a5855b10f210a41e48ad50482104c0278483090a51d475f84c90b1208641788dd1153d19ae1d3817714f616bc1108a1d239e567a110c17704424a2c58785f70b460e9c31288bf2182111c1108971074e05dc110928b161e17dc2d184939daa2c4a223d2c115b908860bb83a704422c2c53d83f78bf216bc1d381770a3a188c461919f1156230444588bf0756082c375895d036a563c3fe968920ce4abc0c88b090d521aac4778b0f0ab61d1c1fb84b0844305dc1d38989074e05dc11083a702ee29ec09f895d12c20eac105860f161e152c2fb9063117e230446188ab233e297483384290e8e1d243348781161a0e8637387030ee2124c15186cc84430dd496e8b0882ef05dc1d382210756082c9288ce307424f94a5043a1874e08840bb8ce30756082c26f8a0e84430e9c1d5820b02ee07b41d0928b0442111c9f28180888f2d4c6c5851d24c508861d0928b094a088483188bf21824b0422383a102ee0e9c335965d16a919ae0bb83a7130e183430d87730cd607b42fd928b094a088483188c1225a07fc0c8820101a6230c43f880d166a0e4c050833d270a1fe466b85c10a724284240817903721e423fcc5110b461ab421587f8888f0e8494584a50442418c45f914f218205dc1d392c1088d1fe622b855b2721111e2fd8b5b0eda46cc9a687a12b621d0220ec5a3250d0e860bb83a70756082c1d08985199a44b4460914719150e862528177074e322c8a388c1225a22341ba844725ba2d420bbc17703da107494585fb074e0eac1058ba90b46418c46088c3225a21fc64e8ccd040207fc48e891f149e034c0c883a10ee630441d3860d0376026c3c68ce514a214444068a39214229348ff903087430e9c2d18ed514ad05de1d3841d25160d9c47481ed0bf60eac1058625118244b4666820112e2034c1d3928b06ce23a431288bf229e0e8404d83a70f7e4a2c1b388e90c4a22fc8a7860d02ee3c4c29781c913e2472c5df41778a022404095849902ee02549cc47b38b1236e23d7c5b90db110768e985fb074e0eac105809b03da1ecc5079147118244b464e8ccd040207fc48e891f14ae293c44680d303221ebc5698ad50c1a1d54477878d0a8a52a420e9349009d1ece0f691d30bf60e9c1d5820b0f66451c460912d199a07fc44685fb23a6) (ReplayFast.packedGroup 6 0x230c4559213153649cc55a851d068608ec462922d1182222c49f893d0ac607b4027860f2aea2acc05285970baa4a0c15383c9025251b42e382eb01f6574c98695c88b8f0aa43b986e30dee46143da80e50dfe28322cbd5bd186a122c8c78ab68aef188444f456f89e201d410585630ade451c462922d118244b43bd8773079213c4105804f0c3a17ec0f6888503fe08040c081910aa2182c1d2918b11de52dcb0786e31e6a16246b189f512021bfc407873309860ac47d1456f8bf613c40f68a0f0b5a232446088c3225a22ac43f8ccd03fe080455a819101a6285cb2e889115662adc356939108561fe43a28457122e2ae22b1c61f00ea09063df8176832b4dd40c04177809e3bda0abc241070504261e1945111ca517a03ac3c700e9039612883051c1501e63a28191070501d603c85fb228e01d4461919f01ca055c2b7880d26f2060430582c10ac604220abc07900ea05dc072852900f2451c461919f2a2a055a072c079228e230c8cf88ab00ea0654072856fa35a01e22b1c38f0fce58f22aec0c12031151600e909889cf169493044e5809e540225ac04f2b651246b198272888f026c76b442f809e45c2208c503085d0f7e83590d487b70f6c1ef43ef81360fba1fbc04f18550f6663d911687ab013c3e243d1809e4bf21d5c4151b150e9602792068743165c74e40dd809e03721cfc04f16650e06027838086fb013c1be4383809e0e0a1bdc04f06f50de6027837886eb026cb894367809e545a1b2c04f18ad0d560278ba0862b38bc20840978786025a16ac01918110a8e02787e8852b0cbc64d4221809e324a107c5c717d902e602780b88397026c75d41b18a4e27da0cad45f28a2178c2c581b1120a501c0c8918b082901d63a2875500e905de19d838f228e230c45585af009e3e2a0abc7df1141046e09d81c9272902f602782450706010c1714079878617ec02780790a5232b446088cb225a1fec08d91d3129a253c40681ed154a4dac05e81bf021e055c06980e119a60e920abc23b071e0cdc0ab941300e60644ab282952c7a1a642bd411b80f20f0c02793c50bf64944a7a4079878617ec027811b119e285489d80792a722a920adc5ad0ac5046e1e1804f23a6285489d916682131ebc5c440e5ad12563c9ba819101ca2982073c19101cb23bc20a40bd84760e3c02781ed2b6606449029413159a034c37d941c80f3144428e8ad12de22b3203ac9fd0829013e03a809b009e0eac58283a716220c9c476809b017a0394027807500f22c8c1d58b0519ca25c42a18a6b144e04244a180e30f1a37f2072c0750136013c54283a71622039457380b3218221741d58b050762569a072c0750136013c54280bd00f22c8c1d58b05074e2c4419386eb0b6a0f241d7923f07a22bdc42e8861109e22ac96192af2d12092c3538b1b01ca289c084944081cb04a4052833d062a0a646d18fd480f3026c0278075074e2c4407380750136013c03c928b165a02f42d380e5144e0e9c588897513a233941e48b290a2a0ebc91f8af7072619ac2a2900680f30e9c04d804f00ea2c441d58b05064e2a1403c83a70136039403a804f150a289c05e8b1107562c1419384a512ea0f2456a85b5266a0ebcb4a88091db22c6c1aa84131da223dc77c40e5817a026c1d3804f00ea2c44072897101cf449457340e5874e026c027807516220eac5828327150a01e403a809b009e2a1405e83a716220eac5828327079216d41d7923f2b4e2bdc42e8861067a213c4558fb525865a24957836504962c6c3539426817b0e9c04d804f00ea2c441d58b05064e576c5984079ab862b9a03bc4990a5e51cc90081f503e620e40114075874e13c4027809b00ee4a2c5e785ff0756082c03a80bd14aa327440b87f7111e01e45e285212d02317c245848d021e24245e54079874e0eac278820b009e026c03b928b179e17fc05e8a55193a2054455807900ea169c4ba89d11eca2f2c28a856f16b20f2433592131701036624c852b210a48cc96540bd80ee01e404d83a7009e13c41d5820b06ce2d640ad804f074e026c278807700f20d9c5ac80a30b824a2c5e780750b4e17fc2a581ed0756082c4e589cf0a7259745e592c10ed220742148433086244b484d8481040207fc1ff80e501b206542ae87c90e921d1c1d088b280f3013c27883a7013601dc03a928b179e17fc1d5820b12ea27445de80bd178a01e452a83292de632741078811102a205c04090c1112621fc3fb922d1702317c08792c116b233941e48bcb20e6124c5d389f4817b039c66686eb0bb501e602783a7013613c403b807512e22d645de928b179e169c2a5965d0ef22f2a03ac09b074e013c278807725162f3c2ff854b03da0eac1058bd30c261db403a8bc501ce33343758811102e339c42d87f7111e48b45e5848b18422ef42e084372b562954194852129b2317c25a8073021e0ffc24284ff0d4e1cc203ac09b009e0e9c2788bd300ee4a2c5e785ff0756082c03a807914aa327440890c1112602f45ac85771f620834b9e8bca817b0e9c1d584f10416013c04d807725162f3c2ff8c9d07b2204203cc07700ea026c02783a709e22f4c3b6836723562d645e58709128901d6252809b009e0e9c2788bd30eda184c03b928b179e17fc2a581ed0756082c4e589cf177a046c52a83292de632741078811102e01e403a8857229e)) (q (ReplayFast.packedGroup 6 0x56e3f387c523ae0e4412c815b0eda0fcc1de91cb0d5e487448585a1089a16c43058755158a45fc8c5970f07fe0644736937d15950fce0ae915d07e5056e0ad8a128f8b1f9cac683910f8a4cc43e447c595ae1f1450a47e7872256343f391d708d31db454285ad08d11f9e59887c514511f7e9db87628f93488c53947c58b5a1abc463959e8f670cbc51444979586125c686826d1d051ebe1b595e48f271e541b682ea8ef72d7c0418ba48dcf130c5eb4631940e516c5154497958609a41338d1c885b14442948a2287e72a543738a7486830724096879085830b0446140d5857e3f1205ec2eb05ce091c887403d885a17ec20a85a3080e189402780bd007a234cac680d4807b064405e84150b4617ec31288bf229e00f41c8815d2b1a472c4068b412c7a08ec3a284b5272206e47a040d58bf6230484d85a30abe19bc1ff83f30e8a44b445f914f0a96057430781ed03fa502406980d521062d8c4c787470eda250442d84970f4102f6ac68407082a168c2fd8625118244b445f914f02ba32748e58b4e807b10b401e804f02ba101c05e9657082a0d04544832f066e3b2a1a0c5fb009e05740cc877b25f61e5437d87c8817b10542d185fb080e1894460912d007a013c3d9838f2c3900f6203804f082a168c2fd8625118244b484d87af03321dec3c98ec907fe1f143ef838f2c7a18c41a0823b007a02f466883e88fbf05742fd81ed03fa502406990830f93203459c47c5880e10542d185fb0c4a230489687af0f261ecc0cc87b902ba1e3c19d83ad0f8a46cc5a747c5827e2eaa3d9c5fb193a53d23d7c4150b46101c3dc85fb0c4a22fc8a7815d17aa472c54b47a9865e4fba216c42d08291e760cc881d103e44b48cf8c9e8f27230c8cf88c1225a22fc86081eb033206cc98d8f3326bd1e463248be68f1f013c9e2476f807e00f41c146e78bf62034544456f8d5e404a20ec5390d81101eac6841527ca1b9c0ae85fb083a28d43b78b4f080e15bc5af476f82ba204c4cc8997072207b419f876f16be17040518b711a0a1734b4e819100462d9cb9685110a721e3c5b1476f8bf615ba373c6e727ca1052373c1ed082a0574373912f152d1b9e0f6841502ba1b9c8978a048dcf07b42fd876d0c1e10542a59063117e216c24588c311562304896914f02ba22144a08a912b5646e4547441d883a10520abc1a702ad190604095ea83ff1b9c0ee419b809e323a0aec64100ea07b494581ff00ea4a2c0c086410336013c2d681ed02ba06ec2fd84f121421dbc9288cad0a52082c460888b0f221abc8e98b832daa1dcc3a2887516f60384a04855b211a33945be4791995a1dc646188ab0b5a1d9a3b7c80d14711d5e294900c8337066c0c886410bf616b4278815d2b164a62320c07512e2013c0ae861f2e7d066e03a928b0302152c3ab87730f260e4c12c85fb0b5a13c40ae87912b16188c46188ab1182426c44588bf009e07b430e861f0c1e1e743a2942f2712066c3d49515041608ec1bc84b526de006400581f30c82216c24585f30f0e18347b7464187e613c43b787710ebe1aa435686ab137219044008827094a03849d38f170a8e04146d547a98bf64e4465d479d80ea1e4c2fd85ad09e205743c8958b0c46230c45588f904164944aba8cba8f2717ec2d684f102ba1e44ac58623118a48b446188ab0eae013c30f86c12d7a1dcc9d487930a8e40823c9c60d10ea1e6c19192ba8f23013c0ae807509e256d4b5e91f28d1f434c347475780ea057430f87bf0f2217ec2d684f12b16188c45f914f009e1e4c3ab9515041623e43a29391119e2efa3c9c7bf09e21b04b5e902c8f2313c4ada972e8f1b1d6c3ac90690ee6013c5ca88750f522e2a0ffc19103fd1de6115822506f51d964e282ea83ff17ec0ff913f17511d5e8e58a5682bb0f1c0ae47318786308a0aec3c302ba0cec03a815d072a1b3602783e882bb01d41c8815c8ce71b042e085608bb73c2c78787231d8105761e180750376086408785db009e47741f484150642418c46587fb0ce601cc294815c8ce701d40dd804f07d2176c8ee841520c6231491688c1225a4b5c0f485fb03ba064446981fd0e8a037c94e86e3064214a439b83371da5176e2e3807503760e448ee84150ce622041e1946d0bb519ce36685c700ea06ec1c891dd082a0e440dd83c3289e04d4a3686730dcf07842e080ad001600fc25a46cd80ea06ec1c891dd082a171c0ee81a10ce7069c2edd44f0276043c08d892f168e24922e5c71b1fc5171ebaf80748aef182c8c5456f8a461ab479245638df61e521e8c3812d0e0df203ac56f009e187c2b18577228e230c8cf877300ea563c9ba9129032206043a288ef10ea29642a38eec80eb158c3b98577228e230c8cf88ab117e213c2b78075009e4de40c087550c1621d40da958f255e1ff40c886a700e60f44af28381072e0d2c1a18b9f053115de2b181ed0ade01d4027861f09e216b43b985771412171c3aa860b074a21d47368ab50b9650240708d93032223bc2a345c7830201d42788577141207b42fd856f0ac62dac3b9804f156a21d43a285978a525b522bbc5630ee601d427885ad127e24f40f6856f009e17ec2bb88c3118a22ac9169213153608ec9398343156a14742cb8ab90eaa182c1d285cb05c60f24153946d28fe171a2e5c0d32e9e18f22cbc07509e215bc2d685fb0aee) (q (ReplayFast.packedGroup 6 0x3621e3c1a301b20f4c56d83c7211203621e9c5af2bf651f447e88550ffa484c95792c300e62284353824b1969068e0d181a988962c120d1c1a304165afc56d80d90a2214742918b0115fe46d457e41a3834616bc31488cb10ce0f4c10541a38416068c5838a7903525afc56d41a992e203620d1c20b01b225646248a790352168c2d5885715fa068c57f85f90f3e0364ab0908915b506a63cf80d9211218a49fa8ada81b303642248b070352144c3c48ada8a27286c2258b211609112606c844b160a16b40d48a1b23960ef4488917d2bd23bfca6d8aff21be2bf206cc44b160a16b450d80d915fe147ca5f88bf229e11248e58b06889311243dc820a8893112c06c8aff03520f343df844915a62b6a224d19108962c1450d851f0b5a52fc46588672ba903662248a1b08962c1406c8afd114a536a06cc44b160a06a450d8aa70dfe183406c86e30a5246447cb444988922bf42258b05041606a43dc8b07283e501456d444988962c141058a1b0a4a1ee458386ad077a0fba0d4c44b1602286c582885b041606a456d96192b1a088a0d4c85b041606a4ac68b068353286c5808b0510b6082c4ad89590e621c24289876d077a11242768aff117e417c9f68a790352215a42dcb05075e173c50d4857882a082c2788b028f930c843e487e69093119c23a859e908b1bac41ccbc509e22c8a416c4f1163d2026aed897c90032bbc57986c315f11ffe4ce84f112a91feeb5389ac893b1c8438e8f691f1a09746b3439d81ee12741ce47f9966a13c456c47f19fda3fcc82a872d20a11fa62e58fdf1fce1c747f445cb8b961c9c3908fee8b97172c7f047e79f1e1c9439590528f931c8c396904c8f8b1f140a1814b1bb51f1671a81511ae51ece2d689e08f53267c75a47a39fba398c2ad8fea8f2700145fd477b8cf642fa318c2f305e237c2312cb73145917263dc87c48b8f147457845818d622f7c98b44a7a13644b49af84a71d9115d60968cfa8ac719741a04541836e4b6a247c981007a2802234c01b001a0414b144465a35e13921f9c2590f7228c42b743ef8b5a3c942e4921c80eb01d465443dd8222305a03cd6b300f24bba1d4c7271f8d0dfe0499608868b023c4354189870606241bd42a38f460a8c4864337826604e4905419b91be3ce20adc5270f5104262c3859b03c902664c987b481074a9c3604075871e020c03a8099292e105404d834502b604240cc86070f7a431460a90ad28ae0eb4a2d83c316722cdc3e98b5d16750426a4b84150136042457787bd182a59243608d3324ea2bc20add49701360424acb87bd182a592454e88730d825d4a084c7bd2899020e03a8099292e10540418391292e026c1a286070f7a431460a91c1190a563485694572c920eb4bc781090332516c8eb87bd0c0e42b460a834507de1dea084c5a703da17fc084815b0d66593a0adcac70afa2b02084cacd14962afa041c39100ea0264a4b84150a96026c2d386070f7a30548e08c85215a515cb2485012f1e34cc084958d036a056c041858123ae2caa0add1d7163904263f895c714f9039e3718dfa8133056cac6807501ce26a45cb89ab07222a8c9068b3f194a2dcc39880fb01323d3a073c15b00ea066cbaf834501ce1abc8eb876d12960ef490e81090899039e0ad958d00ea039c1a289ff14022b5c35785b50ece23f488581b502121cc420a80fb03324b247a7419b82b65634073839103362db48eb8a94833701d41dd861503da066c3b695f5266e483448888f324265a5c9298575089a1d145629189159618042be88ad159e122cad5419b95ae16d41bf954c82b701d4ac680e70b8e056c46488bf2182453c96091cb1681056e91180e7ab1a0e44073815b15ed039e03a958d07220ea40738af914ee472c2da8ca528322444699874522fa52e457886fb01fe14e43e5887481cf56341c8833701ce16d48eb807507520d144be8981242623f48be94b9164a1bec07f819b256a0f743c9433781ce16d48eb8ae903de0eec1bf92ac82b72cc48eb8a8481cf11a45434075871e01d4a4b83f301ce07b403a87bd2b2e026c0ad841508ca06d424783bd066e516c0da8631226a21143a285631671123e5209281108a1d142b18b8c88cb1ef4acb809b08ca2a943b68c9515110fce03a87bd0c0e565c073815b0ee632641ba8bf50ae20e7c642941b0e8a1d4c3a784150a8244d449c40e7871e056c03a87bd0c0e565c53b958d15f23294a0d8d3280eb0e3c03a815b07e61ecc2479335170e189459f83c7172e472c486919f2b1e4dd40734625a41a0eec5cb945b0f721dcc1cf8414891f06d40ae803d0bf616bc24794030c4a064445f88ef21824b0459b47c58ee60e7a3d9ca3f02ba137c51543f380ea056c50c8af70b5e417c5ea88bf15b2453c1e391cb15f101d60ad83f3071e0e445038aa300ea16b45ea8a8887e70e3c1c88a7682b7056c3d983f288cb0f0ca7243f382b61ef41f984650f8a01f4303941b10da348a3e2c15b07e61194ac687bd0c0e0e4412c86af23823214a0d978f10da477c5634465ab1a1ef4303839104b228540da85b50d5e4704642949728361404bc7841510da298404188db08ca29b42968a6687e7056c3d983f2866f0cdc1f747b3877a1db4357921d0b4247021f9c15b2b1a1ef4303839104b228a454387b300fa1abc8e08c8528365e3c43683371a91) (ReplayFast.packedGroup 6 0x562cb798a5487a7163c2ca90f2879b1ea476543c585b209c4aa843b3860605d21b3c09b22d50d062c48599090a130c243433b9d6a3a2c15a8d9a866b48a4acf42e989e22542172c8b901b1088e19a80d8842313c44be41ff84520894b1488a701b107261728a6901b1068e0888b652c21041e2f094768207003c114870480a313240be402189ca10bc5238248803b06d40284017801e005c3988915082a0e441b389490ef1005e00381bb072222040d3881303fd003e0e486190042182c08383410ae2003c4bc8981002e254c1f7891b239624448be905f136e24d200bc00f020e0d044bc80210c1615c4629400f8042182c1fc800f0b5a005c34287450fbd005e01083f90a1600844ef8107001e16b43058571003a5b8c00b88c313c65dec4a7401d801e0574a018936802f4574007c0210c16041c2b8834107f22804007899525161d5428b894b296e16840c8914c801f00840838341009e01d40e4800f003a005c1f78103125a0fd41d9813b251602ac87c41078042041c0d184f1131605744c689d083470cec0104107820e084405a84f10042182c1fc83c503461a143a2956713a217ec2cb41a38042182c4ef898d07a626f40d189d08423041c4b1822304220ba219dc9df131a259c96e89d085d30ff401081c90c321dcc61681e92df9088e2b18107820e088c19d8211208a0ba219dc22312c6041c010860b07f245141e986850e8a5ab2111c107016a0f1411182e9a83e2742111c4f10042072432886491d2e15141cc89c10d7226f407086ad1b29041e4ec84f11301037e2648fb28043037c278802106760ba4aaf80df00420cec174848f007a4af44ca40df80420cec174898112a6507c4bc402183920fe40078021003a19443248017044614b429886b901be56ec4b5896707da593a06fc0df0392088c2969045078a041c49140df89e2072411185310a5a037c4de89db020f1ef408340df89e2192432881c9044614c435c852d0a8a0fe43568f032ae201d406c87bd01be37fa111d04506763684627830b05fe106c111898b09e2254a111c2e9208a368462782ff03920ff41fd942b044613c41e68980844741146278da106160bfc20d800f0042272411185a7035e0fca20dc09b001e007403a80d90f7a040c61943f39b42043c4b183c507a64c6c0f5819903661e747284223a08a368462782ff07f2194432495970a7e0f1435c89bd0d5a149c7ef9041044655c406c86fb08690f361e684f107720f1410891451fa224d4293853f12cd0ecea0281c886770ba40e483f9001e0ff400e86510c920cec03a80d9082a0ecc24783ef02060fcc0ae804f125a037c1fa835d0a5653bc35c8de887eb01d406c80df02ba195c32489e90dfa37aa1f9c075001e0074081897912360fcc8e793ec87e70fe41fe85010a3e0d744b543ef80ea0724007865700420fec00e8649002e19a4a7986fd067e555c1aa43b386760d0603a80d90392003c32b8021003a192400b86070f7a18ccaab852d0dfa106a19dc2e90392186419d89d12b360f141f983411302258c4b383b31d8a411c49a4341867627441f981c92b360f14007802109e227241a081af07de0f4a1f9c1c9001e0ff4010865d023641fa1f7c19909e2026c0078017137a02ac03f8d06868313c40e4959b078a0fe4007801d0b7e28441cc810513824f4c4de433b85d2003c010801d002e05744c095bb0bee0574687896285d30ba432d865d0c92264c00780210cba046c6f842e986760ba44bc8021002e003c00e95bb2b1a258c32e895320c6232c43383410422575219dc64903921edc19d83750e8a0ba4007865b004219741fd801d002e56ec4b396b912d6264c64842e9ab1a13c40e489c905d2270430683ef0a5a1edc31943ef89e2169c32e83ee85d313c44e485a70cba0ba43db83ef93a205744c581b72632043c3c842e989e227242ff85a703920ba419d89d10a3a057431193e313150cee303969885d30fe432886490d7259444de41078392181c04d84a5001e195c00e864900ea515c37e81070f320ba4b93824906760d5219cc33901b10fae253881c87a724fc2788934878f113c6b043c5923613c448f4355809e0b02174c0d9035218c46d342e786ee078a160cc3105ce0362111c329064e247a108c9630662246a105c2d725cd06a617494cd01b1068e16094da80bb017434883f481b3112c02780d909e2082c0d481a3169a563465b8bb48347112c0d481a301b213c4105821109e2082c55788a122ce4cc4524421187861e3a0d4c1a301b2232446188ab09e2082c01e815d0c1606a454592af0db216e476e41a989e2082c01e85c90eaa232446188ab0b5a404455892af0d4e3b4c1c7833b06a9068e06c84f10416112c0d481a304220364278820b035226cc4d888810e61084622580d909e2082c0d48b4d187a0364278958d041506a6945803c8347068c945885683472284278820b0722013c2d383f324262bec5da40d981b2082c1d781a281b3084458380d90352348456d4211abe6068a0d4c1a3075a081c1f58222834706a42d683d315b606dc1e28b07034622843579213243a0fbc47985d90a22147429190c104222c0457f973d15f9068e1e983c5078e29e42d680d90142068c6398347160e2b6c4ad8959102656e40d088570bee5e14a3c43c583460f141f581a287a70f1c53c81a32ebe)))) (q (q (ReplayFast.packedGroup 6 0x145452a48cf8a52144452843ef87de13c446748fd8a3a14445e048f98b5a0cd2478c4f1140523b62788a8691b71ac439b48338dc200f2328c5af251915ae5fe8d790282372a203c53f0ad6008a19fccaf1fae20ca04bc04f012e3bda083c7551005025e112810700ea0f0c328833f080e025a083c107008a00fc3df853b2279233e4678b290a1a2c6a467c5230a222c5a083c60d020e42b43df47e78d020922083c7e7020e1efa3f4c53f0425041e306853b0c5e162c8ab87e9020e1a043bf8249119e21f446d48cf8b1617bc52241078a761834317858b0136089426b84d3020e1a142f7837706c2084c83681230ae91fa637988ce8fcf200cb7c87be8f931fa43e487290fcd23ae326849b085d23a630687010492013c08395e291cb1a9401e48db8c3a3b3426ac225004615d402684d491a30dac1ab906c8d2344dc9c4431f863a0c7c40a82ca855b0ab4348466b855a19aa234c2ad18710086156802081b311a406c48cf97ba036232bc65701b11d963b280d88dcf1b9c06c46498c92036203ac07501b10f461e880d8918f435c06c48bb855a48ea244c48901b1189631280d891730ab460e48b3855a3d1a311c2ad0c4522b6156911891530ab4aa448a5855a55422aec2ad0ab9228e88180d891430ab48bd489f855a39922bdc57b01b1224647c80d88b9b173406c45c98b9203621fbc3f701b1083e10780d88b5716ac06c45958b2a0362446d46901b12216156977c90eb0ab46174873855a30da1ecc2ad07b121b61568c6a812f0ab404b4289855a0a22435c2ad187d12a615684a88e730ab439c485b855a234242bc2ad1d9d208e1568c0685ab0ab416a43e387c6036240ac2ad1e690c8e156832290270ab4b15480f99ba03623efc2ad21f51ee6156880e810b0ab404247a9a50603623ced08301b11e4615697268f1f0ab487b478d855a58e2224c44901b11e2615695ce8e630ab4aa54711855a554a382c2ad27651c0615690cc8dfb0ab4864405180a20362378c6f101b10b7e16f80d885b70b6c06c423d847a0362122c24501b10b3e16780d885b30b6406c42dd85ba036216bc2d701b1040608080d885a30b4406c42c7858e0362165c2cb01b10b2616480d885530aa406c42a7854e036207cc0f901b108ee11d80d884930ab4124410b855a042a155c2ad05550bae17580d88df31be406c46f78dee036211fc23f01b1091e12380d885c70b8c06c43438686036207ac0f501b103ee07d80d88df721d406c46f38df6036236bc4a7121503fe07f80d8801f003c06c46cb83760e4c36581e1068a068408d86cd94a6008a35ec1810d5a2c6235ccc4719460abc63a469182da48ea342c6070f3519ae6038539185d197e0278ed6880f03f420342bda0463d5c15e8fc48cbb551c11b40bd9de239ec15e8eba801f003c05e465b801e493219bc00f066d195e00788ba8ca3003c3984649801e1e32318c00f0cd501de007807681cb003c0724493801e124a244c00f091118a60078c228c4b003c69e4623801e3e7a2bdc00f0af517de0078e528b9b003c6ef45c9801e32c208bc00f022d171e0078bd88b57003c3794597801e2e3a2cac00f138d15d60078be48ae3003c9cb42cd801e0b322b1c00f28fd157e007909e8a8b003cb4f453f801e4c3228fc00f1d11145e00794ba8a27003cbba450b801e3fe2271c00f2ce5128600784a0891f003c5d8444b801e1c02224c00f2ba510d600786d6885f003c9a74415801e5372203c00f25690fc60078710874f003c9504395801e482a1c8c00f23090d1e0079194841b003c4784203801e41ba028c00f20d100f6007865e8047003c0114017801e005c1ca834700ea03641d383e9075a0fc4050810918e6064469c95970f72204c94581a1082a5d7c2ba84a102fa44140698be50a0200f402885f70b464fb4460909b0abe4fb4460888b117e453c86085a30bee183c2a591cb1f522ba4592963f036e4ef437584b71656138c454405196622b9c59191c903de17f42be86eb12162ca444585cd18422c6a01ec00f002e02844098c7303420d1c69c84a1072a04242ba910525162f94069807501b210541d383f10f72565c1f483ad032200f40be85010b4e17fc0f682031022205440b914f1146223c8e4855f17d2100437584b7091a2f84b1f8bee802f0e44945841500a2565c00b8af70bfe152c19f975f2b1a1b3459f8b97075a18540f581b723921db42d3890b121a244444388791046122c10684e3172256ac3124017a51600f400b805115b210bc3dc8af9078210542fb813f1966101c288852315e646ac577442f867e28da203c4070b8d014619f805083cb160c2c881e4883709ac73c43fb89b605c426943db82da23aa160c679020d01461c8825900ea03641d383f107d2014440982490c8a1a0433d841b085e0b041fd83db20f63dfc1598f6c87f701d461c42c180ea0fec160442f9a6a01d406c816f1885106e1d3805104b201d440982490c8619ec63f8d3680a30e9c1f4807501b201440e48da701860aac322864d018608a412c83011cde1af45e191e71d1e07741fc911080a30e9c1f8878b0f0a1dfc12c807501b2204c1b2818906f61de4272857526de193c87b8d691e6a39bc4538c7f00a10ff6183817c87f730ec15543f98b36162c96343f583520bcc6d343f396a613c457043ef92022ef42868bca87db) (q (ReplayFast.packedGroup 6 0x1d402780bd18aa0114367885b002e025c62b836906d60fa445386dd0dbe0df4b8c8187134a0ff21bec609034a53aa1b4c94114160f940278075017a1b3c1be838f11e21c041b6836921d50df6027807518ae250450580c307ca02f442d86cf18aa1b6c1f488a70caa1b74335837d060e05f41a9818d134919ae03a894107ca013c05e8a0b01860fa44538645114a193462b82290d9e011442d809718aa1b6c4758301060e07dc14e817d0cd641c2506cf151e0a347c8b98e9a8db7013c1f28a0b128201d436d884101791b6e505894107ca01d406188a70e62210436d8956941725041f28075009e0f9c62c8e7b18e23b5a4a0c3e500ea013c503807507ca013c15f894118ae0aec49a877f0f162826066898b0be5281eb6f8eba857f3bc475d82bf1b19145e9c092a71005025e28b8096940b17c42f285eb0bc62052501c0c3264927de75089f70e521c7c81e49f793ee40ea500c51116f923962c6855511c927fe6a795111a510ece17683b293fb0a347e049f78e4640fa4f8c6ad0b625cca4a5ca7b02ba2aea4a4c1ed03de2b72432c28f1f8120fe0dd83ca8f1f22bc28e83f289df1c6430c84ef0be509d613a883e8e73466457c46bda54e1b0477786bd00ea5af235ec6bd1d764a9c3608eef06521cb4776853b14751af61f2878f12961ce43809133009225243c288651dde2a4c35e494b9f825414ba1478f87ca3f041f3878f0a764a9c36082f30b851e3e39c87011de20f9c77582ed1d2a0f947e0894b1a2e05cc3c7494b92923924777473987ca3f0439c83e719b23bc40b8878f85e63bb438e8ef28e730f947e08c5718aa1e3c30389490f0a1dfc4328eef0fa604a40df835312961ce41c047d3816a1f4a444ca33147114262848888919f10b427888ce8f5b424c3d649ed860e0c2c4fa491b92363fc47f9871d1fc927ae5c084f115ed27a63a28890911b22343799028924708ac006801f1245278e824909526bd277e7d582b51bdd1fbe00187ee93b7143478549d986520c9c3a449d1865a0cbc3a44441844a08a40e441d383a611024e7cb0b0a0e2c324e5c4f12dfa272628a8ae2938f5bf4671491f8a2a149c5dc474980b628bc95e8a5680b7247448f87491252016c52b89c72396243445589c91472169c90949c98b7e1b2a4e3c05b14ae271c1df405b8e92247c50e87b7250a016a3a4c91f0b6e27248df8a5680b70efc49489cb14aa247c4fe8a2f0e92016a4e5c3bf06ea1d1489a49c98eaa247c88081ab17e20efa4e3ca1d138e485449449c797e2247a4e2c2ab067127063c282ea911318040708f1f135e06444448e08937b1edcaff49b9807e36924d8cb771361196e32d8ef48ae30f242b849b7978204445a949b3872e38620a2ce1b028a366a4d8ca1d01c62c2a4d5c1bb04260bec96b49a9872e40124cfc3910f59110622095cc933b177c754499b8d8a3ba2474c04511d126060048248925b24b45c048f1808a26023dec1712cb10f0e7e18d411f8e45cc7b843bf93360efcac68a14877f0f0c5028a0309e228241df87bd283e284a1dfca03078628143b6915d077e284c303941b06e6282a1e1c04f133a284c4788a090f7a0f0ca49499d82ba280a4cdc8f11411266602f8022932f07bc3b693152be9265614286c0856315446238939084e0ac2017c04f005d263e0c096ef161d26363628cbe8563303c1588ca29317013c62a49899cbe0ad472d49858a3a40224c0c075071e09224bec18d030e0df24bcc0c7082a24de49b81f692db3e646cd496b8aba43ca4b3c78b0da206743bf90f285231204148847e92b31c9c390902e885b256421685151651258e62d8c290ab631924adc43f027213e24acc42d144d24262c8858d0aae24224aac5870b1601c24a9d2a72cb1254686e8e3e929f447c6ba44d1acb243d4268877f20b5012634080490491253633e87b892973ecc40a8cd892931b04432c607215a16f48e08fc08da71324b2c4663818622ea1f5c1eb07d6512200ec1b509e20f5cb4a885d10c2219442788ab233e45f41c387670cc600721dbc3b71591033e06786d30391251633e85f692872c6c9768b2c8ba306dc2e848eb8c8a23aa244c3390911190629386408a07140c60049418dfa01d2342c0170169026e04d868482af0e4c0ab48a7855601d2171c8a705c521e6115873d00790dc630083708c4b1bdc31245d380ea337a16ac55705a9165e02785968ba321e42e985d1192921e6309887922910bae6d382ea927f2ee42788b169273311c65182b3198d248e0d78380847b040411e490980e2008a234c4690dfa191465047c58f8a370c71481451f6d1f1e02f81028eaf1d5c3e38d6d02a238323e3c14b0f8d241631d8ec11c2a051c68d423d847a0baa2b5c56b1a3624244918cfe8ad715ac4824937831a0df249ac81305a124be37984d6925b0574576492b9b363c8415f8eca924b0c9c194891e92472ff467547a589e21e9457b491f94aa057450e491b92361c9439590589237413c38f9050922f093c01140af888a02ba0eccf6308a634c20e9c1d303b2444a48ac3470f6924260a5814519e115ae0a4856a920b35e40a98d7081d303a46d4486990d224141358f3c920b09b443447579d82364c0a18e1487db24043ab83ec920314742908a548eaf24044678aa70ead24065e28aa7119d23f628e8511105a23f2467c8cf1796) (ReplayFast.packedGroup 6 0x219413b88e48abb16042ae802a8b03044401544ef8b7e16dc6e44133809e00ac7d9804f0f6e04cc01584ef0d720bf44c644ef809e00ac1b2815f09821dfc26784c90f6e1bbc38c86930c1a17cc82d81e9117627642418eed06b6272c4e34133ab42013c0af877f00561c542c0882309de42ac17f81330d7207dc87744ef86ca1dfc41187b70dde18342c3859b0b321634277905b03ed1606027852d0932284417144ad932602aa02cc04f00b1117626494d087e3013c77643edac7616f434e871886cf56143df435b923e1d22172c04f129a287c8b990b28473013c17184c9039108ae02784ac802f005c77b41ef802e05da0afc04f267a00aa04cc773013104460278fb281331edc1b38bf4806b013c3b986fb0e9e1d4c32480988057013c37981a90056044401a87730df61d4c1158557003e07bc30d80f902be0de460588eb07224fc42a2422b896a057e027815e83df013ca3684b502bf0d6c152415995da4fac5c1407584560e0201ac04f0de60724111865f00ea0e5c0278075006a1efc088802b0de606a451988312dfe4a9cad74035809e1bcc01584a51f5a013c733894d1ec219b4376803511b220ac11c411182ee04441e4804f00561bcc0e481a901fe04440f780d30c1a288c9538a2d096a013c1d6832100ea088c17d82e507e23bf441896d7253a01cc280874502be05648a5415f80b6057c3fa88ab2d2d0b9603a82e483df01d43df4111809e01d437981a901f2072408881ef0ee61eac38686fb05f618349c18f7d087a07dc00f854483df1efc29682fb05fa4e6a088c04f00ea1bcc0e481a901fe07bc1e5807512920bf41d6832101fe034c37987b70ee60fb41d2845d022229548b0892882230eb4861811117924f945e5445d80ea2b7445783ab0bfe088c40687f883df013c0e48075075a0c840d480d303de338caed89ad0b9e1edc45741ef89e20eb40f796a7044628620f7c1ef09e20c8422e82232d4e2bca22ec5151d5d0fc640084f117062de43618b7c86c7013c35e42158e4e253209bc04f1ffd02ae1c889f48057013c0158a310de606a40e48075015604dc10a836f253a26ac172c223072d08560808215009e28ac3354215809e1bcc50d80750cae0644190860d0b7e300cb6b81ab042a0d149538a2300e61b6c03185010d820eb477e929d0e8a0b942788bf710010b96b5e82e5161e2bb45898b0d1612169c2c042e5830217fc7974137809e1bcc055802b146206a408080ff0392005409b87791456300c9538a3a826f013c03a86f3143604041b7929d026e275430682e50ffe0d8c4d5971886c718349458c050b6e103c49e845d13750b961c981af0ce224f209bc6f314360c8427888088157013c0158a3103221bcc0e483210352040407c80ff01a601d451f87450eaa0dbc3a9874f06c602ac1728657026e233c1f887b3179e2c440f685ff0b4e425c11047b382ba427458743f18f6613c459685a713c104de09b83f12bf90b9600a897502ba234cadd40ab809e01d43df82e5020226ac515402b809e01d401586fb0ee6266a015c04f0de606a40808a3114561d14015865706de1d4c3a78d052ad202ac4d2c04f0de6088c0e440ab809e0d9437981a9146200ac32b807501fe28dc0c880f90392129436082410ee6264c3248dd11e625a3cb5d88e517ee269451a402b809e1bcc0d48a37146202ac015850100ea25d400a8191020203e452081ab147e1d1484e8a3c947f013c3798075147d290602781010de601d45158a3f8f2a4c9c37d40ab809e28dc03a8975002a1bcc0d480ff1462040407c8a3f145606bc8c480aa947f00540c881ab03ae1de43a288d3147b0604add402b8de628dc027822b00ea06a407f81c900560bec152402b92ea00ac29188cf0a52421465d402b844e3c347558e811c2a346c0158e989477088c0564a378de6286c519c075133519ae33595008693431cb6b9718833f0d243a4402b8056067a518c04f0de628c450d81c900ea28b44cd4a31809e28c43b98a330df528d603a89eb119e234c740840d1e0128ce027836f1dad28c603a82409337013c1e5899a945b06fc17d946c94571d540d74a238a5a1264ad08a1194220bfcbac4a2194fa2a043618a86915b05bc456425b809e096a50fc04f1f0d286e0278a1a9353013c4d44a1b8c0e26f250bc2811f820b62270d05b1175046627081188e231c441674a1589e22c52509c04f02de5424175494d809e3bc21b3c04f288e181c1b3894d1379283e0278dba9417013c6a842bb809e0aea4ffc04f0186030463b86b921e526661b28c2c8073013c63a8cc1183e332401c8c8c9283058c0b6895491e3013c81348a7809e3bba1f3c04f07cd22960278c608d7f013c35f4869809e336205ec04f0179216e0278eb28ea334247348e6b22e639721fdc49b07f51c36386849e8dbf21a44ff441b9dbe106c68a46dd85023b9a157ceb51d160abc76546db807602fc4cc430986160c2410c40e9806203a2335c64f0c8e0e9c37d44d19f8a32f47e543fd8b124ec21f2c3e50d890fa658983c115b90f967de84f102ba0ef45e943c7878e357c81a845320710f1e1e38d5d08aa40da1e3c451078d0ea614388a8871f097c7ba437d8e9a1d4401e4123817e1c14091802286d30da439583a886d340843948fc4812f011426840179282282c42086db1282282c061822907ca))) (q (ReplayFast.packedGroup 6 0x29be0f789a909e24c445c14a6d8f6e18d21b1c1ef135213c42de91bf1705010e95381ef135213c4b5e86c106c6010a4d4c1ef14da2be43db9567135129b60f7919915d929ae01d803f05d505560f7815494d307bc28a8b0c94cf07bc585815d107128560dc81a103c5148e0f797710a3a148c50a4a6583de0fba120c1ef0481007e0f782250452007a2a4c549097913467eb83e6809f013c2684369809e0da2531c04f1f99281e0278a06857f013c15f47f3809e1fca220c04f08812626027898894c3013c70c4a5f809e44321e1c04f07850ac602782b094b3013cb9c4a57809e54c24e0c04f1381277e02789de911b013c44649bd809e26f2529c04f2bfd29460278f52847b013c11e4939809e24e215bc04f056d033e02780ce92b3013c4ac4a4b809e34aa524c04f1aad291e02790a48d73013c35c486b809e21aa522c04f1ab50af602782bc81b3013c06c479d809e1e7237dc04f0df50fd602783f49487013c85b41ff809e07fa232c04f08c9003e027800e90e3013c4384765809e1d92373c04f0dcd29060278bb2947f013c7d24a3d809e436a079c04f01e528ee02790f89147013c4514a37809e418251ac04f2539174e02785d293f3013c4fc4a33809e320a152c04f05491ea602787a88b87013c2e142eb809e0baa2b4c04f0ad128c6027964892a3013c4a84a2b809e3de2387c04f0e1d288e02795029443013c9fb42e3809e0b8a50fc04f1b6928460278f2a9403013c6f449ff809e33124fec04f1f0927860278f5893b3013c6f74797809e1e5a4e5c04f1bc9271e0278e389367013c7fe499b809e3e824c6c04f1f8525ae0278eea929f013c80d4929809e3e023cdc04f0f351e5602787948f33013c3cc491f809e38ea484c04f20392396027902491b3013c7e548d3809e356243ec04f205521960278dec9013013c7794801809e3e223ffc04f1eb91fe60278f548353013c0d447d3809e39ea0e4c04f03911ece0278d7e8f57013c727476f809e374a3a8c04f20291d2e0278fae8e6b013c6aa470d809e3f1a377c04f20011bb60278f5e8d7b013c7b8469d809e3cfa34bc04f1f891a3e0278f828cd7013c6f34653809e33ca319c04f1b19188e0278f568b1f013c7124585809e3a522c0c04f1ef515d60278eba8abb013c68b4513809e3712277c04f1a8113060278e3c88bb013c70f4407809e35d21e9c04f1f450f1e0278e2686cf013c753435b809e3db21a4c04f1f550b560278f9a8457013c7c841f7809e34020f9c04f1c21057e0278dd881bf013c6a640d5809e3fea05cc04f1c55010e027902c8073013c4a68e5f05663982015c94d009e03546f34017809e005c00fc15f0dea00ac01c81770f0a1dfc00f80df0992133c07e80f7008602e48c484830146023449180228173013c015815f0dea05dc3c2877f01be010c05c8039099207cc77681f70aea0f641f7404386ca155c021896683ef25d405a852319ad07ce26483f107de1a3c39a41e98aae07cc4b3419f809e408205cc03901be03dc07e815f099e130426481770efe1e14015860d2a0a5614491862f0b0a010c0118349017221f41cb4155977a057458440df809e037c00f802b1ea60b8c0bb8039067a0554a8287bf12e21f4a0aac04f05c600e419e89b30055037e02782e3007200ac19e80df2a0a26ca06fc04f05c600e419e802b1366013c0bb87bf007246ac171833d005614e4a81801f1ea625c435789eb0f4a280200fc01f02be00e406f833d21c504ce278815d1795037e027801f02ee00e40af802b0ca604cc3608fb30a7218e437a836501fa03dc0b6816301be24244b34133803e0cf401c4131809e253a00fc04f02be05dc3bf878500720d9401582e30d7208e44ff80fd21e6007c021857501be1b04b3c856304a61a5c20381f681bf1e1407e801f0efe010c2ba84cf2312037cb8c808d01720fe4ae5839680870d940c3804281bf0d9428981a100870b541c0401f803e597cb3180750ef25c3c1c981ae807300ac088803902ee057c3bf836500561324021898b12d5010e02787bf2916233c77640398c1a00e4319804f0072057c22e802a8073013c0af802b01be013c306815f0f0a00ac02182e3026200e44fe876f06f613bc3174039809e04c4015804305c63f040af80390f0a04cc2f781f306ba012c3a58e55035d04ce027802b00860b8ca81813305fa1fcc3908f5310ca3862099c04f0f6e057c015804304560d943bf84bd0c1a480417195031bc6386443284831f7a13c41ad4131809e00ac02182e31f82540c11587b702be1dfc01c87850dde0e0c1c0886513fa0e4c7a987210fe60bfc17e83ed1bc641cc1a583531f7a193c278871900b643bc0f483c680871edc015860d02be1dfc01c87850dea1bbc3718365099e208c1b3834907060e0402190f320b622ec452804f106207a41a589d9094a3f0443282770906067c5f58133075a0f4c2788a2102623b140aa8eec826313c4098413393b204cc1e9c04f09060d6c776419f890620c44ec86ff05fa04cc02d9127078e067c3a887330332237c8e68abc878f149c5598bbf0eda0ef40da91e08267120c2788fbd078e576c58e4043809e16442c785eb0d7219ac17f91ec8073013c099815f0efe1e1437a86ef06ca00ac2c084cf0aba259c1e985550d723f0412c866b00861c143118251007119ae7e0838300ea) (q (ReplayFast.packedGroup 6 0x21160f7884487a307bc1e849ad83de26b2551c1ef1f911b160f786c48e8307bc3a04a9f83de338a4b4c1ef12d12a760f78fbc953707bc5bb4a9783de434a54ac1ef23012a4e0f79522938707bc4e149d783de275a4e9c1ef13a5257e0f7895e923b07bc48e498783de261a4e6c1ef13992a460f78fc0927b07bc49e4a8f83de2f1a546c1ef17812a2e0f78b52951307bc5e249bf83de26fa52ac1ef14a9293e0f78a4e945f07bc5174a8783de2c32541c1ef179129f60f78bcc94f707bc55b4a7983de2d5253bc1ef179529ce0f78bce94df07bc55a4a4d83de2aea51cc1ef157928c60f78b10944b07bc5854a1d83de287250cc1ef14f5282e0f78b1292c307bc4b0495d83de25723dfc1ef0f7d27560f789d493d707bc56e49db83de2d624dec1ef16ad26ee0f78b5a935307bc546439783de0e5a1e5c1ef079526460f78bd2831f07bc1b5836d06ae063c1e84971916e0a6402146858d0a01da4b7c1872e31259622084cf03fd25164c58365097924fe63390f0925b0a9c1aa48cd83de2c4c0ae8bd29147028c03b45038a064f9c38d8b5c9113282c3d2c48300ed1ce62ef85ed0f311a1678d8f13089e3c22334c0a700ed173e9538076859b0dd450d87b70cfa0b322e3c9af25c1124e7658f1302e2366a1cfc49905374eb403b40b583de02d20e0c6b1114d06c611d829e826707bc1cf85cf00ee16c43568ad3026610ac0d880430ece0b8447d894b215e25c4086805a836307bc2e7839f15a604cc03b81c100b606c437f91b911e623ec44990af245a342a0d8c077216207bc3b983c90f6a1624569839f0382173c02d8077026610ac5328ca7036201cc4a5829b0726285214dc07309260e4c14d41c183de01dc2e7839f15a604cc2158a6507921dcc4b88129067a252ca368d9f036a27ec4f881c10dfe0ffc89387b51ad6182c2c4859d049e15b40d685c689bf1d1426f45cf80ee16c428885ce8ca31b8c3cd45cf9c0a1d9a288c6ad00ed0e7e3db8fcf03de0e7c3db92852622449c1ba8a1b0cfa01dc02d85f703de24f44af801f244a25a21cfc375143619f43a287b70ee601dc2fb81ef09e2007c4b4839f2d7225ba099c1ef02662c32122c24505d5137e11d84e48913088c0214335a3a246720acc37509c62fd204dc7450135045e1d8865080ef045c1d781ef022e01dc65d81590b9e0cd20acc1ef022e01dc65d83310912056408b84f1163a0dd43a296b0891307bc26f8cd687df0dd430387b7128a26f203bc1ef00ee02d466b407783de137c19a8159022e13c458e877312ca12241f785230c1a19a42c680768913137c19a811709e2144453e83af091114460ac811709e225c458e4489822e16b40ac84f1163a46740da801d11860c9c8cf8a250911137e08b815909e256b458e44a78a2226448a8919c840b08ec0e44159a332045a0aac7b71145045e0f7811719ae056495e8bbe822f07bc0ac8bbf02aa26ec08b85bf0d964a2cb5e8bbb0eda169cb95415982aa1edc3d2411783de137c3d28bbf239607bc26f87a5177e2c2408b8a4d15660554303890b121a129c8c18bba822f07bc0aa8b090d0a2d44acd95ad02b22efc0f6811709be511c1028738822f07bc58481550d0a2d440f695ad177e566c0ac86071376541408b8739976e1eec2be46858d0a1ce23d2c1ef02aa181c58489bb06ea294c33e85f719ae4b0440e912d0b2e138c5db8671999a16520aac1ef066a2c240aa91c319ad129e0f7909b225a1db430981ed0bfe129c9af8c9d1d922edc06983ff1119137e0f784df1566181c3db8bbf0ce207bc5df8b09156648545dd473983de137c5598b09241a2efc3db81ef0ee60dd43a291f50e71137e0f78ab316120cd40aa84df19ad1ce61cf8bba87331d143cb433583de0cd45de43638476088c175433589e22c6a0acc1ef127d043635885271ac9010e08684f10e7205640f783c9008604341cb83af01a9010e0f78043021a13c44f585ad02b225c419a8a1882b3043402187a4821b07bc5768043125a27ac46488bf21824b0459a404383de26a427881590086043451c933516f1010e1cc81ef008626a42788b7d254e22245bd410d83de26a42788a9b06c64a9c0f789a909e22dec51885bf13b62df44668b3503760432466c1ef135213c45bd89db16fa1804021928b16fe152c4664a3183de26a427885310a6e2df45bd89db9352010c444c60119d10d8e0f789a909e2056451c8b790a4e0d8c36096bd033d0d8e0f789a909e22a6c0f789a909e22de4021836316f614b44f28b7c86c74a2c0f789a909e21b04b5e804316f22dfcb5c874506c6026c3b583bd06e50d8e20084a52d463c0a0acc1ef008626a4278860711122dec0ac8a9b0b7e42b43178b790a6a52445be415983de26a427881c311122dec518853502b22de436096bd0a320d8a0acc1ef025a26a427889db166a010c3cf96710dfe0562518c1ef00861e7c4d484f113b62cd45be870902b1276e0f789a909e2181c021959b215a2df44f28b78911307bc30389a909e214ec4448b352b3642b45be8b790d825af44ed488983de010c4d484f12a0a483454d4363872e402a021c1ef00860d8c4d484f117065af43608889262207bc5bc8b7b0a322dfc20087b706ea28c43a290411db614d45be488983de26a4278836316f2010c5bd8b83111228e45378b7f06ea286c3a286e32625) (ReplayFast.packedGroup 6 0x4441128274866f016c1448a3a85ab04c401282890eaa09043198e551f3109d651e83371e2104c601282890cfe048c17895730986103c03b82750262016a13ac0250cfe048cab9840f02460bb419e870104e90096144867f0246009403b8803083e130c00b82f105da04c402d833d04eb010c36080588263149c68d83410a4e247a063c33d0085014e1ad82b5143d0096144867f018e130c23797512be24e0401287d3024655cc5258a51088a199c13582750f660b5409f816b0262014c32e42d5824655cc5288a4b04d60f0c17b8a1f116a20d419d88290f0a55144ef427594a2292c222812313120ad413a83490f0a0cea13ac2b504d65514413882f11aa1f74ba483c702d60b5454882772f3d031e13a81770efe251406385e50bd609d426581770efe205400b40c78cfe09d40bb877f08260a240638248868305240a0866a85630cf409141358046255487640c782460a141a0828104e208940bb878512fa0ac449f82030e860d7c063801106fe1af409a89548563048c24282b106fd121609180c78046031c19e83c39476016a158c2ff12a909d6144867f02461ee425495732be24e043f98a2302ee1e143908a5121c60a3c1c14123878609d40918289808e133c33f842710e6042c06080c509520e9c4cc41e9890a01da091c27507861c741b28681008a08940bb878b0562048c2ae896b1316259c2f880c1110a132444483f10512114403b83f90abe479c4b786bc82471e2c0f4812302fa1324436810b0efe269c366471d84ea0f0c42088a48a0f23f441c85070d8f29dc2788b288d7b1e1449b42758d7a0f0c05e804504ea1c1235ec27501e6016a1e9c94b13510ace1d386bc84eb253407383690e3a09d4185817c84eb1dec1e14243929a1a5c15e82b30d9e0f4a073c6c7129a039c1e1817704ea0964121830507cd1b1e1e1871f0fc214e436380bc8fc3042c061877b83920a24612471f8786011405e46c78aea253438f877b10111af6306879a8d1b2534185871c87870f0c15f466d8d5e010a1e1c3c3140d19863c58176898f368c50743c382ea032440942e58c1a1e443cd42b180b60ca42ba4237829a18ca115c97102e21ef42528d53129a021415882f32152009411580590e6a27f443e89e12a3619b441a8829046d0ac652482e5056d0416082824313160b6402282b1222a0f9a158c4c90f1653b43bf933884571c6c46988011c922422082c243056225c402282cf05be2534263870d0d7a08ac34686c70cc202e405f8f2d07860412263c243056225c416f893b12990ac602d832905610f0e25283c28563596425284c50785090e0b8816504ea0a6414e87e115720dac121836d056214ec26384c9157b1efc55dc7730f350ac61b28327008a1b3c08580c1157625343c589670c7a0ac44b1912695770acc6ea4ab982e215d23f0c2cf05be253449d870d0d7a08ac3f080b892771ca445340e781ce24ea492c55d114e114c4b5465389de249438645538ca6154c34b8a9f829e144a2a9c1530aa5194e2778d1b02a2194a3d7c36d0f5d29566a18dc7028238b2527c17b0eae016a517c30705c505d60ba8a2e87670ecc1818a2f9d62016a472c68d04be51c2268c4d111491c7646c872b0e39236634b871f11c91c7638e88d884eb010c513857504ea3f5c48e910910e109d65138575129a09d42ae816f0e560fc2514c0b507e509d651385750086099c13682610fa6229c13a8584944f05b42ae8043144e25340b883f10e3a202417983e70671289e7eb87d304d6097445391090b0928760dd86cc934302d41d541f783ee163c12e845c924b114c4c64065837e03d40b7803b089214fc0468065042657e4532491d8fa609a445346cd837e1b3248cd0c70a2d1d263a48a910e0228040b8816d090601dc48c891d08a23c0a48ec749152228040b88f0a92331d245488a0102da34723a4c2d914011c3e95380770d5a229a338c77f0c0e42b433880170a762e4c4094671a15a01dc3568617095259e4528870f102a0bbc44f86c5199d194670981411b1d18c60e480cf0efe17ca2cbc23b072d14163b58650885b0b6c26b43bf886e01da099c3970cbd016e1df81330e92287402d8a2f123a4b041ba8a1b0f6e20742cb912d09c619c452743bf89e24504099842d2ace0efa216c133075e0dd43a2850481371d7c371809a826704cc3a484f1145226845134133885a295450e8133119222fc86092c1153d10b62788a2702665afc54f413380b613c44928a27026618c4569842c8c63016c27889190b5a5c8c46188ab2426010c1e48630924b016c2788a2712320efc2d783af003a24941e48ad3006a10b4b364ab78b7a01da55ac3750e8a5a52316c62d00ed24064808a890a52293a559ca7909e22b8a53fca7f09e229ba22cca9508b22ac659584f114f92abe2de847e955307240b681a88803282c51c8a95135a06642009702954f20c4b4e81a700452a965058a39244a2a5250bd5d11e5e10045378199144907be0f78a1687cb07bc1f2478f83de1e3a4a4c1ef129120fe0f7883e87d307bc1f4494b83de252a4e8c1ef13a1273e0f789ce94af07bc52b49b183de26c24dbc1ef136d016e0f7805a8e9307bc3a448cf83de233a492c1ef12490fce0f783f2915f07bc457490183de240247ec1ef11f90c8e0f7832292eb07bc4ba483983de20e23fdc1ef0ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x181c30685df02c6596443441638a02141c07393ad2652058c1fa40e780ee148c28c88388057039c069824310d200ac16a8325804205cc1418a9085ab039c12180d3057d090e01580e701a6181c30685df0f1600841218681058b0ea47734243941e0cec0b9835a80570b1407380d30056297c52180210e620bcc2e140e78c1a039cb2c82d50c1a039cb2c878b004205b40b7824285ab00840b788f0858b1e2c478412182da0082073c60b0c1a0c940738a911b36364c3c5886927020a0c14282c481cf0c9419080e70c0e182c30685f50bbe04845878a2514624fb437588c1118a222c91684b718421ccc24680770dfe4ebc5434121864a0c8416a86070c16183442286eb043a0c94190860b0c1a17d42d1849302421e2c3c381911af64e044344325864a1834305860701ce0d044a6412182ba4fb409088dd11820fcc2eb888b14e10d0642286eb14ce0fcc512821d03d655e2192c60d0f16131c1e640e78c1a039c02d9659064a144c30680e72cb2181c2ef8a9106821e2c6fe854306921b7419d43418c1a039cb2c86070bbe0d0452181a906b7150c1a4c2f105e657b21a0c0e7064f2a44184c28300410b16303860d0bc2177c2a1901f0f7e1c5caf685892e69039e31980e702e20fc215ec2811fad039e3198327058a183418482bd039222b407343098c1a1b3c1f342d59b2e0b163c58492858706444f442b585fe15d2158d07f00ed0a2e29880768513471c1e842798d8a3bea0a4c2a9029109de111844114d605a4149828b08f64d4c17581c90db60c1c1858629034206e40f0939f0b7e27d4132c7bf0d8a3bfa12ec9f50f7e1fc2117cdad1ade07e46ce422b8b8201da0fbc43f2c6d05ae215889c82bf0a1c7eb414f926a260416841498caa196432681c9114a014209ac5210a2a2c7a091c1c9017a0aa2082c29f0dbe010a072c4f114e90196175816f01ca046417580bd01fe52c422080650209046646c8f0c81cb0bac05e816f0392030c07d844101ca0fc4082c2eb017a03fc05a40e58a7e0c2205ac0b50f1d031e2d685a71659015618080e480a7165c14e40259fb6114c7ef4021818e0154091805300420094819888902e22a441388259020a39da063c021024600940299033111205c43694055804a048c01080532066222402a868109921ee202ac12305e60f9a029c05302460bb402a405380420094029822b1111014e0918053010f2a44147865e80ab008402980172cb1014e01082890245008601081110c6615740298021010e11740a0805b0246015406386e306420a84161884711c21b5419e82ed0086016416a87de818f0154319855d00a60084043845d016e00943fc8cf70246188c22884ab05e605dc3ff878502321bb43f6866f2239021e09a80430562021c02986330aba1f4402d4087810e014c319855d004a048c063805b15220d040a080e3051e09dc2c791730981031e063813580aa021c36a80530c661574012802119ee048c12c825d045e2a4417682f3126201640fb892910021f7c05b84a5026a052434741358a725b4a043c63300425b6a029c6330aba0094010812305e20bdc043816b00b62a44071814f056a014c09a899a829f038c3fc8a11026b45cc51f828f14c1021e010805502460bc4319855d004a2224511814f00b60cf400b878880ab00844344049867a1b02010c279004a048c01089cb010e0154444828500921ecc0af836d06ae27643c4876f094a23da043c1230042581454840558a02048c190822d04f21b8c01082c5108e23842ae8135143e015401289cb005a04fc0b5840706b628042298265010e1f5c46a951f0e65008613c978904f2048c2ae813506920dfc1428789024600942ae813504f20d241bf899506ca0a14548868113160fe46b48673072e00821bfc025024622241bf8a9105021604377805b01c645cc4d9437f827e05ac4e384c118c6163a1a4c55d026a0d241bf858502820e6c453437f804a24921a4c55d0282016c13c834906b7048c142841d0f110d262ae81412172016a16ac5010a72236c03b42798aba04d40128279024625341f3892505aa272c494894f068204fc1cd42d585aa04fc1a488a718c616121a4ca011c92287a16ac2f305aa219438d8a0085ab0bc402d82d5028239242c7434180b6050417889c6818f031c09142d580b6050417884c084f3048c1428a91004a09e415bc2850d820e1429e85bd21fd09e61f38123050a0bbc33d822502ee07be6b487bf2c8a12b209ac12305da04d41f3414988a21fac08c4135824609c43408249000e009409a812304e21a04124800703de2a440218539029201da0f7c4a904ad05263588279114d04d6a9b8888804b04d43198025026a048c16a805b05e228ea012c025129a0ae460d4135826a048c16a8349098a011c01290a900b60adc52381490e0a254209ac2d503de254c0f781770692131402384cd06ca1a1c09183c52066262c11282d506820ff409187bf0efa1d3c4c9882320b627d417d813483df200c0f78755068107be09182d503de111a1a4c2d52cb10d06012833685ab048c14482d4866f1e5402686871eee2af216ac12304ea00944344289867a289a098c6ad14a1009614481310222048c0128275867a1c02012c12302620094144866105aa1dcc19b82ff05f61ec43da87850b12462c3b9812305fe0bec3d887b700b6) (ReplayFast.packedGroup 6 0x57c1b2898b012e0ca47df40e79a262a7c31b4087810a5962012c48300ee021c07380251a8d039e22784551a89021e241808700ed02661818970810f3f7c6a484511fb9021604383e7010e021404c80050d9e02f204cc021010e001405e808501fa03dc0b788e9014a0f9c0158791074a11a2043c085010e03dc4098087010a1bd407b80210132005c7eb836502be158c0bb85570f0a25f44b34087810a00840b7803b0216082c07386811fae0294002873102be542c1b2808701820314436887510ae026401586850efe1e1482d89990b225c6436689631341039e002802b188a1ae482d877f055d026600f8872810b001415f800506ca262c0428a06810f02844544085810a1a0400281ff00562054409814f0efe002400c82c50941021600282ba8093194468c404589865d42002c099008a01240428005002e1ef452340058132021c192819f000a1442042c049008a0512002c049008a039c5488005050a005cb2c81a8800b0114024885b020e039c5488049008a1ef404284a5002e0a0c13880051419041e0738a910092011404c802b14be291c19d89b91166596487a898b050609c43438365097e416c060842f0eee1dcc49f83ed01c71efc478404980923dac0104049813201246a983f080930444022c0e715220114773828d00410116083812101ce011409880491aa608a417782cd0c2e016c17882ed05e600ac3bf889f02722a6c4d880e30c7e3e7209ccc0d063d04c608380870e1d0486083808700920484387957282430bbc0838617010e039c548804905e20bb41798099005619fc0cf86ad00ee16f414886350efe0c7a083c09907e2039c17780490daa0bcc11480450a861bd40558240810f021c073c09907e205cc010404980920c9c02482ef05e60cf4021870101ce041c2e18229005619ec12480090f2207bc3cc410781321abc0cf8731056d039e192804990d2030c1568020808b039c098833d0086048404c816d02e2011408382ed0486012408f4107824201140988171067a010c0838099148e12a40ce916500ee1ac410140e782620cf408380e7028a12a40ce916502620cf402180e7028a041c0ce80770d62048409c8a50833b04b429982d4827300fc010413182422a4404c8107026204e404f80208273151c1f8413195220484005800d001204c404388a682631a9c22585108243041c04c80e702420674b2c8139020e039c090819d2cb201dc25482752cf204c213ac121020e039c193819d80ee026419e80430d620674254916504061f9c52842039aa6067a0cec099028a034c0b88a470d821d220a2c0990273297c19281a88243039c0838099024204b429995dd05aa042c52f412181ce041cb2c8111020e04843c69659152210dc07386190056262c34082810f72067436895b7027604e44bc878512d9048608396591522039c18481a881cf1bf417882ef05da0bcc0838619005613fc2c6843700ee039cab98675063e1dfca2540e7820e039c3de8869064a039a083c61900561264b1d81210a5a14bc0a282f305da0bbc17884ff0b32163421e8203215209d415e9179020e0cda15ec01f0dea0e9c18f4275803e21a437a8a05085d080e296802b00121e4487787b5140a1efc3cc414582420c9400b4121893200ac073801702420cf4380833e824312640738327002d02660a280770132149c02d40e785e60bc427d40998132051403b85190a1a039c066959b145103364168a8c81330264066820305e609d40908959146509d62808099073a080c17281450056041c26b83fb1179080e06685010132051403b80170f260514280810712320cda066c145009102660a2804901321dfc0bb409981321e1406685ef288e04840a2850106ba041c532801705e64c7a066c0cd131643ba066c14501321e14a238a64813300ac3cb80cd00420514280816d1ed6080c53280992df219c2101c6190a9232ba066c6f5028a14042f780cd02da3dac1ae801700820bcc212931f218e2992066c5ef028a01dc28080cd002e0bcc19e931f05da010c53286b11fee54141cb40cd819a17bc37a81450a0200ac10182bd078a25f426a83d91282469453242038bde140413a835c819b17bc2f285eb0056140482d80cd06ba09d400b4145828a0d2419e80430d5e0c541018d69114d0c5619e870100423dac1ed420386920cf40218145003e1404015801705e60bb41bf8203073a0c54172816d21c2127469d437f828a005c1a48501005619341bf8a0313890dfe1a48145067a010c35788a7081e53c4010435b85e6556a1a4c1452c764a9c46742918b061634148434193ea1efa16ac4370056420427c87b911421c5c2f6867f0cfa2abc52b424385e20bcc8404145828a058c280802b0b7a18ba09ac5150a4204d42788a8c828b051401590ac828b141c2808145265242042f782fd042e02d20a2c12d0a0d00ae2ef860d0c0e00ac0a285072b56039a0a2c2430c1618340a2802b0c0e016c16a80772cb214049c082bf06772a44141828509050b56292851b1071090e30681450c0e177c01586810a021ee428393ad01cd058e02d89010a4213c44c28838828b051405e814500561404303860d0f16283c157965911724c74283414580561404303860d0bbe058c3c581450a0e039c9d693290f7222840b38a2b0905051602d965906760bc40a241638056)) (q (ReplayFast.packedGroup 6 0x5fc02d417b82f6016a0bec17d00b50a7614e805a85230a4402d40a5814a016a046c08d00b50f0e451805a81ff03fc02d43398672016a1cec53b00b50e6e297805a868714d402d416582ca016a0b4c16900b505be0b7805a825b04b402d41298252016a0b3c34300b5022e045805a82c3058402d4125824a016a093c12700b504ae095805a823b047402d40f581ea016a07dc0fb00b50226044805a812b025402d416382ce016a05ac0b502c5074e0eb81d2870b18544cb42b98b26335201ac005006903c615c80f086ff18541f5437b800a19221b4c2ed07650d7e2688a0685670c54159435d800a26921adc5f925990d2632c88ea867f00142e9433d862a15a219dc00511190cde002892e865300143ce4327800a0f8a028c00500a10c9638a915e8647001437d4075844a01d218fc0050de10c5600286f28613001437b40ad888a02b2174c445083d0b96222842485ab111421042d3888a1b0203bc48700ed0b1623f8076857f120403b42bd882e01da15dc52b00ed0ade2378076855f11c403b42ad881e01da155c41300ed0a7629c8076852314cc03b428d88e601da143c46700ed0a162318076814b029403b409f813e01da141c6b500ed0a0620c807684f31adc03b427588d601da139c47d00ed09c623c8076849311dc03b424388f601da108c46d00ed023604680768123024403b409d813a01da105c5b900ed080e21d807683df10e403b40e581ca26a20e8ca7b09e22a020cfc8ed147106764e984f112f5061649e84f1126505e6174898682e708444ea417193ae13c44bf416d8ff6282a0afc0050af5055600285c8801f1104007414f8526590202ac22700a9051621e966a8287138c002859514a504e600285cc826f01dc856805a826313c453383f2824301dc29e805a813710ac35685b1112e4d9444d88ab0ed6026a088c00502a90286050805a82170654833971b2b1d038e07192e300ed041e3a2837481fb06d427883750e8a4a0489340f78312008a071c4f12b1e4dd40c888ef14e503663a280d1800a18343798aba8197203402140a38a6e01da049c59d0b360d6a01cca550072051c0a68d76807333d40a18d02805700ac00280390b2d02161b4894c8057429c9c0804d0d0e3ddcaf280932006021486a85b91316005400280a30f360b7c058800504760d94112856100ce00ac1ca40a38146024c80180f68147001411d90d50126400c1ef8a4120ae4eb4283900e81270014049823b0ade010a049d0a7044a1a1c0268f7721aa021400a809307fa028c3cd83a70d420a7469a80428147089400286f105be0e443df853d05a6016a049c015009a4e0486a86871eee0214af280930efe2a4c05180050b720894878835f0c4902c62b580a782f2016a051d381009a1a1c7bb95e5044a435423190e5030a028c033802b0045028e00282df010a00540ba40978d3e34d2049c2250b721e6c3b983a721e21efc002853d0476010c4e889a2810b001416382d905b64e0486a804d0d0e3ddc112801500ca429c51a87950f3644842f68773074e02148018096810b010c52d82f701a2541a032c005044500ae20a80cb0f2e2a4c6164015802a00ac01cd28b270100ae00a804100561a0c94590d8805700549459203005617742f4879a8057005401c80412516436432386430842480c1b288490056286c3ae403983aa07441c1402b802a01049458421014e028c23a809104e63fd4021836502c659949bf4015802a00ac02080050072108c96792d30c9602140498aa90686231c04580c30a160192049c2230ec9021602084230c8a4b4c83a80b1155227140328a13218d00e600a802b0082001404290d900721d4c043c37b1b920e0a042c01500560e943aa877509ca00540158041000a00e61cb80a5051a1d9200acff50082001437886f724065c7c7bb85b908e2119c47791210eaa00e41ac8087002a0e5c049828d04f60e5404286250d4a18bc0b1871301c502161c880d90796021413c40d986ca0014153811b06320fdc34d83a718d1005600a80d9051a4b42043c0a5072d00e6901971f08e2010400286f71eee00ac7fa8038810b18bc0b140398b721d543bc88ef0072021c052808d00860e5435795dd2016141c5368084810f04dc863816280731d54232402b8082001434393812a123ddc01c808700b60b7c16d802a810f43549c080410d0e3ddc7fa80a50f5e010c35786ee807343549c08225000a021c01c80fd011a448422440fda1aa03f49c08087007216e402086871eee05dc3be836518d103f602086871eee54243ca879b01ef1dcc04bc9190f7d021e86a8467270201043438f772a123fd414190a70f2a1e6c3d785ed0ee6010c042805b2c2e13e435781352015021685687be807343549c080410d0e3ddc112800506aa00e404690a72bca0a9c1ca403980821a1c7bb95092702001402d802b8f5e08ecb0b87c4800b001404382bf0056030c0108085117500ae04380051272025c010808500562a4c01c877309c100e604380050392025c01080850f7e03dc143836d06ae1c04191836b14c644044c680390ab606048b4874a81ef021c6124097800a021c015809710d61afa04bc087000a24aa043c08500b6001404380970daa0aac064873f012e1b5415586fd00561dfc1b28a08812f00145038087804202143318021010a016c0028087002e) (q (ReplayFast.packedGroup 6 0x9e2788021115e015c3b98ad3079200ec01389cd03220664539860b006a017c1d2918b0ae618f410580152a56016a02bc05709e2008445788cd0eda070c1f283970545017e27887450eaa44d4539405789e2008445788cd239624348cf9443004222bc278803b025206fc0028027139a0e840ba80fb01fe03d402e853f0046093c0fb952a8077009c2788021115e00bc021803b119a472c486919f01c500ee00289cd15aa2b4c53b851507e20f1c18a823c804f0014013402d8a0e0fc2010c0050042009e11181c302650086278802100e6073c53981b303d600bc2ba8043004e02942d9802d0f56071ca06880b0c0242bc54480ff067a0e6c18a850114ee2534394926e805b00bc2788575004e0ccc426882b0086065c118823b0fa5009e0e1857509e2008403981cf14e606cc0f5802707e206840a5815100be0824319881d007652c4896813f0c1207ec10582ad26c1009e017804309e2008403981cf004e18cc0708a89047600bc3e986e7081a25aa013c501038613c4010807302ee07ac06981a314ee015c01d84f10c022a2415d813f0f7e1c5cb5d4021836607ac27880210aba076c02182230aea009c061807f028e03cc51b814d04123cb440e912d26be08040fd8a730bea0644105856c804f0084278855d03b6010c11181b3004e016c11b80ff0c022a22013c55d036613c401081db004e01ec02182230aea0ccc42587e303d6140401680d301fe2a2430080578402204486083bb289100b6010863302ea043c096820914ee208421588991a7e13ac24a80ec804f00842788043044615d4199884d0fb615740f581e11512180411b8501052229dc246802d0c665d24013820900ae5782016c5010c02034c0b2820103e6205c8dd888f005a423211bc1eb00b6206c0be41e1853a0ff20edc02f00fa0ce20d0c4f10342148454441a1838618ec2808757007613c40d0851514ed068621d849912b604fa0b7c5250d8d054e0f78076829f001416840c38aea08dc2ae40af87e2030c057815300b5046619c812d02f5039e0b380428177072426782e2806f010c017c575005e00dc1308584805f00bc05d81c90aba0c3c12c90572c82032608c87c11d8e1cac78e40bb861e096416980bb01921574187832f02de0964acc81a101cd032612c80bb0aba00ec1878675189a312c75c814f1d82032413986bb0d2a50cc0d0909103aa02a20d0c3c3072d032605d830f0cea157412c802f006e149c90c8161199502ee2ba830f04b20cbc05d9599065e0324073d7471dc503262ae802f006e05a418c40bb861e157401782e304b20d7c16983c30b2d00be01780bb0ab9030e6768d1320ca016a05dc0370b0a09842ba40af81ce016a017c02f006e21c2030c0c32a4100be017865e807f06840dc81e0805f0c3c398803f04b21c441b5802f03b6018413a8243149e017c3e380c911a2165c0c783c30bde43a409e4061807e02ec0ea8061015d076e39881db0b2d02ee1b2867b2866486201bc30f191209c401b830304ce02ea01bc271061e09640ba87110cbe0d5c01b42718aea0c3c13881c904b24422138c30f0d320964181827102ea293c224824284e30cbc1878227000a03ec1d486790cee0cb4180862905ae096418186990d4e31fc1d0850105a609c409096cd0f7e1dcc3cd927f0bea263c2d387671e4a23cc9f489da87530964a9a830e874324140be430f8aea2474131c65f04b2099c131830f1fae1a041d0835f06060ea40ba43a184b20b4401b430f84c6099c4ab830f060a0a92131c2630ae9099e1ab865e84c7161413188a681770c341524037854a0c340f982a5061e0d7c2ba844b0aba05d40a3826d04ce05f401b8ead1ce60e8475240378176197c45388090fa61b2434c80370cf60dac1b68843243221bc4fc444b9912229c187872310110e8634c867b06d60e841cb9219076d1126175867524310f3600d800d044a08a43c683cd03510b16162801500ed1116051862c887b2adc051862e887712641f14439956e2eb221bc00501fe0cda217cab702422eb2212d05b2a41108e0a4823b2c8910861c880548217207c455919f0215107e45592b0883b01040258830883342442cf80ad050d105e1ce92e8882704a40ba440f825203ec0ba43fd81fe016a1fdc39d15410fe60448095037604a436643f5823a1b321f6c68305c90f3e101859e876f08ac1e181de867f0cfc1db433583760cd21dbc1bb0252084a19ac3c9025208620e6c7450a8a4cb4128968a822f001419c40a7877e13f202ec53f0046080c9c6401d87da00142d781b5075e007419c805d297217e428e833520ba0cb4039804304760fd202ec3af0b5e240c07f80fb0c1e06d41f98969014e0cb456a8a9523963b54253890d12221714429917d10ee0e2c5ba805c814f16bc30f83b7066a2a545698506803b16bc1d783ed036a00741e781cd06420cb48cf88c3233a2dd42808043014a016a00ec3ed000a01cc19c8117075e0ce42d7801d065a010c11d82eb062a0fd4a5c919d07e6140409480a687eb22fc461884f11564b0c97992ae822f045c280805a87db14a419883af06690fae03b95c1057d0f9e03981e887c70efc27c413f827e586a056c13f01590f7e09f904a87b704fc87e43d9827e558a054c13f01510f3609f8fd2878f04fc2a1413d827e04f21e2c13f23dd05fe09f8a9080b7) (ReplayFast.packedGroup 6 0x2a3a048c5b70c065c84490833902420e748218491081d021e003812880ff001c002800f218e181c79b8cc32dae18bc3c285870b1604a40df8213067204bc2f7817d02f613e407d82df2862008c043808b072d01e631785df025613e42cd894680af04a40bd4007800a015c003800f00f22adc03f80d9012229fc10e8be31529024603f800f23aa01e406c8521001e02441ff892100fe0602048c0e1268a242c300800f09e207b49028817111e4bdc25980910139036603f800f2622060203fc057000e003c2ac807f14fe03f4003805700fe29fc90a8a94817b175c2ec8195100a201c3ea914f111623fc3d08aad096d01fe03f80e1001e02f40f6810713c502f603f80e10a4217fc2a5800f00f22adc02b84f103da4d7c4f18811102e1d14303914f111e48b405e809d02760a2c1df82c509fa13e435386ff247201ea05ec48d19ce141425b409da39629f203fc079000e01fc0cf86130bfe152c00791cb03da1db44858e9f110e0744048c48b02760ac203fc4f1000e24f41f7800e80f301fc03c8057000e13c435685b10302241c552407980f21d141ba800e80ff01e43a28057000e003c2db8603231656140d68055801e16dc3019043043e01541118043078a1ac48ef407980ae01e400380570f7613c43568a17030101e600785b70c061d54ba59585035a410c10f8f1880bf003c30284d311ce136202bc00f0c0a001c21e811100ae2d0c0cf4057801e181499a843c800f003c0038aa100ae017c11282290471017e02b800f0b7e1b2c01b4057801e001c30285bf135617bc00f86cb02fe015c20e8101062a136a02bc00f1356007c2f7862905de1bcc945801705b2083a003c1bb025e13c4003800d044a08a41e689bf003654840d483f70a420c8437180432516060435785a724cd001e0dd800f025e16fc02b801900be001c04e8aa680bf28b40dd812f0c52008c08d82f50122080c0384057801e16fc36580430b6200bc4d585e30bde5b5c1ef813b2dfe0bf427f84292162043202ad7210d0e02f40e482eb00770a9ca90401b80360034a9081fe804f0bc40d440218c5e0fc42938ab6803306ec097822b00325a740ef81a72a42046c0ba4019837604bc115809d0122548431486cd004628bc468803e801f13c402f80050042009c2ff85a7001e1b8c18a8a89003200ec45792c1077606dc40e881f1116426c45588532426010c1c9822304760fdc11080d3069630841c686690496203a01dc4f100be2734007831f00760c241c8831515121b8c01087730c36009c0dd83c915a617dc25689f514ee141c3c2878b0aaa464c1a886ff09ea123420881f50456015c2cf80230852055c336889a803313c402f89cd001e0c7c01d83090722009c01085a70ee600142a582cb054e24d43d689ed0f0a006445781bb0792086200cd2c10ed2207c21488ab2426010c1c98055190e441407b400f8076017c01081ed001e00643a78759232628d44f6834b00f222bc1dd854080f306ec92f4019800a003c1548027007613c402f89cd0042169c2a580190a8a00f40688a35048e2a2427283930086484c47988fb21821fdc96088af03760f24569821b14ee043c094832f2469006615486430e261d6c25683c9060222bc9608769103e10a445586a524261a9c021875f0726137a007c027007613c402f89cd0b4e001400786430c9a193c25683c9115e4b0440f88ab2426010c1118204801f00ec278805f139a07b4002800f0c8e1d3c3ac919305660d2c00c833904ce072200cc4f11512148400c89f50e2e01e200cc3ad07921504457400f804e008401d84f100be27343b9800500321d1427185452d1e127c4ce8a890a0e5ae40078079878e0fc2007c22b06720f0c00781c901f6147c1b682e68033006401d84f100be27343b9800501a228d403d8079067207241238993106501e601081c509e22a240f689cd004e17fc07080790322069c0fe881121824b0445781bb0ae101e62ac83d50702010c9c08bf90d5e0cbc3a487a28033009c01d84f100be273401085a70c3600149b7835329fe0064005818d00f22244021921311e643049608ad5115d01e6002854506c20d240a481a92a420ce202fc02720c622fc86088c12136017c278815d1292230c45585a30076001401085ff00fe038c9098043044608ec0a4822101b201e409840d9800a088c11d814901a203642a2939105060a5a071d3e5004d01e603c822b0cd2203c14f8a1504f212d41c880550322069ca9383f7281203d2065c2a90dc101fe01380210bfe0e4c065405f82ba4b040bc403b80be038c01d851d00fd038e306831500be009c3df87950e721d1434883ff09a6140403fc02720c622fc860815d00fe4b044d6407f804e17fc4f7407b8bbe17b43cd405f89e226443b6802107ca472c95e890b121a22bc89688591116426c45581bb03da009c2d38005004217fc278921300860e4c111823b04420d2c1d182a107ee005c0e480d315121b8c0fe8c21032208ac33481e2804f009c010c4f1004229348e183d2804f13c4013928b14e5015e0de83ce804f009c2dd8180807704c48ae8a94804f060430588c9118622ac460912d0b5a17ec9ac917680430084013802102ba451c460912d09e225249388180804f182c8a388c325ba082c36c402189e20084457805703da06d401391f90e8a0344533860110bd)))) (q (q (ReplayFast.packedGroup 6 0x1c00784f1135229bc04d802f14f6010c78f89b504760644039814907060de439e848e80ab00fc0438057000e003c2788055135229bc04d83e114f501561c98043001e00fc303928b0302016c02a828b2dad016e007803f156e46f202ac057001e04d42d386af065e1edc3b388f32182016c91780551529016e00384f114f24a4c53e405580ae0cbc4d780bc804f0154046802700b6017c06c839300861eec1ff8321001e0604357809d02b21edc0068a58813b169c2a58057026a003c303800709e257443b392670e8a23cc371914f0f361dac4a486c5013a0dc42768a8e81b3017c046805500b6005406c90a303b9017e02d8321010e13c402f8a6e81b34e041c194390c8e139202dc00f007e173a013c00f007e03640468055007e0efc007828b156e088c013805b00ee0a040708837014d038600782ff018b031427b4027a702480c07094b1004d03861df800f05162adc27c80c58bbe18ba046c00f007e021c04680c505160efc06c8a7f01c6038427c40e385fe13dc070c5df2dad03661df828b08760bfc64840c5811a00fc02b8007001e13c4062822302b2010c06c8a8d136e04d454789830e12066a06cc0a3066e025e16482d9002d023602a8321000e13c404689bd0446010c04b8a79017b001c278898700ae003c0ac89bb0b4e1abc78340978642017c007803f05162eba046c32100ae171c02a800f007e13c404d8a831386088c2d380430d5e0564b238a7c80bf00fc0438057000e003c27889a90b8e026c0e84055801e248401f808700ae001c00784f1055a4a2c4d48a7f218e142414581d0807f017c111800f007e2484007803f00ae02340d590c7035a017c11d86e700a9023601f974b001d017e02b8043010200fc02f81ab0119017e021803f001e16c4ab583ff00ae1f34320403f800e021c278803f1352025c02189bd00ae017c54596b90586336a02fc007007e13c4007898702b226ec04389a9012e010c4de8057062a25243b6805f08be29e204bc0570a4e13c4003803f137a16944c3800f04b202040ac89bb0b5229e404b8a8b062a14b457a93c31a360404056405f8bfe003c35685b10a5a1264910805f07fe06444f49086812f0a540c0403f817a1ab40438097007e0b4c76f40c5803e26fa01fc00f0b7e00fc30396d7248a015c30b8881068a088c062801f00350316111823b00460a9c1ae83f703920f7c06280c10efe0c942f9855500a102f6007808709e224f40ac8087257a067a04bc00f09e2025c49e8159033e5b2494940978726024602186b305a6229a043c057266a003c55b8091012e140404380bd00ae423c300800709e246fc2be89ba817b024402b908f0b6a03843008007001e13c42ec8607237e26ec9a684f30179025e0078ab7012d026e145852107e1021e0078ab709e2025c14589c3010d025e5d6800e8123003c2788091156e173c04b8a8d05162eb204bc057000e0244278800f0b9e2a2c0d981eb02164e3a048d33500ad02361e2855c80f703ec122405b956e0efc1f54057801e13c402b834300f6270c02d808782b2001c2788a79241a2ac202dc00f00ae0d0c00384f100f629e402d860102421ab42d88a7b2ace4a2c55881810782021c2ea921c810f152c1c2407b801e181c278807b010e559c3db8375127a050a043c07b001e015c090842b00b6123435685b10a02001c278807f135a28e494581810a96139c43d81b723b101fe384809a80f7003c02b81210856016c35685b10a02001c97881810b6e1d54ba591bf2b0a06441ff949108ae26b444187d524b5016e007805702421ab41ce834309e22a34215805b0302152c03f807b14fd01fe00784f12ace036203dc00709e22a2c30a89dc80b7001c2788a8b001e16dc94591bf14fe079c547405780ae003c86384f1000a181c79b83392dae04dc31781810d5a168403d811902f6016c087807308b216a45468a7b033250b203dc00f0c0e18bc2d08587026e1ab486381811e6e5b5c02b87bb000e13c40698401142e1d1403f807302c216a4043879b00f61dac27c8a79151a29ec3a0837e810f034c00384f10dc646e447a912d111630845458a7f03d64d7a03fc057001e181c09b96d719861ab427890c703021eec003862f142e1d1400280fb01ea160c19c861702fa04b4092807f063e1dfc16f84a312461054605838080ff003c30396d70d5a13c486381810f76285c3a2800508821e6c51a802300fe08ec123818f00860b4c1d380970f9101fe00786072dae330c35684f1218e1eec50b8745146a18bc2c186170d1a18c202bc00f218e001418a843701fe0ce428b82ea800f001c03f80870122001402b80fb01170ce40948441037e05f401183f9011a022c16983971e4d015e0038087000a0ce402b4091800a047407a833902f5021e03f8007000a0ce404380f51259021e007800700fe00141ce812106860ce4220808715aa04a427887e901c617c42f1800700fe04a430083a501da0602043c33901f629ac209407f801e001c03f839d000a021c04887bb0302181c076c00f02421ab41ce84f101da162c2df862b042617c41cc8a1681db003c002833902421ab41a1839d09e246fca1880ed01e603dc53e92f1147103de0f684f10c2615f43b6809d0dae29ea079c4f114fe329454740ed801e0d0c090839d09e20fe441881911f26038e54680d993ca) (q (ReplayFast.packedGroup 6 0x9440a583911229006e33f86790f910036006802b0036024415b82af04b20e5c20d400d801a024401c812109120182006c0570aa2011400680910aaa0adc157802b00a2317435780430446206202bc01b012200e409082b7055e00ac02b867f012200e4090828b0146185c15b82af0056088c40c94ab029225c41d3860700b1015e02186af072e0414a4f80df05ba0bdc6ee81411c6d012645380571299006e01c801b0086024409080a3056e0a141578211005601a4ab391bd00fa077cba580490d061e143a7961521b201840d4800d0552024c01e4049807200ac0488211055e0adc051801b008601a4ab382850d5e01f40ef974b1062181c090832f0a0201d41c08099017a0da40c781a905ea0bdc371804924ce05b41da85a7075502f60158091055e0adc00d80ce813306e402380ef0a3d01f632f86170d16428cb069667287101a635789fe803700e404881210516028c30b82b7055e00ac1118819029225c400d80610cfe00f430383a70aaa01660c780472a420304251403981220adc157802b00fa04e404c802b027201f4154806901220adc1578059053200e405e867f00c102f61148420807301f404882af056e00ac09c805905320c04034806107ca0b5c01c407d80d2024415b82af005602f403e83c70c321c5402c822329560724171818d0cfe011c2a88f77030d016602c8042831b072421382e280fb04e401580bd00d2024414282e3008e01f4a90908b078d01f6015807c830f0e9c212413980b2122203ecf2d05c5016604882b7055e00ac03e8058817b130c26281a880fb01a40488227030e0bdc17c82f500fa0a1410b86290bde0aac27f83c680fb061c0158091055e0adc03482f505f204e405e8195031a01f468e41959a1a01f603e80e50222370407e418d84d6157205ed3a10179061e0158091055e0adc24b4139812200ac01782af056e016417682f5054a0d6420d40bd8682594a034c0bd01220abc15b802b00d2033e02c8042817b0ce40348043005609c2034c091053a0adc157802b02ce0a640348683017a1d5486c406981220abc01582b702ce0a6403480bd808e063a034c02b01220abc15b8167053252ac05e817501ea245c01580690702059c04882af056e0d9414c94ab0422155c1a8818b2226052401e867f031902f6796818e80d3024415782b70056059c14c804b017a3cb403482e305d6040c0d28044817b0244157802b056e059c14f8359004e0a64a558291053a05d407a80cf02ee012c1b287bf017a1dcc09c8c2d1e76065209cc18712de008c1298138832b17cc3c5818d831a07220c7c3b305c50246356818f01224ba4453418f8082063c0ca8338831f0104023818f00561b9c0ba83db025a54aa030c02b0dce01820c7c02b03321b9c00a819b00c20bac0e480fb082e063a0cdc02b03321b9c33f904305d2012cba541998a020ffc19c822300861ac404080ad215e23ec92341978eaa0fb20cac6ad0446010c16991de80c30bac0e4804700c1063e4b8818d860a255a0bfc30512e105f616987348123024401582230dcd020e1418152809f176c027872d0e4a21f202bc71b1011013648280fe807f50cca3d402b805600fc2cb804d0b9e08ec169823b00ad0136026833900e708ec01b401180220fd2026c083058e00fc11d8073009a05f417d823b072e218a0bec2670549020e11d8073009a030a039c2d9006d013611d803f078a0ab42268073045a010c017832102f900fe01f804d07860ab4041823b008601cc1168007065e05f6357826f107a1d9a056c45b0af21182026c687009a4a2c1724083807e1a1c026808704760fec2e782e5015a05f40de91dc807f1834343804d010e08ec01f83fb00860cbc0c68083031e028c0a980770406166411d80430d5e05fc12b819482ff08940bf85ab007a126c26c82d90e1906561128a151a6a195c01182db21a1063e0218687009a021c0c7418d847600fc02183fb0c1a1a1c0268087131608940c682df05b213140ca81970d0e08946b484350191065e2f8815300ee1f241a383bf0571065629389f2831b08ec01f804307f61a1c0268087031a063e172808102fa037a0c6c3fb01461f2c16d8552807f00fc1b6837703b9060617d835482ff0db483b417d86da0dac8c640c78a52145436340a9806604ca031c0630151001e00380c682f3001ca9e416f800e29a2074c00701d103c600380f082db001c1f44165800e273a0b0c00713910576003894282af001c0b64151800e2a8a0a6c007202d03ae00380ea8297001c54e4147800e12ba0a1c0072dd504ce00390e68263001c4af4001800e000208ec007150d04660038b268223001c542410d800e28c2085c007165d04260038a2481fb001c50c40f7800e282a079c007166103b6003897681c7001c4b040e1800e257206cc00712e5034600389ea817b464c3df409d956e16dc172409b87e2143c0b74097800a025a046c2a9072227b2043c22b0b760b9202fc4430b3d016e0038a0b08be2a1a02bc0430d661bba01fc315001f03443df8794800f0014007803f0b9e001a013c3930cd206c2003c0070086009c01740558d7601da003c00700aa015c013801b001e00fc334823b020a09e4334880f0d322adc50a8617062622041a281090186079401183eb0182108c145803d0eea181c251400780aa009c01f808700ae) (ReplayFast.packedGroup 6 0x132422084bb047608e40a480350c860514183813b011a099201ac017099215140074017800a005c37c800d205200d433b8322806b001400b86f9006a0bac0d482f3009100d600b8005001a1be411f80430cf6098c16384a512d618cc4a68367006603c200bc03b000a0034016801f062a0ca419d9029124e179c1b2874f21de0d2401e87bf095a0f641bd84e3006a07bc01f822305ea0bbc35280172c820db44f3403f85d6255c0ba823b2c8100d618a801f006a0dec4f68180807700fc01d8005005a088c061403f8146010c358802d010205f401dc315014600ecb2081c1008500ee00283628073046c02e402d800a0c5407f833900e60baa015c02b0859004e55b82be801710fc09384f8800f00b4003800b0672088c00985cf021e0ffc021852702b61fd404086b110fe02b2003c02d000e003401c90c705a900e6016800b00260bc401c800704460ce4006802b0076010c09a803f023e52c40d490c72ea100fe86395c0807700b455b800d077e0312016c00b0672003401685270a4214542948839073e1b1a016c00d0016004c17882fb007600b401c8223005600fc021402d801a19fc016403f93ea1d6c00b86bb002a047a01dc7bf001a23c2009c00d07e2004c0058339001a149c28a8529014e1b1a009c01300160ce4293800d014e00fa01cc00b04460ce400682f705ea004c29380a700725bfc021816f2d4e058201cc03900160bdc00683390026149c0538007044600ea01fc5270b9e04d201dc0630a4e003403780c700762adc33c8076807700340638527013a015201cc00b05ee003419c80130a4e029c17a8227000e088c19082550d4200e40318059156e00ea01cc0390376083201cc04302de4a940b0402d8cf2170a009c00d07e1001e00582230672003401580470082001c17b82ed035200b468d8013008500b629382ab014e04d2009c6390d5e39040a08df8800f0104023800b04460ce4190800d0056004c353802d008600e468d8081057a001c01f81a90dc61cdcbc088e2807f004c00582230cf200b435d869505de00ee1a081768073149c2908529055620e2016c00d0c0e004c005822305a60a34317401babb6055a009c00b04460ce4006802b0086010408f85270a4214a41558135077e01dc55b883880170034015800b0026006c0208045116d006e00680130f92002c015801b00721a8c0168b9d031d00b60068013005900e6006802b116e00b63e483150029006e00680130f92002c12c801b005605240168c6d116e39bc01c8397010e075401d8551064d00ee2cf8419050e5644821812d273500e600d839703ae037401e81ff1d222594a58402d801a004c3e4800b04b200b42cc972518fe2e74058402d80560034005801306ca006c0a48227007a155412c802d013a01b2016c5550f92006c12e8301031a0b8c3a68f770c7a159c036401380160964006801b05a654d4005802b0492096a005c00d003600ac0a4802d046602ac01c8043005600340168317063a013c026800b007e003416b80ae8017003400d802d0466010c027802b0016004c01d804705d61bcc174828d175900ee86c82e505060aca009c02b0482004c86c82e50c0a0a0c0af844480270034015804705d60c54174828d0f0a18d2005c04300560524006801b005a08cc02780130076002c02b90430095015e0cb82ac80970a0c1be403b809e00e4021802b0292003400d802d062e08cc18e804d00261594153804b0c2e41e401d8023008e2702025c31d04660c5c03381030cb6015c02f8124802700e4021802b001a00b418b8233063a013c02682a70026012c8808577051a0184033c047015d0186081865b01360492025c04b0206196c09290c700ae017e04d82ac80af040c09295210185004e015800d003600e4016831704660c74021804f009a0a9c00580570026410c1468f772315004e00986092316161ca369291015e04f407f405780260e52026c04104920a4c3e38197031100fe3df891a80771544033806b28660e4439d402d805a00e4006802b008600fc01d804d017603fc1838904809b00fc01d8047001a013418c8129017e5482026c2a700ae5484045403f809a00542a880410c3a003400d802b0176259415682a70a7e013c149805f007d013e006804e809b0104006801b29e2436418a87c8805b00e4006801b005600b40c68307009a0104a7890d90f92133c527404d80560634183800d12e200ec0268eb68077003401582eb00ae0b8a016c039001a00ac021803b005a02ec183804d016100b6015803b001a00b402b80c8805b0b8c18c80470059015e16b8307016100ee00a802b00760b8c15381ff05d6003400d8149009e015c79883cb0aa2186c3b984bc80af0a4c02f8609008215448c583cb0c360e44848802306f2062ca1988788077003400d802b029200ec05d84cf097e0c1c3e484fb0526015c02fc5650ace0e0a02bc2ad12ca01042a883cb01fe186c1c890910cae04fc0dc943300bd00ee020800d0036410ca5880a500760c6201cc00d0056011401c830101760054015800d008a015c01c40598d32054a02bc30d001a0e82022c04700820b8c18180b0807300e4006802b0086011402b82d70f9209f406a4057831a02ec18d802d817e548409690c700590116015800d05c60c0c058827b01a900e6113800d003600ac0a483ad0086))) (q (ReplayFast.packedGroup 6 0x4abc3fe8ab70d4e0f9a00dc01b0021005e00880170037043428e85af239e52fa00bc01700350086145862f0bbe0f8a00bc79f02961db46528373002d006609580190bde0d0cbac80788037004408e80490f3e05441de94c9279a043c0df802100220ef400d870b085253243b687a7121e48b44868853115606d40e18f7307e20034a0c91d7255e0e1c3a280430d4e0d2cac281e900b60f42010c12107e1006e00894c9156d00661a1812b1b0e01e200bc6a7009d00460178057002204a4008801b007606ec00b804700823bf42f78021007a006446188ab0056287404a802480570224012c5a3242655d4021822b279d008600d928b00750066023803d008a4fb431085010031006e00b801d008d005e02a8607026e1ab400a8aab00590046008802a802b286c1ba8f3717ea1b8c3a285010dfe4992008c011001e011c00b80150075005e30396d7026e559c1a1802d13ca00d200ac011008e02cc4128913076201048e4815900590046b5f802a801300240dd801080072b4c07b4001800a0054333802104d2000c00b872305ae0004432866b001a272c11a882711aa07e41828a1e802f02dc074400380421c8c00b801b02d2385c00b801b02d2008400a82690cce001416b8407006203a4001830511ca163a00dc0050042005413482d7029e0b2c3538058802f00041f8401580020fc40108723029e3a1c00b8015029e39fc1828021000a0b5c0a7801b1ce2018c6c1401b829e005c0b48e06802f00843918005029e0b2c0128017001a006c0ec401780421c8c0a78001002d00960108723029e00040128017802e3d9a012c0210e46001416b814f05961a9c0068025007e0c14693806119fa34b46778d2500c700cc26e813280c31a9c67b80611ade38746318e2080c346ec3eb87d911aa1f8c099822e807f1c8c7b18d311c4636c4019826d237622540994025800a053c165897106223a1a010c005029e0b2c34e80050596008416b8d888043001416586a7004200fc0128017000d00fe0108667029e001416586a7001a00fa02cc04306d20a6201fc49709de194c4c687ef01d10086333800502f200141658001017205a434b40018e5a000410a80050596008400a898c8043085400282d7029e0b2c39687210a02008400b8dcf1e8a352c0a6800309d1005e00282cb002d006e353817e80330f8c02540018e5a1c9c28086a707fe113c3d280190002006c2e5830b1c6603ac01f8dcc8037008435383ff0a02113c3d280db00321c84393816305e6390c0758e008003006422786650e421c9c000801b05920b1c7008daf05f236dc12f8f230a42039a00dc02100321c9c3968665089e00046e682cf1e8614042e586a707fe1e940528043060a0e3a00cc00505ae1cb41658665089e144c000c021095600cc20490cf0001003e02c804300c2015c00c800f06620cac43088ab2d2e1d141ba801a8033003c032860700421abc2df8005066256b4b6b806302e60034033810b2e82169c3a2876711f642bc91688d70031013e55b828b009d0196198800f039601a43578065008501a6198800f00d2010c0e58447051e229a034c3312bb60964030800f06562184455841f2d2e041c0cf40198d5e0cc439b86e3003228d44d54067ab0a1d143b040638d5e003c00295950eda2eb4486890f06e6487400688ab245a0a2c2d3969707121d14ac2811880c3018402186af114d0186007965f075a0b340a5405f8ee25c8a007c8f9001d0176105837d24fd016e04f81ae80b3001411183310ae9013e1df804e801f0cc401083af1532576c42e80f321824b044578ad30792003c3a8405791f2011c02ac3311f2a0154020802b059a1edc94283ad007616d455a40558662576c016400f801e0f1a027c00f058900660078018802b003c00a404d801e02d2025c00f0a0d01260078164808f003c41c4045801e55ea020c00f12d100fe00788b8807b003c10e403b801e29fa01ac00f019900be0078108805b003c54a402b801e0fca010c00f0a4214042948527026a042441c83310042177c14d82b507c5002e2f7800a803f10ac2d885d0802f0b5c18580b0801f0c540078017012e0cdc002802b03520bcc0034017862a003c042801f000a005c349802d08461512016c3150c1a007c007879b05820aca00bc00f062a0322007c00f008600bc04b8016801f003c01e803b002e13240518a1b007d003e01e803b000a08ec00b8097003e1324016833107b2048c01a8283004e003c0e680fc807b001411d8017012e08e400f84c9097614b409180350c86051401e808d0f7d00fe016833101ee1db402d403b807e005c04b84c9000a08ec091801f006a00ec023403f807e005c264852d0146286c08e86c301ed00fe00b84c9005a010401f8393009214b40518a1b008a0ebc76240498082011a01fc017012e1324002823b0246007c01f82970a8a1a240aa4047802e025c26480050476048c00f803512ae3b2c38987be8083005c04b84c9000a08ec091801f008200d401dc03b0505010635380170992001404b823b024608e41b2801f020203e4280802d0a5a028c50d924100820a4c13b827f063a0eb476280450b7e20fc04780230aae0624a198544808b067c36181d0808316c41d78ec51d7a0c04407819f245e074201fc005001900ee016803b07b100f638a97968077001400b802f0086) (q (ReplayFast.packedGroup 6 0x292001c043007e000a005c615001a006400589ac803700340b98019802e3cdc0044017801e00240168120802b003c55b8008801f00440058001001e1ab495788f31156225c55980171161004601680670011003e005800900021ab400a80351359002e0058009005a000409b802f00321ab400a800d02e2067455886110856052c95782e113e227744fd88f311f601242a687070e06213c85787cf2586329c41d951a801b002c0168009168604da005c6070013090401680010b6a00241d6800b079222bcb1393e11a22207c429800c801700041d68041005222fc461884f1156468400687628013000c01f8043001605dc00483410022010479292dd0d4e02940074011800205dc00483410eb21d6c08b897500a206d401e89f70d4e4abc47990c1109e0e2c125831d27c204a4457400980161bfc00486ad00361c5c008401b8d5a017a004c6ff0016007c004805f00230004001803f001616d406c80ed0d8e06d401e876711e623ec4278893245a0e1c1c580550e5e10c41268835069e013a004c00100120014001803f0086029408b86a7036a00f4008906711e6213c1c5824b00a625c2008c001000a004401e801f0d8e011c0da8003007e010c08b80a50d4e52ac39487450036007442a838707160d2c1258dbd047e25c200ec0012216563a00dc745007a002c0c8800d02ba2144022855b111600ca008c01d0001003e00285890b32006a001c0010b6a00f4001400d8002002400281910e8a06d414440038002002400281b5001e000c031885d03221d14427828880171404005804a8013070c000c005001200b4010801f03a2011c0068111008201840c2801101ca0ce40948025033e0f242d690730c4e2304461888b11563c9490981430086016c05282a7000201ec01c40218012003496e8110801b002400880e5005a181c0348137033e0064017806c8013004401680090c0e01a409b96d7068600840068b431561003600281bb005a181cb6b800d248a04dc35685bf0c2e015c4f286ff02e60ce4094812f07f23bf40df817526e2077c2f585ef0be203ec0c8802300ca074c085958506fa1e140654021805a002430396d7068604dc4d689e5156500260168021004e4b7400486c713ca0cd40794009800a00b496e8975001206ec0958efd037e08642f78339000a002c0068975005a00dc050817501f6008c21f803100e22a5c34f8a45144251ea013c02125ba22ba010c02d003e012c9458021115e0eac2d193ed1186232c4558867000a010401e8f252426003c35380430642009a010c02d045606ec01583b706de0cd419f401f8522002a008c011000a00b419c80590086001401680a1077606dc960881f10a64bfc4074011802200840884011805a00442df8067003d00460358069005a2eb41a186ad00225aa4558401193ca015c383870302e2067421585b1005e18541dd81b7279200444f8854d0a9e0454089804d00924bd202bc5b11732015a00fc06b00d2067c00f81d080db0744023807e80d700b42174069805a01a455b812114d901a630387b7248a061450d831f0ee60c244cf86ff0dc600bcac0949911c5019e1a1800a800748dc001401d803a000a008c16b00210196281801080c75a540014061828e004202dc7a900210166b53800280af4e740084055a2720042027c6e90021013620280108093100c0084047891a0042022c5fd002101062fc8010807f0cb4001403d875e000a019c4b1002100be28c8010802f0ee4001400f87ae000a005c003001e0044017812d022e0f8c2ef813702f6005c01988af000a03ec07a8019037e25d4011800b0fd100ee0168116806700440178032806b000c1da91b911e64304aa6403388720fc4103804c8063049cb00402d801e000a015c3c326e100a63c08010802f004428e83f0800700b40088035021a14742fc80050b5a189c46188ab2426010c00180170e8a1d7c9c886a70055005e0088031000606ec08680330b5a14742fc8627118622ac9098043002e03dc3b980050f36182c893889103224bbc1158669279d000e008810d006616b428e85f90c4e230c45592130086467c460888b117e005c07b8773000a000c08e860f01c6038407e92af20ce563c3fe86a90d561d14014879b0c16449c2a587470ab6064c52e835b211a08ec21986e501a60bac97a80d702cd00ce018801701ee0f24008810d0b5a14742fc8627118622ac90980430dc6000c08e848d1182222c25b835b0066231491688bf112604c400b80f7063e0c241c88773000a00d407180e10f6a1bfc89c94610f061cbc399857f086602a405b86a70d561f94015886f0f8603f4205819303e20d340c14035802210a42cc859b021a1474018801701ee1e0445f88930006047424684eb2666043c37f83c92f161ed2001c031002e000a018c02d021a0084068402f8a320fc2016c01701ee04c40ac402b845619a400d4021a94a004200bc011002e043428e85f90f3e0f9465940178022181c0108521002e03f42df81310eda1e7c8e688df0056054408e87a11e72243c021889907ba1b2c068402ba39a23cc00b80fd0b7e181c31791b90515009625c80108043005c07e85bf026e18bc4f283430239006e03b800d03d1005e00d80170022148428c8049156e04b401040178036005c06880050b6a0fc499b85d1001a23cc40284292d12) (ReplayFast.packedGroup 2 0x1800b0022001400c800700121a9c214800d0a960002004c015001e006c02e4007802e007400780130011001600280068033003c00e80170f49002e002803b0291000e00180050475000600589dd0001004600a801900221c62006c00d0032042a00ac003002e0074007801501050076001800f005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38254 : (runProg 6 (evenMask 217) (s38254,get4 s38254 0) p38254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h29 h30 h56 h60 h64 h78 h80 h87 h90 h91 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38254 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R (R Z7736 u28 28) u30 30),(R u1 Z4 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4708,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1742,(R Z5994 u30 30),Z1742,Z1742⟩,⟨(R u45 Z2338 45),Z7031,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z160,Z3656,Z160,Z160⟩,⟨Z1026,(R Z4914 u78 78),Z1026,Z1026⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R u87 Z1185 87),(R Z5095 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R Z6739 u30 30),Z2049,Z2049⟩,⟨(R u56 Z2789 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1358 90),Z5377,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6916 u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u126 Z3188 126),(R Z7532 u30 30),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R Z7782 u30 30),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z6138,Z1779,Z1779⟩,⟨(R Z2456 u64 64),Z7075,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z184,Z3708,Z184,Z184⟩,⟨Z1042,Z4946,Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z6416 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,⟨Z1201,(R Z5166 u78 78),Z1201,Z1201⟩,⟨(R u56 Z2065 56),(R (R Z6777 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2846 56),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4280,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5468,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2242,Z6934,Z2242,Z2242⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7598 u30 30),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,Z7818,(R u65 Z65 65)⟩,⟨(R u90 Z923 90),Z4798,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1830 107),(R Z6230 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),Z7158,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z5022,Z1114,Z1114⟩,⟨Z1979,(R Z6574 u30 30),Z1979,Z1979⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7337 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z354,Z4088,Z354,Z354⟩,⟨Z1238,Z5207,Z1238,Z1238⟩,⟨(R Z2098 u120 120),(R Z6820 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2937 113),Z7429,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4560,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1591 27),Z5761,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u107 Z2277 107),Z6967,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3317,(R Z7652 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z4875,Z995,Z995⟩,⟨Z1863,(R (R Z6278 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2522,(R Z7229 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z262,Z3827,Z262,Z262⟩,⟨Z1141,(R Z5065 u78 78),Z1141,Z1141⟩,⟨Z2006,(R Z6698 u64 64),Z2006,Z2006⟩,⟨Z2731,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4151 u78 78),Z380,Z380⟩,⟨(R u90 Z1342 90),Z5286,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,Z6858,Z2178,Z2178⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7460 u30 30) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4604,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1662,Z5810,Z1662,Z1662⟩,⟨(R u109 Z2316 109),(R (R Z7000 u28 28) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z7674,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7747 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4741,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,Z6018,Z1754,Z1754⟩,⟨(R u109 Z2360 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3671,Z172,Z172⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨Z1889,Z6356,Z1889,Z1889⟩,⟨Z2574,(R (R Z7305 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1189 87),(R Z5148 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,Z6758,Z2053,Z2053⟩,⟨(R u56 Z2795 56),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4215,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5389,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u107 Z2229 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3197 126),(R Z7536 u30 30),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z7787 u30 30),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z6170 u16 16) u80 80),Z1784,Z1784⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7108 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨(R u87 Z1072 87),Z4957,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,(R Z6494 u28 28),Z1955,Z1955⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7325 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u87 Z334 87),Z4026,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1217 56),(R Z5173 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2069 56),(R Z6783 u28 28),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2853 56),(R Z7401 u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z500,Z4294,Z500,Z500⟩,⟨(R u126 Z1560 126),Z5480,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 Z2246 43),Z6939,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3242,(R Z7602 u30 30),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,Z7834,(R u65 Z69 65)⟩,⟨Z932,Z4808,Z932,Z932⟩,⟨Z1840,(R (R Z6244 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2509 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1124,Z5030,Z1124,Z1124⟩,⟨Z1985,(R Z6590 u30 30),Z1985,Z1985⟩,⟨(R u49 Z2694 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z4100,Z360,Z360⟩,⟨(R Z1253 u120 120),Z5215,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2102,Z6824,Z2102,Z2102⟩,⟨(R u60 Z2960 60),Z7438,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4568,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u87 Z1618 87),Z5768,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2300 45),Z6975,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3325,(R Z7656 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,Z4883,Z1002,Z1002⟩,⟨Z1869,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2527 49),Z7272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3831,Z268,Z268⟩,⟨Z1146,(R Z5072 u78 78),Z1146,Z1146⟩,⟨Z2017,(R Z6710 u64 64),Z2017,Z2017⟩,⟨(R u56 Z2746 56),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z386,(R Z4158 u78 78),Z386,Z386⟩,⟨(R u90 Z1346 90),Z5298,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2201,Z6875,Z2201,Z2201⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7479,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R Z1672 u80 80),Z5831,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u109 Z2323 109),(R Z7004 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z7679,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7759 u28 28),(R u65 Z24 65)⟩,⟨Z750,Z4745,Z750,Z750⟩,⟨Z1769,Z6089,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3677,Z176,Z176⟩,⟨Z1034,Z4930,Z1034,Z1034⟩,⟨(R u45 Z1899 45),Z6374,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2591 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u87 Z1193 87),(R Z5152 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2057 56),(R (R Z6766 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2830,(R (R Z7386 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨(R u90 Z1451 90),Z5398,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2234 107),(R (R Z6925 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),(R Z7569 u30 30),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7792 u30 30),(R u1 Z41 1)⟩,⟨(R Z904 u26 26),Z4778,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u43 Z1801 43),(R Z6194 u28 28),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2484 u80 80),Z7113,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z192,Z3724,Z192,Z192⟩,⟨Z1098,Z4965,Z1098,Z1098⟩,⟨Z1964,(R Z6538 u28 28),Z1964,Z1964⟩,⟨(R u56 Z2647 56),(R (R Z7329 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,⟨(R u56 Z1221 56),(R Z5186 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2080,Z6790,Z2080,Z2080⟩,⟨(R u56 Z2863 56),Z7408,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u29 Z1575 29),Z5494,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6943,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3261,Z7638,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R Z7841 u64 64),Z88⟩,⟨(R u87 Z969 87),Z4861,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨Z1128,Z5041,Z1128,Z1128⟩,⟨Z1989,Z6614,Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z369,(R Z4122 u78 78),Z369,Z369⟩,⟨(R u90 Z1290 90),Z5268,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7449 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z593,Z4572,Z593,Z593⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5778,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2307 45),Z6980,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3335,Z7661,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,⟨Z1016,Z4893,Z1016,Z1016⟩,⟨Z1876,Z6306,Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3854,Z272,Z272⟩,⟨(R u87 Z1177 87),(R Z5080 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2022,Z6719,Z2022,Z2022⟩,⟨(R u126 Z2769 126),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z395,(R Z4168 u78 78),Z395,Z395⟩,⟨(R u90 Z1350 90),Z5318,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2205,Z6889,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7503 u30 30),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4656,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1677 u80 80),Z5856,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 Z2327 109),(R (R Z7008 u30 30) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3392,(R Z7684 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7776 u30 30),(R u65 Z28 65)⟩,⟨(R Z775 u80 80),(R Z4752 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1773,Z6114,Z1773,Z1773⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7066 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z180,Z3684,Z180,Z180⟩,⟨Z1038,Z4937,Z1038,Z1038⟩,⟨(R u109 Z1918 109),Z6386,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z3978 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),(R Z5159 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2061 56),(R (R Z6771 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2834 u120 120),(R (R Z7390 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2238 107),(R (R Z6930 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3208 126),Z7584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7803,(R u1 Z45 1)⟩,⟨(R Z908 u26 26),Z4789,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1818 107),Z6214,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),(R Z7138 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,Z5015,Z1105,Z1105⟩,⟨Z1969,(R Z6558 u28 28),Z1969,Z1969⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z345 87),Z4058,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1230 87),Z5200,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2088,Z6801,Z2088,Z2088⟩,⟨(R u49 Z2902 49),(R Z7414 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4553,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,Z5754,Z1582,Z1582⟩,⟨(R u107 Z2270 107),Z6959,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3294 126),(R Z7647 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R Z7850 u64 64),(R u1 Z100 1)⟩,⟨Z989,Z4868,Z989,Z989⟩,⟨Z1859,(R (R Z6262 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3813,Z255,Z255⟩,⟨Z1133,(R Z5057 u78 78),Z1133,Z1133⟩,⟨Z1993,Z6678,Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z376,(R Z4130 u78 78),Z376,Z376⟩,⟨(R u90 Z1336 90),Z5272,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R Z6853 u30 30),Z2155,Z2155⟩,⟨(R u107 Z3037 107),(R Z7456 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z607,Z4588,Z607,Z607⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5795,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2311 45),(R (R Z6992 u28 28) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3352,(R Z7666 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z154,Z3651,Z154,Z154⟩,⟨Z1022,(R Z4906 u78 78),Z1022,Z1022⟩,⟨Z1880,Z6318,Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨(R u87 Z1181 87),(R Z5087 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R Z6730 u64 64),Z2044,Z2044⟩,⟨Z2779,(R (R Z7370 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z402,(R Z4172 u78 78),Z402,Z402⟩,⟨(R u90 Z1354 90),Z5373,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2212 43),Z6895,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),Z7516,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z689,Z4675,Z689,Z689⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5962,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),Z7022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3397,Z7718,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R (R Z7737 u28 28) u30 30),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),(R Z4733 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,⟨(R u109 Z2356 109),(R Z7036 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z161,Z3660,Z161,Z161⟩,⟨Z1027,(R Z4915 u78 78),Z1027,Z1027⟩,⟨Z1886,Z6338,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1186 87),(R Z5096 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,Z6740,Z2050,Z2050⟩,⟨(R u56 Z2790 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z429,Z4190,Z429,Z429⟩,⟨(R u90 Z1359 90),Z5381,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2226 107),(R (R Z6917 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3191 126),(R Z7533 u30 30),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R Z7783 u30 30),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z6154,Z1780,Z1780⟩,⟨(R Z2457 u16 16),Z7079,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R u29 Z1051 29),Z4947,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1939,(R Z6458 u30 30),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,⟨(R u56 Z1214 56),(R Z5167 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2066 56),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2847 56),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,Z4288,Z489,Z489⟩,⟨(R u29 Z1492 29),Z5472,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u43 Z2243 43),Z6935,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7599 u30 30),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7823,(R u65 Z66 65)⟩,⟨(R u90 Z924 90),Z4803,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1833,(R (R Z6234 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2506 113),Z7167,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u30 30),Z5023,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1981,(R Z6581 u30 30),Z1981,Z1981⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7338 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z356,Z4092,Z356,Z356⟩,⟨Z1239,Z5212,Z1239,Z1239⟩,⟨(R Z2099 u120 120),Z6821,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2942,Z7430,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4562,Z565,Z565⟩,⟨(R u87 Z1606 87),Z5762,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2297 45),(R Z6972 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,(R Z7653 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z4876,Z996,Z996⟩,⟨Z1864,(R (R Z6282 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z7233,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3828,Z263,Z263⟩,⟨Z1142,(R Z5066 u78 78),Z1142,Z1142⟩,⟨Z2009,Z6702,Z2009,Z2009⟩,⟨Z2734,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z382,(R Z4152 u78 78),Z382,Z382⟩,⟨(R u90 Z1343 90),Z5291,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2179,Z6864,Z2179,Z2179⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z7471,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z615,Z4620,Z615,Z615⟩,⟨Z1664,Z5817,Z1664,Z1664⟩,⟨(R u109 Z2317 109),(R Z7001 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7675,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4742,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7055 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z173,Z3672,Z173,Z173⟩,⟨Z1031,Z4922,Z1031,Z1031⟩,⟨Z1890,(R Z6362 u28 28),Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1190 87),(R Z5149 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z6759,Z2054,Z2054⟩,⟨(R Z2813 u23 23),(R (R Z7383 u16 16) u80 80),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5392,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u107 Z2230 107),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3198 126),Z7552,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7788 u30 30),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4768,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z6172 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2478,(R Z7109 u30 30),Z2478,Z2478⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R Z1093 u93 93),Z4958,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1956,(R Z6498 u30 30),Z1956,Z1956⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7326 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z335,Z4028,Z335,Z335⟩,⟨Z1218,(R Z5177 u78 78),Z1218,Z1218⟩,⟨Z2076,(R Z6784 u30 30),Z2076,Z2076⟩,⟨(R u56 Z2856 56),(R Z7402 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u90 Z501 90),Z4296,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u126 (R u90 Z1563 90) 126),Z5482,(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u43 Z2247 43),Z6940,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3246,(R Z7603 u30 30),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R Z7836 u64 64),(R u65 Z70 65)⟩,⟨Z936,Z4812,Z936,Z936⟩,⟨Z1841,(R (R Z6246 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u113 Z2510 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,Z5031,Z1125,Z1125⟩,⟨Z1986,(R Z6594 u30 30),Z1986,Z1986⟩,⟨(R u49 Z2700 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6826,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7440,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z589 u28 28),Z4569,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5769,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u45 Z2301 45),Z6976,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,(R Z7657 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4884,Z1005,Z1005⟩,⟨Z1873,Z6294,Z1873,Z1873⟩,⟨(R u49 Z2528 49),Z7278,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3842,Z269,Z269⟩,⟨Z1147,(R Z5073 u78 78),Z1147,Z1147⟩,⟨Z2018,Z6713,Z2018,Z2018⟩,⟨(R u56 Z2750 56),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z389,(R Z4160 u78 78),Z389,Z389⟩,⟨(R u90 Z1347 90),Z5302,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2202,(R Z6877 u64 64),Z2202,Z2202⟩,⟨Z3105,Z7480,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z622 45),Z4646,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1673,Z5838,Z1673,Z1673⟩,⟨(R u109 Z2324 109),(R Z7005 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,Z7680,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R (R Z7762 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4746,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1770,(R Z6097 u64 64),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7060 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z177,Z3680,Z177,Z177⟩,⟨Z1035,Z4931,Z1035,Z1035⟩,⟨(R u45 Z1904 45),Z6378,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2602 113),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R u87 Z1194 87),(R Z5156 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,(R (R Z6767 u16 16) u80 80),Z2058,Z2058⟩,⟨(R u87 Z2831 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z463,Z4232,Z463,Z463⟩,⟨(R u90 Z1453 90),Z5403,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2235 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3205 126),Z7573,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z7793 u30 30) u64 64),(R u1 Z42 1)⟩,⟨(R Z905 u26 26),Z4779,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u43 Z1802 43),(R Z6198 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2485 u80 80),Z7114,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z193,Z3733,Z193,Z193⟩,⟨Z1099,Z5012,Z1099,Z1099⟩,⟨Z1965,(R Z6542 u28 28),Z1965,Z1965⟩,⟨(R u60 Z2648 60),(R (R Z7330 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4050 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),Z5193,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2082,Z6794,Z2082,Z2082⟩,⟨(R (R u56 Z2864 56) u64 64),Z7411,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4352,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1576 29),Z5498,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u43 Z2251 43),(R Z6945 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3262,(R (R Z7643 u28 28) u30 30),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7843,(R u1 Z89 1)⟩,⟨Z972,Z4862,Z972,Z972⟩,⟨Z1853,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z1990,Z6618,Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,(R Z4124 u78 78),Z372,Z372⟩,⟨(R (R Z1306 u91 91) u93 93),Z5269,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7453 u30 30),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z594,Z4585,Z594,Z594⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5782,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2308 45),(R Z6983 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3337,Z7662,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z1017,Z4897,Z1017,Z1017⟩,⟨Z1877,(R Z6310 u28 28),Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,Z3858,Z273,Z273⟩,⟨(R u87 Z1178 87),(R Z5081 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2034,(R Z6722 u30 30),Z2034,Z2034⟩,⟨Z2770,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z398,(R Z4169 u78 78),Z398,Z398⟩,⟨(R u90 Z1351 90),Z5321,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2206,(R Z6891 u28 28),Z2206,Z2206⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7507,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4672,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5899,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2328 109),Z7016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,(R Z7686 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7777 u30 30),(R u65 Z29 65)⟩,⟨Z776,(R Z4753 u78 78),Z776,Z776⟩,⟨Z1774,Z6126,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z181,Z3686,Z181,Z181⟩,⟨Z1039,Z4942,Z1039,Z1039⟩,⟨(R u109 Z1924 109),Z6390,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z326 u23 23),(R Z3980 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1198 87),(R Z5160 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,(R (R Z6773 u16 16) u80 80),Z2062,Z2062⟩,⟨(R u56 Z2841 56),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z477,Z4254,Z477,Z477⟩,⟨(R u29 Z1483 29),Z5465,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u107 Z2239 107),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3209 126),(R (R Z7588 u28 28) u30 30),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7808,(R u65 Z62 65)⟩,⟨(R u90 Z920 90),Z4790,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1819 107),Z6218,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2493 49),(R Z7139 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,Z5016,Z1107,Z1107⟩,⟨Z1973,(R Z6562 u28 28),Z1973,Z1973⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7334 u16 16) u30 30) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4060,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1232 87),Z5201,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2090,Z6803,Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z7419,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4554,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5755,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u107 Z2272 107),Z6960,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3300,(R Z7648 u28 28),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,Z4869,Z990,Z990⟩,⟨Z1860,(R (R Z6266 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2518 113),(R Z7193 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3820,Z256,Z256⟩,⟨Z1134,(R Z5058 u78 78),Z1134,Z1134⟩,⟨Z1994,Z6682,Z1994,Z1994⟩,⟨(R u113 Z2720 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4132 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1337 90),Z5276,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2175,(R (R Z6855 u30 30) u64 64),Z2175,Z2175⟩,⟨(R u107 Z3042 107),(R Z7457 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z611,Z4592,Z611,Z611⟩,⟨Z1655,Z5796,Z1655,Z1655⟩,⟨(R u45 Z2312 45),(R Z6995 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,Z7667,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z156,Z3652,Z156,Z156⟩,⟨Z1023,(R Z4911 u78 78),Z1023,Z1023⟩,⟨Z1882,Z6322,Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3862,Z285,Z285⟩,⟨(R u87 Z1182 87),(R Z5092 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,(R (R Z6732 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u126 Z2780 126),(R (R Z7371 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4185 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1355 90),Z5374,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2214 43),(R (R Z6901 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3145 109),(R (R Z7522 u28 28) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4676,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5970,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2333 45),Z7023,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,(R (R Z7733 u28 28) u30 30),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R (R Z7740 u28 28) u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4734,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1744,Z6009,Z1744,Z1744⟩,⟨(R u109 Z2357 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z162,Z3665,Z162,Z162⟩,⟨Z1028,(R Z4916 u78 78),Z1028,Z1028⟩,⟨Z1887,Z6342,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3875,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1187 87),(R Z5097 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(R (R Z6748 u16 16) u80 80),Z2051,Z2051⟩,⟨(R u56 Z2792 56),(R (R Z7379 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4213,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1371 27),Z5384,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2227 107),(R (R Z6918 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3195 126),(R Z7534 u30 30),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7784 u30 30),Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z6158,Z1781,Z1781⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7086 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R Z1065 u23 23),Z4951,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,(R Z6460 u30 30),Z1943,Z1943⟩,⟨Z2626,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z332 87),Z4022,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1215,(R Z5171 u78 78),Z1215,Z1215⟩,⟨Z2067,Z6779,Z2067,Z2067⟩,⟨(R u56 Z2850 56),Z7399,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u90 Z495 90),Z4290,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1556 90),Z5475,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u43 Z2244 43),(R Z6936 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7600 u30 30),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R Z7826 u64 64),(R u65 Z67 65)⟩,⟨(R u90 Z926 90),Z4804,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1837,(R (R Z6236 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u30 30),Z5024,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1982,(R Z6582 u30 30),Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4096,Z357,Z357⟩,⟨Z1241,Z5213,Z1241,Z1241⟩,⟨(R Z2100 u120 120),Z6822,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2946,Z7431,Z2946,Z2946⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4564,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1607 87),Z5763,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2298 45),(R Z6973 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3322,(R Z7654 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z4877,Z999,Z999⟩,⟨Z1866,(R (R Z6286 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R Z7262 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3829,Z264,Z264⟩,⟨Z1143,(R Z5067 u78 78),Z1143,Z1143⟩,⟨Z2012,(R Z6705 u64 64),Z2012,Z2012⟩,⟨(R u56 Z2737 56),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z383,(R Z4154 u78 78),Z383,Z383⟩,⟨(R u90 Z1344 90),Z5292,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2195,Z6869,Z2195,Z2195⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),Z7474,(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4626,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1666,Z5823,Z1666,Z1666⟩,⟨(R u109 Z2321 109),(R Z7002 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z7677 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R Z7755 u28 28),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4743,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z6038 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7056 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z174,Z3674,Z174,Z174⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z6366 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3883,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1191 87),(R Z5150 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2055 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2827,(R (R Z7384 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),Z4220,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5396,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u107 Z2232 107),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3199 126),Z7557,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R (R Z7790 u30 30) u64 64),(R u1 Z39 1)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨(R u43 Z1792 43),Z6174,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2482,Z7110,Z2482,Z2482⟩⟩,⟨⟨Z190,Z3721,Z190,Z190⟩,⟨Z1095,Z4959,Z1095,Z1095⟩,⟨Z1959,(R Z6530 u64 64),Z1959,Z1959⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7327 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u87 Z336 87),Z4032,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1219 56),(R Z5178 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2077,Z6786,Z2077,Z2077⟩,⟨(R u56 Z2859 56),Z7405,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u90 Z505 90),Z4330,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,Z5487,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6941,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3258,(R (R Z7604 u30 30) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7837,(R u65 Z71 65)⟩,⟨(R Z959 u23 23),Z4859,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(R (R Z6248 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,Z5035,Z1126,Z1126⟩,⟨Z1987,(R (R Z6598 u30 30) u64 64),Z1987,Z1987⟩,⟨Z2705,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z365,Z4118,Z365,Z365⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5217,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6839 u28 28) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2978 126),(R (R Z7444 u28 28) u30 30),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4570,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1625,Z5773,Z1625,Z1625⟩,⟨(R u45 Z2303 45),Z6978,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,(R Z7658 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,Z4888,Z1008,Z1008⟩,⟨Z1874,Z6296,Z1874,Z1874⟩,⟨(R u49 Z2529 49),(R Z7286 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨(R u87 Z1175 87),(R Z5078 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,(R (R Z6715 u16 16) u80 80),Z2020,Z2020⟩,⟨(R Z2759 u62 62),(R (R (R Z7364 u16 16) u30 30) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z391,(R Z4164 u78 78),Z391,Z391⟩,⟨(R u90 Z1348 90),Z5306,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2203,(R (R Z6885 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7492 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4648,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1674 u80 80),Z5842,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u109 Z2325 109),(R Z7006 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z7681 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R Z7770 u30 30),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4750,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1771,Z6102,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7062 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3682,Z178,Z178⟩,⟨Z1036,Z4932,Z1036,Z1036⟩,⟨(R u45 Z1905 45),Z6382,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2603 113),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z318,Z3974,Z318,Z318⟩,⟨(R u87 Z1195 87),(R Z5157 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2059 56),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u87 Z2832 87),(R (R Z7388 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z466,Z4236,Z466,Z466⟩,⟨Z1456,Z5407,Z1456,Z1456⟩,⟨(R u107 Z2236 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3206 126),Z7574,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z7797,(R u1 Z43 1)⟩,⟨Z906,Z4783,Z906,Z906⟩,⟨Z1807,Z6202,Z1807,Z1807⟩,⟨(R Z2486 u80 80),(R Z7131 u28 28),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1101,Z5013,Z1101,Z1101⟩,⟨Z1966,(R Z6550 u28 28),Z1966,Z1966⟩,⟨Z2664,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z343 87),(R Z4052 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1228 87),Z5198,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2084,(R Z6796 u28 28),Z2084,Z2084⟩,⟨(R (R u56 Z2865 56) u64 64),Z7412,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4366,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1578 27),Z5502,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6950 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3263,(R Z7644 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z7847 u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z981 87),Z4863,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1856,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3774,Z249,Z249⟩,⟨Z1130,Z5046,Z1130,Z1130⟩,⟨Z1991,Z6622,Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4126 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1334 90),Z5270,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7454 u30 30),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z599,Z4586,Z599,Z599⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5789,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2309 45),Z6988,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z148,Z3641,Z148,Z148⟩,⟨Z1019,(R Z4904 u78 78),Z1019,Z1019⟩,⟨Z1878,(R Z6314 u30 30),Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3859,Z276,Z276⟩,⟨(R u87 Z1179 87),(R Z5082 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,Z6723,Z2038,Z2038⟩,⟨(R u126 Z2777 126),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4170 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1352 90),Z5322,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2210 43),(R Z6892 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7508,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4673,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5923,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2329,Z7018,Z2329,Z2329⟩,⟨Z3394,(R Z7700 u30 30),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7779 u30 30),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z6130 u28 28),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7068,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z182,Z3688,Z182,Z182⟩,⟨Z1040,Z4943,Z1040,Z1040⟩,⟨(R u109 Z1925 109),Z6394,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z4010,Z328,Z328⟩,⟨(R u87 Z1199 87),(R Z5164 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2063 56),(R (R Z6774 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2843 56),(R (R Z7392 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z483 u26 26),Z4274,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u29 Z1484 29),Z5466,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2240 107),Z6932,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3210 126),(R Z7593 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,Z7809,(R u65 Z63 65)⟩,⟨Z921,Z4793,Z921,Z921⟩,⟨(R u107 Z1827 107),Z6222,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2495 49),(R Z7140 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨Z1975,(R (R Z6566 u28 28) u64 64),Z1975,Z1975⟩,⟨(R Z2677 u120 120),(R (R Z7335 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z348,Z4082,Z348,Z348⟩,⟨(R u87 Z1233 87),Z5202,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2093,(R Z6809 u30 30),Z2093,Z2093⟩,⟨(R u113 Z2928 113),(R Z7424 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5756,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u107 Z2273 107),(R Z6961 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3306 126),(R Z7649 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4870,Z992,Z992⟩,⟨Z1861,(R (R Z6274 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2520 113),Z7209,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z257,Z3823,Z257,Z257⟩,⟨Z1137,(R Z5063 u78 78),Z1137,Z1137⟩,⟨Z1995,(R Z6685 u64 64),Z1995,Z1995⟩,⟨(R u113 Z2725 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4149 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1338 90),Z5279,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2176,Z6856,Z2176,Z2176⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7458 u30 30),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4596,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1658,Z5802,Z1658,Z1658⟩,⟨(R u109 Z2314 109),(R Z6996 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z7668,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3653,Z158,Z158⟩,⟨Z1024,(R Z4912 u78 78),Z1024,Z1024⟩,⟨Z1883,Z6330,Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R u87 Z1183 87),(R Z5093 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R (R Z7373 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4186 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1356 90),Z5375,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2216 43),Z6905,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3185 126),(R Z7526 u28 28),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4692,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5974,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),(R Z7026 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3401,(R (R Z7734 u28 28) u30 30),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7742 u28 28),(R u65 Z19 65)⟩,⟨Z724,Z4735,Z724,Z724⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7053 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z164,Z3670,Z164,Z164⟩,⟨Z1029,(R Z4920 u78 78),Z1029,Z1029⟩,⟨Z1888,(R Z6346 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u87 Z1188 87),(R Z5101 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2052 56),(R Z6755 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2793 56),(R (R Z7381 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4214,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5385,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u107 Z2228 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3196 126),(R Z7535 u30 30),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R (R Z7786 u30 30) u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z6166 u64 64),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7098 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨(R u87 Z1071 87),Z4956,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,Z6476,Z1950,Z1950⟩,⟨Z2628,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,⟨(R u56 Z1216 56),(R Z5172 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2068 56),Z6781,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2852 56),Z7400,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u90 Z499 90),Z4292,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u126 (R u90 Z1558 90) 126),Z5476,(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6937 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3237 u59 59),(R Z7601 u30 30),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7833,(R u65 Z68 65)⟩,⟨(R u90 Z927 90),Z4807,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1838,(R (R Z6242 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2508 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1122,Z5028,Z1122,Z1122⟩,⟨Z1984,(R Z6586 u30 30),Z1984,Z1984⟩,⟨(R u49 Z2688 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z4098,Z359,Z359⟩,⟨Z1244,Z5214,Z1244,Z1244⟩,⟨(R Z2101 u120 120),Z6823,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 Z2949 60),(R Z7435 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4566,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1608,Z5767,Z1608,Z1608⟩,⟨(R u45 Z2299 45),Z6974,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,(R Z7655 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,Z4882,Z1001,Z1001⟩,⟨Z1867,(R (R Z6288 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R (R Z7264 u30 30) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1145,(R Z5068 u78 78),Z1145,Z1145⟩,⟨Z2015,(R Z6706 u64 64),Z2015,Z2015⟩,⟨(R u56 Z2738 56),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z385,(R Z4156 u78 78),Z385,Z385⟩,⟨(R u90 Z1345 90),Z5297,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2196,Z6874,Z2196,Z2196⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z7476,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4628,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1669,Z5827,Z1669,Z1669⟩,⟨(R u109 Z2322 109),(R Z7003 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,Z7678,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R Z7758 u28 28) u64 64),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),Z4744,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,(R Z6066 u30 30),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z175,Z3675,Z175,Z175⟩,⟨Z1033,Z4928,Z1033,Z1033⟩,⟨(R u45 Z1898 45),Z6370,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2588 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u87 Z1192 87),(R Z5151 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,(R (R Z6765 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R (R Z7385 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,Z4221,Z455,Z455⟩,⟨(R u90 Z1450 90),Z5397,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2233 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3200 126),Z7558,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z7791 u30 30),(R u1 Z40 1)⟩,⟨Z896,Z4774,Z896,Z896⟩,⟨(R u43 Z1793 43),Z6178,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2483 u80 80),Z7112,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z191,Z3722,Z191,Z191⟩,⟨Z1096,Z4961,Z1096,Z1096⟩,⟨Z1962,(R (R Z6534 u28 28) u30 30),Z1962,Z1962⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7328 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u87 Z340 87),Z4046,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1220 56),(R Z5182 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2079,Z6788,Z2079,Z2079⟩,⟨(R (R u56 Z2861 56) u64 64),Z7406,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4332,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5493,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u43 Z2249 43),Z6942,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3260,(R Z7634 u30 30),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R Z7839 u64 64),Z87⟩,⟨(R u87 Z968 87),Z4860,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R (R Z6250 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5037,Z1127,Z1127⟩,⟨Z1988,Z6610,Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5221,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6843 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7448 u28 28),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4571,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5774,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 Z2306 45),Z6979,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R (R Z7659 u30 30) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u28 28),Z4889,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1875,Z6304,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R Z7291 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z271,Z3848,Z271,Z271⟩,⟨(R u87 Z1176 87),(R Z5079 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,Z6716,Z2021,Z2021⟩,⟨(R u126 Z2768 126),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z392,(R Z4166 u78 78),Z392,Z392⟩,⟨(R u90 Z1349 90),Z5317,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2204,Z6886,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7502 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4652,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1675 u80 80),Z5846,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 Z2326 109),(R Z7007 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3388,Z7682,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R (R Z7775 u30 30) u64 64),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R Z4751 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1772,Z6110,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z179,Z3683,Z179,Z179⟩,⟨Z1037,Z4936,Z1037,Z1037⟩,⟨Z1913,Z6384,Z1913,Z1913⟩,⟨(R u113 Z2604 113),(R (R Z7313 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3976,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),(R Z5158 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2060,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R (R Z7389 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z470,Z4250,Z470,Z470⟩,⟨(R (R Z1464 u91 91) u124 124),Z5411,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2237 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3207 126),(R Z7579 u30 30),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7798,(R u1 Z44 1)⟩,⟨(R Z907 u26 26),Z4784,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),Z6206,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),(R Z7132 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,Z5014,Z1102,Z1102⟩,⟨Z1967,(R Z6554 u28 28),Z1967,Z1967⟩,⟨Z2670,(R (R Z7332 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨(R u87 Z1229 87),Z5199,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2086,(R Z6797 u30 30),Z2086,Z2086⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7413 u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4368,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1579 27),Z5753,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u107 Z2269 107),Z6955,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3293 126),(R Z7646 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7848 u64 64),(R u1 Z92 1)⟩,⟨(R Z986 u91 91),Z4867,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1858,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3803,Z251,Z251⟩,⟨Z1131,Z5050,Z1131,Z1131⟩,⟨Z1992,(R Z6650 u64 64),Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4128 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1335 90),Z5271,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6852 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2992 90),(R Z7455 u30 30),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z605,Z4587,Z605,Z605⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5790,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2310 45),(R Z6991 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3351,Z7664,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3649,Z152,Z152⟩,⟨Z1020,(R Z4905 u78 78),Z1020,Z1020⟩,⟨Z1879,(R Z6316 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨(R u87 Z1180 87),(R Z5083 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,Z6724,Z2043,Z2043⟩,⟨(R u126 Z2778 126),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4171 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1353 90),Z5326,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2211 43),Z6893,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7513 u30 30),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4674,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5943,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2330 45),(R Z7021 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R (R Z7704 u30 30) u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7781 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z6134 u30 30),Z1778,Z1778⟩,⟨Z2435,(R Z7073 u30 30),Z2435,Z2435⟩⟩,⟨⟨Z183,Z3707,Z183,Z183⟩,⟨Z1041,Z4944,Z1041,Z1041⟩,⟨(R u109 Z1930 109),(R Z6398 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4012,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1200 87),(R Z5165 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2064,(R (R Z6775 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u56 Z2844 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z484 u26 26),Z4276,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5467,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 Z2241 107),Z6933,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7597 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,Z7812,(R u65 Z64 65)⟩,⟨Z922,Z4794,Z922,Z922⟩,⟨(R u107 Z1828 107),Z6226,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2500 49),(R Z7141 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z5021,Z1111,Z1111⟩,⟨Z1976,(R Z6570 u30 30),Z1976,Z1976⟩,⟨(R Z2678 u124 124),(R (R Z7336 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,⟨(R u87 Z1235 87),Z5203,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2096 u120 120),(R Z6819 u28 28),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2934 113),(R Z7425 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4558,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1588 29),Z5760,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u107 Z2275 107),(R Z6962 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7651 u28 28) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z4871,Z993,Z993⟩,⟨Z1862,(R (R Z6276 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R Z7218 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨Z2003,(R Z6686 u64 64),Z2003,Z2003⟩,⟨(R u113 Z2726 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4150 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1341 90),Z5284,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7459 u30 30),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4600,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1660,Z5806,Z1660,Z1660⟩,⟨(R u109 Z2315 109),(R Z6997 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨Z1025,(R Z4913 u78 78),Z1025,Z1025⟩,⟨Z1884,Z6332,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u87 Z1184 87),(R Z5094 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,Z6736,Z2048,Z2048⟩,⟨Z2787,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z405 u80 80),(R Z4187 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1357 90),Z5376,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2223 43),(R Z6908 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3186 126),(R Z7527 u28 28),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4706,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1731,(R Z5990 u28 28),Z1731,Z1731⟩,⟨(R u45 Z2336 45),(R Z7030 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3403,(R (R Z7735 u28 28) u30 30),Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38254 ok38254)
