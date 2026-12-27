import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 9002803818478277361676) (lf 57349)) (node (lf 100616656707719) (lf 1080969474624847936) (lf 1153051260133146692) (lf 100616656707719)) (node (lf 581699) (lf 8855301933377975222302) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1144016568390189114) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3473749) (lf 6567833605142233874452) (lf 84122371432583)) (node (lf 26941055082509) (lf 7600833256674315042832) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 954855485617045544) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 1080980466855444564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600770206283894702214) (lf 107212047761424) (lf 17181425726) (lf 7600770206283894702214)) (node (lf 132504104607913) (lf 6346436649659320827928) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898621072) (lf 8265096202707324796972) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107241) (lf 950356289404665892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 878307491996762156) (lf 1153055656166457382) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 954846689524023320) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008925627771322520) (lf 837769594302578742) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846315707) (lf 107761266884616) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1153055654421626892) (lf 1335443)) (node (lf 57727649128487) (lf 123158389325900) (lf 1153055660595642472) (lf 57727649128487)) (node (lf 1630279) (lf 954849990474891294) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 8855365002464456196160) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 9003074038853966594068) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 9371765723749927010320) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967751) (lf 864785690750468140) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 14161117196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907429028706310520840) (lf 819744752580083736) (lf 17181802604) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 7600833261072361553944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 1008906378532012078) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 1044957720908464176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959644171) (lf 109964249595950) (lf 1153051258388316202) (lf 3959644171)) (node (lf 1581229) (lf 9371954879332323426328) (lf 1581229) (lf 1581229)) (node (lf 1810587) (lf 927841584031563830) (lf 1810587) (lf 1810587)) (node (lf 141304358985975) (lf 9002803816279254106120) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 1153019370671587342) (lf 11074117765)) (node (lf 128104447402149) (lf 123158389522528) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 1008898681950552104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 109959216463944) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3342703) (lf 93469628776486) (lf 1155085)) (node (lf 61026049810471) (lf 8265042144118633463824) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434569) (lf 819749698234925100) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 14966489108) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 107212987285534) (lf 8560081973902582349860) (lf 936845489248256136)) (node (lf 105015642841239) (lf 1143997876691910680) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 1144019866924613678) (lf 1777875) (lf 1777875)) (node (lf 8121131093) (lf 140750239719486) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960965571011592206) (lf 100066497495094) (lf 1153049059767681072) (lf 10551960965571011592206)) (node (lf 34638576082975) (lf 8264916051025648255006) (lf 34638576082975) (lf 34638576082975)) (node (lf 761941) (lf 1080963974181027894) (lf 761941) (lf 761941)) (node (lf 141304291786976) (lf 9002677717688710758412) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 127553281785876) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9371630615761105649680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 837761897721184296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 116556286296140) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3416479) (lf 104465416306736) (lf 43432789811215)) (node (lf 35737416605713) (lf 1008885489422041104) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 9371810775139363586092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317913796814) (lf 14161330214) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876933) (lf 1144021518340046878) (lf 9002947946860493013028) (lf 10268876933)) (node (lf 3691323417) (lf 7379562404179991855128) (lf 3691323417) (lf 3691323417)) (node (lf 6510288981) (lf 113257751363630) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 140753863868511) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400995) (lf 954870335869190202) (lf 1153051258925187122) (lf 1400995)) (node (lf 140200551833759) (lf 819741998700740638) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 927843783054819386) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 9002812825677532119052) (lf 1106053)) (node (lf 819747502366670982) (lf 1144021520621748288) (lf 8707908152260916215888) (lf 819747502366670982)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 8265042170506912530496) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3408215) (lf 9002803822876323872788) (lf 84122371432581)) (node (lf 97318390292645) (lf 819734300642885648) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 8855364989270316662824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1144037459111116896) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 878307490117713936) (lf 134153572876356) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 756688305382555672) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1745107) (lf 8855446056262632734764) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 950363985986175012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 927836092177694764) (lf 9002803834970951778346) (lf 1677893641)) (node (lf 12550824107) (lf 1143997876692156440) (lf 12550824107) (lf 12550824107)) (node (lf 778267) (lf 7600923349557583544374) (lf 778267) (lf 778267)) (node (lf 208915397509228) (lf 130851011411976) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 872488965) (lf 3326251) (lf 93468018163726) (lf 872488965)) (node (lf 3288670245) (lf 954876383787122766) (lf 3288670245) (lf 3288670245)) (node (lf 15503794375) (lf 1080950780041494558) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8855392024062220468288) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3309923) (lf 91270471270436) (lf 2885787659)) (node (lf 15906218125) (lf 8264979093723850162192) (lf 15906218125) (lf 15906218125)) (node (lf 131405532717199) (lf 954857684640055340) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 950357387305697292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015053) (lf 878307490654584856) (lf 6494001601647080685604) (lf 97316511015053)) (node (lf 3422855189) (lf 774702706844860440) (lf 3422855189) (lf 3422855189)) (node (lf 9003002017000365523092) (lf 927843783054671918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 1004407182454145074) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1532059) (lf 116561319460910) (lf 8707664940288851722288) (lf 1532059)) (node (lf 35738356244527) (lf 6346436652957855711262) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 100063611813942) (lf 1728715) (lf 1728715)) (node (lf 141304358953151) (lf 1153035862943596552) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8781713106670514438158) (lf 13221798021)) (node (lf 128104984289445) (lf 139648916504696) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 7084369471799921393704) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 8855392028460266979400) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270329483274) (lf 3457393) (lf 130853024677926) (lf 9887797121270329483274)) (node (lf 61027123585063) (lf 927820693310636048) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434513) (lf 7822257251347178405932) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574767) (lf 950356288330924052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 878304192522305566) (lf 1153018272636338212) (lf 10134659219)) (node (lf 855784546461073558) (lf 7822239225953552613400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777815) (lf 1008916274136809518) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 1098994320709419076) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 86441664369572064459407374) (lf 1008913531129298998) (lf 1153052358302613552) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 819741997224280094) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 864793388137316410) (lf 1810645) (lf 1810645)) (node (lf 141303352131776) (lf 93467883945996) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1122313) (lf 3490125) (lf 17181081620) (lf 1122313)) (node (lf 837764100167843978) (lf 8264852992934283558928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302231115) (lf 7600923341861002149928) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 1144046255204073548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863667727) (lf 3539325) (lf 129754184122416) (lf 43433863667727)) (node (lf 62126769446953) (lf 711652307095502872) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 8855337969871575646252) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 14966718512) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 878304193193394216) (lf 1153049058962374692) (lf 954846693886673028)) (node (lf 532505) (lf 8265006119719660945432) (lf 532505) (lf 532505)) (node (lf 6510288969) (lf 1144030862041055278) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 107214866939962) (lf 8707800055974254477374) (lf 88255274378863047984037892)) (node (lf 1144019871287689374) (lf 9371765731446508404766) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9445746397716005191888) (lf 102262635069498) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293453) (lf 9002749775282748817420) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8707745985290935238668) (lf 1597573)) (node (lf 1035927981061849222) (lf 954873085252239432) (lf 1153051260938453072) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 9371846796239801221150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 927847081589702720) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3359067) (lf 1153019371074240532) (lf 92919001391241)) (node (lf 130303739125925) (lf 79172890640400) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8855446054063609479208) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 9127485448) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 134154378182736) (lf 44531361898509)) (node (lf 1466419) (lf 756688308335345688) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9372026947921477763116) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 1062972118612672548) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122707067016) (lf 1080971124496269356) (lf 9002812842170206535722) (lf 84122707067016)) (node (lf 16845856939) (lf 927825094175735832) (lf 16845856939) (lf 16845856939)) (node (lf 1007691) (lf 864791192066850870) (lf 1007691) (lf 1007691)) (node (lf 208914994790492) (lf 6493992579054663139336) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 127552879132686) (lf 4630618117)) (node (lf 7046766629) (lf 1080980469741125716) (lf 7046766629) (lf 7046766629)) (node (lf 15503777927) (lf 6715389554328785485864) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 1008911877701107776) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3228009) (lf 104464611000356) (lf 11476770955)) (node (lf 26941189349391) (lf 864770298393133072) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 1144008871808188460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 950373879980359692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559503) (lf 954870333587488792) (lf 7010528450110397169700) (lf 114910844559503)) (node (lf 958501) (lf 864774695634190360) (lf 958501) (lf 958501)) (node (lf 680007) (lf 102262634922030) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 1062972119552196658) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 10939727918) (lf 8707718983484380266544) (lf 12550627467)) (node (lf 35738356211743) (lf 774706000413687838) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 927841586850152502) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 9002650696090946486284) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 90169885884436) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 684626311284719632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 819747499211669544) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1080973869785677896) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3375481) (lf 97867943788586) (lf 95117487743115)) (node (lf 35737416622125) (lf 79172890886160) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 9371783753541599313964) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1062972117538930708) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 107212987531294) (lf 9002812838871671652388) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 9371765728147973521432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827015) (lf 116553870311470) (lf 1827015) (lf 1827015)) (node (lf 134706416615636) (lf 1062977062656868435) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 107214598504502) (lf 1153029268692303922) (lf 999903581552459918)) (node (lf 106115691405471) (lf 86866519244830) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 8855301948771138011194) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 107761535320076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 7674584206371291693076) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 756683907336044560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 864783495485456424) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 954876378753957966) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87420906365067) (lf 3441023) (lf 104465550524466) (lf 87420906365067)) (node (lf 91882494649641645491191848) (lf 7379409281792660979736) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085524113) (lf 954857684640301100) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 14161576004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 107213658980392) (lf 1153052357497307172) (lf 3691241495)) (node (lf 991257) (lf 900803493458673688) (lf 991257) (lf 991257)) (node (lf 5973286937) (lf 131949449314350) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 81372987424776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026915284316102818) (lf 900827140743299136) (lf 9003074061943710777406) (lf 1026915284316102818)) (node (lf 175926223028272) (lf 8855274911780210950174) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909264) (lf 8855392020763685584954) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375377) (lf 7010528436916257636364) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 9003056020057410568204) (lf 1597575)) (node (lf 22542605918217) (lf 1144024269602144328) (lf 9003074085033454960744) (lf 22542605918217)) (node (lf 954873085387358340) (lf 1144001175227039774) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8929278100447367282850) (lf 105561169952832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 9002947938064399990804) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 7822239221555506102288) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465358) (lf 9372026945722454507560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 950357387037261832) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 878288798956634136) (lf 134155988795496) (lf 44531361882121)) (node (lf 837769598262853778) (lf 6862963498122637312024) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 900819985864507438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 140752454975524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118757524684936) (lf 107214597963822) (lf 1153029268155433002) (lf 118757524684936)) (node (lf 9224227823600260169882) (lf 954846691940007960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 8265042165009354391606) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 6494001586253917896712) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 17181032462) (lf 10000343173)) (node (lf 57727649128457) (lf 1144030864524427348) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 8264916056523206393896) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 927851479636213832) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3195245) (lf 129753378816036) (lf 13624270987)) (node (lf 61027123601455) (lf 8855301925681393827856) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750412365) (lf 819749695282135084) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 140751649472524) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559497) (lf 107212585238552) (lf 1153014974101405732) (lf 114910844559497)) (node (lf 1499191) (lf 954846689523777560) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 954868679756480558) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 140752455090226) (lf 16577880243) (lf 16577880243))) (node (node (lf 1810581) (lf 837769597188259894) (lf 1153029268558086192) (lf 1810581)) (node (lf 69823350956063) (lf 7379472335485979164702) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 9371900852629469298742) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904033) (lf 6493920523659648335884) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 97866467393556) (lf 11208302727)) (node (lf 1400875) (lf 7379382255796850196496) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 837761894768394280) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1080977167783411788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988677) (lf 3187075) (lf 130853293113386) (lf 11610988677)) (node (lf 26941189333009) (lf 927820696129224720) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750363153) (lf 7822284272944942678060) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 11006533668) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704458261) (lf 1080971123556745246) (lf 1153025969217847332) (lf 5704458261)) (node (lf 450585) (lf 7822257240352062128152) (lf 450585) (lf 450585)) (node (lf 1630359) (lf 139646433067054) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 140753327775852) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 900827140340645946) (lf 8781695112063214223410) (lf 319523)) (node (lf 140200686117023) (lf 1144001175226794014) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 7600959380553625829434) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 130851279847436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 1153012774004375572) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 6715389541134645952528) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 8265042157312772997160) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 1080977168320561230) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124972175) (lf 13087211555) (lf 17181327410) (lf 113810124972175)) (node (lf 132503030833321) (lf 8264852997332330070040) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322158224) (lf 1144008871808434220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510992464) (lf 15839518828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 819749701120606252) (lf 1153019372282200102) (lf 12282175639)) (node (lf 34638576115755) (lf 8855337958876459368472) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 837769591349788726) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 91268592222216) (lf 8523833403) (lf 8523833403))) (node (node (lf 88858040197222780681601030) (lf 954868685058244672) (lf 8707800059272789360708) (lf 88858040197222780681601030)) (node (lf 17248559281) (lf 864777994974527518) (lf 17248559281) (lf 17248559281)) (node (lf 106994141370981130044981282) (lf 1008908579166224442) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3358995) (lf 1153014972490792972) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 1153018271025725452) (lf 90117)) (node (lf 127005875314855) (lf 1080971125838446656) (lf 9003083072441500418116) (lf 127005875314855)) (node (lf 1614019) (lf 864777997927317534) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 900825483691229248) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3490133) (lf 8560081965106489327636) (lf 92918464454791)) (node (lf 59926672416805) (lf 8855211853688846254096) (lf 59926672416805) (lf 59926672416805)) (node (lf 59929625468941) (lf 1008898681950797864) (lf 59929625468941) (lf 59929625468941)) (node (lf 1049465172316979368) (lf 9372026969911710318676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927820697673220230) (lf 819744752043212816) (lf 114362363281476) (lf 927820697673220230)) (node (lf 132503030800529) (lf 756688303369289752) (lf 132503030800529) (lf 132503030800529)) (node (lf 696403) (lf 8855392013067104190508) (lf 696403) (lf 696403)) (node (lf 141303419363565) (lf 1004399484933111844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159239) (lf 900814494413422636) (lf 6567833617236861780010) (lf 12282159239)) (node (lf 12819325107) (lf 1008889885857775640) (lf 12819325107) (lf 12819325107)) (node (lf 761931) (lf 9371783759039157452854) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 114358336749576) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3195179) (lf 1153002877996924942) (lf 1597587)) (node (lf 2751782921) (lf 131954482479180) (lf 1153052362329145452) (lf 2751782921)) (node (lf 5302198343) (lf 9371900839435329765406) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 927847084408291392) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 1153051256911921172) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 7084387473004291375120) (lf 11611185293) (lf 11611185293)) (node (lf 114912858267791) (lf 900814488306303020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 14966423564) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 878301993096364056) (lf 134156391448686) (lf 10035389090457605750796)) (node (lf 417829) (lf 7822194189957278826520) (lf 417829) (lf 417829)) (node (lf 9003002018649834406084) (lf 100063611633710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314353) (lf 1062946276331118640) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302683) (lf 13086851118) (lf 9003083058147849257002) (lf 1302683)) (node (lf 12886425772) (lf 1080947481506611224) (lf 12886425772) (lf 12886425772)) (node (lf 1827027) (lf 954863182198439990) (lf 1827027) (lf 1827027)) (node (lf 141304358985967) (lf 1153018270757289992) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 9002866869972572291086) (lf 13221601413)) (node (lf 97318121824393) (lf 1144037463741677664) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135164195684672269221896) (lf 1080956277062221864) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1144024264971223112) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3375473) (lf 96768163708966) (lf 42334217707533)) (node (lf 34637770743823) (lf 8855337954478412857360) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523123217) (lf 9371765739143089799212) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856929871) (lf 950349691261059092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936845489248239752) (lf 819744752982736926) (lf 8707655926492527198244) (lf 936845489248239752)) (node (lf 100617327796375) (lf 7084369463003828371480) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 109956263641134) (lf 1827033) (lf 1827033)) (node (lf 991349) (lf 950373883738456132) (lf 991349) (lf 991349))) (node (node (lf 10551960982613777399830) (lf 107214598144054) (lf 9003074054247129382960) (lf 10551960982613777399830)) (node (lf 69823216705583) (lf 8855211861385427648542) (lf 69823216705583) (lf 69823216705583)) (node (lf 761933) (lf 9372026953419035902006) (lf 761933) (lf 761933)) (node (lf 141304291786944) (lf 1153002877862707212) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 129752305074196) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 6346391609265000529936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 9371783751342576058408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1144030862041055308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3441021) (lf 107763951239216) (lf 43433863553039)) (node (lf 62126769446957) (lf 1080943083460100112) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 900814488574951468) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788374734) (lf 14161362986) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295441557) (lf 92369915854888) (lf 1153035864822644772) (lf 14295441557)) (node (lf 8120623145) (lf 864774696439644184) (lf 8120623145) (lf 8120623145)) (node (lf 5973385289) (lf 1008922871206674478) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 140753864745076) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 1008913531397734458) (lf 1153052358436831282) (lf 1466531)) (node (lf 864796144299327646) (lf 7822239229252087496734) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 954865381221695546) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 6567779557548658819084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1153019370537369612) (lf 1138821)) (node (lf 1035927981128999074) (lf 109962102145096) (lf 9003056057440805912656) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 7822320294045380313118) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 8855337980866691924032) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3424599) (lf 1153018271562596372) (lf 92918464454789)) (node (lf 11879686315) (lf 837748699420803088) (lf 11879686315) (lf 11879686315)) (node (lf 100344827939109294114947084) (lf 927833890268758056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 1144046255204139120) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 900827137522073616) (lf 17181474884) (lf 1187857)) (node (lf 1080961228892078224) (lf 7600815246673852039192) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728707) (lf 1008900882584829996) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1004407181514620964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573011789929414664) (lf 954857689941966892) (lf 1153018273038991402) (lf 10330573011789929414664)) (node (lf 12550824091) (lf 7822347312344609701912) (lf 12550824091) (lf 12550824091)) (node (lf 680011) (lf 7822284278442500816950) (lf 680011) (lf 680011)) (node (lf 208915397509212) (lf 134149546344456) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 96766553096206) (lf 1409359877)) (node (lf 26940786647049) (lf 1008919579315667022) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 9372026940224896368670) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 954868682172563520) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3342691) (lf 93469494558756) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 837748703581650960) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1008900880973807660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 950363984375562252) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697059469) (lf 900827138058944536) (lf 8560036937906308562980) (lf 114908697059469)) (node (lf 7852154917) (lf 9371720692151699734552) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 954865381221548078) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 950367285460631602) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579283) (lf 123156241842222) (lf 9002812845468741419056) (lf 10671579283)) (node (lf 35738356244511) (lf 756691601904173086) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 1144014369366573110) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 9003056017858387312648) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 9003074035555431710734) (lf 1006706695)) (node (lf 128104447385737) (lf 139651063988344) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 819747496258879528) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 954873080219074632) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 134151559610406) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 954842291477512208) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 8264979109117012951084) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 950367283447365652) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 7674647265562168016932) (lf 12013707411)) (node (lf 1107989974220161190) (lf 8264961083723387158552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728711) (lf 1080973869248479278) (lf 1728711) (lf 1728711)) (node (lf 16443654372) (lf 140751649931332) (lf 16443654372) (lf 16443654372))) (node (node (lf 105014032031887) (lf 1080963977066709046) (lf 1153055656837546032) (lf 105014032031887)) (node (lf 69823216672799) (lf 837756396002197534) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 7600923351756606799930) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 96766418878476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 6272631656766815633428) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 8855148803294062952464) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181279307) (lf 7822284270745919422504) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 139646433427532) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81604190059559036492267526) (lf 3359103) (lf 130853695766576) (lf 81604190059559036492267526)) (node (lf 62125695639569) (lf 6715326495137909162008) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573265) (lf 900814491527741484) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 14966734898) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 878307491728326696) (lf 9003074047650059616292) (lf 1237015)) (node (lf 991297) (lf 8855301930079440338968) (lf 991297) (lf 991297)) (node (lf 8120967257) (lf 1080987063388209198) (lf 8120967257) (lf 8120967257)) (node (lf 1144050111280365750) (lf 8707493781512778776584) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 95119098552453) (lf 1144016570873266234) (lf 8707908142365311565886) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 7084387480700872769566) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 1144016568389828666) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326221) (lf 1153011673955860492) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1153029266142167052) (lf 1138823)) (node (lf 1384489) (lf 1008916280780783688) (lf 9003083079038570184784) (lf 1384489)) (node (lf 125908377215173) (lf 954849988058906654) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 954868679756578880) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3391835) (lf 9002866873271107174420) (lf 110511187435657)) (node (lf 11611234445) (lf 1143993478645399568) (lf 11611234445) (lf 11611234445)) (node (lf 61028331806735) (lf 1008898683561574440) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 14161084424) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 107212048367632) (lf 17181573200) (lf 26939175854089)) (node (lf 3959873587) (lf 9371702677753190219800) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1144008871808794668) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 1098994318561935396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972861642219094152) (lf 94568939716652) (lf 1153019372550635562) (lf 972861642219094152)) (node (lf 105015911211163) (lf 9371873814539030609944) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 900819986133090358) (lf 614427) (lf 614427)) (node (lf 2089087) (lf 8560027915313891016712) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 129751902421006) (lf 4630683653)) (node (lf 57727112224777) (lf 1080980471888609364) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 6862963506918730334248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1080969471739166784) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3309929) (lf 107763145932836) (lf 13624254603)) (node (lf 61026184060971) (lf 7600923328666862616592) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 6863008545114027376684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1044951121422778380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 1008913529116033048) (lf 7231889378995314442276) (lf 97316510998665)) (node (lf 958485) (lf 900803493190025240) (lf 958485) (lf 958485)) (node (lf 974931) (lf 1144016568389681198) (lf 974931) (lf 974931)) (node (lf 16577896691) (lf 1098994319501459506) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269909) (lf 13087211566) (lf 9002866888664269963312) (lf 1269909)) (node (lf 69823350956087) (lf 6715389548831227346974) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 8265096208204882935862) (lf 2056347) (lf 2056347)) (node (lf 9445881521099197104318) (lf 81373255860236) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 91269397528596) (lf 2617368583)) (node (lf 1044928033423917192) (lf 6715299469142098378768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 9371765736944066543656) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1144024264971583560) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3408249) (lf 107763548586026) (lf 11610988683)) (node (lf 26941189365777) (lf 1143993478645645328) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 7379562415175108132908) (lf 53331750395921) (lf 53331750395921)) (node (lf 110620845065368920025317422) (lf 1099000914557960212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 954870333990141982) (lf 1153019372147982372) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7084387477402337886232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 123151745384494) (lf 2023647) (lf 2023647)) (node (lf 16443539668) (lf 1062977069569114216) (lf 16443539668) (lf 16443539668))) (node (node (lf 999903581552427150) (lf 1144014371850010678) (lf 8560226096787239862322) (lf 999903581552427150)) (node (lf 140200686117051) (lf 954849988058660894) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 864793391090106426) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 114358605185036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 8707601874500905631764) (lf 40134926016521)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 900812289551695912) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404841) (lf 9371900865823608832078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113809185431691) (lf 3473791) (lf 107764085456946) (lf 113809185431691)) (node (lf 91882494582086001678942224) (lf 711652309108768792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178546321) (lf 1008900880974053420) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 14161674320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 1144006675268616232) (lf 1153055656032239652) (lf 10268893331)) (node (lf 8120705049) (lf 7600959361861928157208) (lf 8120705049) (lf 8120705049)) (node (lf 8120901657) (lf 1144046255204073518) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 6272559592575707807752) (lf 2056315) (lf 2056315))) (node (node (lf 8412490009117514285188) (lf 105564055633984) (lf 1153051259730493502) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 837756400163045406) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 954865383637680186) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 8560054939110678544396) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1153049057351761932) (lf 1204363)) (node (lf 57727112241189) (lf 113262784528460) (lf 1153051262549065832) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 7822347315643144585246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1144019866924712000) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 1153035863748902932) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 8264961079325340647440) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 1144006672785539112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1062965519663857672) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 17181769832) (lf 44533509398541)) (node (lf 1089973376620322978) (lf 7084324427007554584600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 100060658843694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1004399485067329574) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118757524668552) (lf 107214866432046) (lf 1153035865225297962) (lf 118757524668552)) (node (lf 12953542829) (lf 9371900836136794882072) (lf 12953542829) (lf 12953542829)) (node (lf 1810643) (lf 8855337975369133785142) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 8560036922513145774088) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 9002776797980024717326) (lf 11074084997)) (node (lf 7046766601) (lf 1144030866671910996) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 8855211866882985787432) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 954873077803089992) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3309933) (lf 130852890460196) (lf 11476885643)) (node (lf 61026184060943) (lf 864770301345923088) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 7600878308063751618604) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957302050988) (lf 140752454778892) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 792713258540826760) (lf 1144003925751349272) (lf 6567833613938326896676) (lf 792713258540826760)) (node (lf 4228309043) (lf 1008889885857529880) (lf 4228309043) (lf 4228309043)) (node (lf 581655) (lf 1008911876090232878) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1062972120357503038) (lf 16846315699) (lf 16846315699))) (node (node (lf 1810573) (lf 878304194132918326) (lf 1153035865627951152) (lf 1810573)) (node (lf 34638576148527) (lf 774706002426953758) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904001) (lf 6567707499954620760076) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 104463537258516) (lf 13355786375)) (node (lf 32438747504683) (lf 684626313297985552) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 7822257249148155150376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 113257751363660) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3219847) (lf 134151828045866) (lf 774698310208405636)) (node (lf 35737416622097) (lf 8855391997673941401616) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843385361) (lf 8265006130714777223212) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 14161313828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876947) (lf 89620801847326) (lf 8781532974780047196196) (lf 10268876947)) (node (lf 991287) (lf 8264979098121896673304) (lf 991287) (lf 991287)) (node (lf 2023575) (lf 954876376337989678) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 140753327874156) (lf 8523800691) (lf 8523800691))) (node (node (lf 352291) (lf 102265520750650) (lf 9003056040948131495986) (lf 352291)) (node (lf 105015911309471) (lf 6863008537417445982238) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 7822320309438543102010) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 134149814779916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 6494019607249497178132) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 7084324422609508073488) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 8855337967672552390696) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1144027563506466894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955787) (lf 878285499884830736) (lf 107764890763326) (lf 113810124955787)) (node (lf 106114751766673) (lf 8855148807692109463576) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 8265069181109560524844) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488510795824) (lf 2097235) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546515) (lf 878301994438541356) (lf 1153029267886997542) (lf 10671546515)) (node (lf 67623924949035) (lf 900803496411463704) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101272265) (lf 7822257256844736544822) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 93467615510536) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120685952419553314) (lf 954870336271843392) (lf 9002947964452679057476) (lf 88859811120685952419553314)) (node (lf 140750441922736) (lf 7600923336363444011038) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892581) (lf 9371954898024021098554) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 6567833600744187363340) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 8560090967907697573900) (lf 90119)) (node (lf 127004935774343) (lf 105564055994432) (lf 1153052359644790852) (lf 127004935774343)) (node (lf 1630403) (lf 9371810767442782191646) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 7600959383852160712768) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3539285) (lf 8707655917696434176020) (lf 92919001325703)) (node (lf 59926672416781) (lf 774698308798349328) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 1080956277062467624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110232232) (lf 1144030862041350228) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 927828394321764490) (lf 878301992559493136) (lf 127556503011396) (lf 927828394321764490)) (node (lf 132504104607889) (lf 6862945483724127797272) (lf 132504104607889) (lf 132504104607889)) (node (lf 942163) (lf 954857687056285740) (lf 942163) (lf 942163)) (node (lf 132507192107217) (lf 950357388916310052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 94568939356204) (lf 7010555475006696325162) (lf 6715326495144419672198)) (node (lf 12819325099) (lf 1080947480969445400) (lf 12819325099) (lf 12819325099)) (node (lf 1007709) (lf 7379562420672666271798) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 127552476479496) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 90169483231246) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 13087211596) (lf 1153055660864077932) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 8855446048566051340318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 9371873836529263165504) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3539297) (lf 1153052356423565332) (lf 1138699)) (node (lf 15906218149) (lf 7379535378184181071888) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967695) (lf 94563100639276) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 950349690724188172) (lf 7584194637) (lf 7584194637))) (node (node (lf 10035389090457605750792) (lf 878304192119652376) (lf 17181818990) (lf 10035389090457605750792)) (node (lf 417813) (lf 8264916047727113371672) (lf 417813) (lf 417813)) (node (lf 8117540287063797563540) (lf 1144014369366392878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 1098994319367241776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 113262784528430) (lf 1153055656434892842) (lf 1269907)) (node (lf 1564735) (lf 9372026936926361485336) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1008906378532192310) (lf 1827019) (lf 1827019)) (node (lf 141304358985919) (lf 1153019370268934152) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 9003056021156922195982) (lf 11074183301)) (node (lf 128104447402121) (lf 131954482544752) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 92367030173736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 927851482454802504) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 107763280150566) (lf 9887652990688889487364)) (node (lf 61027123585067) (lf 900799098364952592) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192783) (lf 7379535393577343860780) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897103) (lf 1004392886789505044) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422724115) (lf 878301993499017246) (lf 8781442902787499622436) (lf 3422724115)) (node (lf 105015642742935) (lf 7379517368183718068248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 927851479636181038) (lf 1777863) (lf 1777863)) (node (lf 8121131093) (lf 1062957271447396420) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399822) (lf 927841589735833654) (lf 1153051258790969392) (lf 10551960982613777399822)) (node (lf 69823216705567) (lf 774706005379743774) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 1144014369366933558) (lf 15101305045) (lf 15101305045)) (node (lf 141304291655872) (lf 90169349013516) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 130851816718356) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 7084261372214724771856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 7379562412976084877352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 1080987063388209228) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 43432789794827) (lf 3473789) (lf 114361021104176) (lf 43432789794827)) (node (lf 62125695672337) (lf 1143993478646005776) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 7600959372857044434988) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788341966) (lf 14966669354) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108257235077) (lf 107213658374184) (lf 8707908128071660404772) (lf 117108257235077)) (node (lf 8120623129) (lf 7600923333064909127704) (lf 8120623129) (lf 8120623129)) (node (lf 8120901717) (lf 1080980466318344238) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 5460866824533992112136) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351717) (lf 1080971125435793466) (lf 1153055656971763762) (lf 1351717)) (node (lf 1144019871287689398) (lf 8855256897381701435422) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457315920) (lf 1008908577555447866) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 8707601870102859120652) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 8560145011103226118156) (lf 1204357)) (node (lf 1035920284480454790) (lf 109964249628744) (lf 1153049061915164752) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 8855337962174994251806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 900825486644019264) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3473751) (lf 8707664924895688933396) (lf 92919001325701)) (node (lf 11611234469) (lf 864770297587679248) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939107644646129676) (lf 954855488033030184) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 950336496316022792) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 107212048007184) (lf 127557308317776) (lf 9346855575561)) (node (lf 1080969475564863632) (lf 8264898033328603856920) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1990867) (lf 9371954890327439704108) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 1044957720103157796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 954870334929666092) (lf 8560090984400371990570) (lf 84122774184073)) (node (lf 16845856947) (lf 8265069170114444247064) (lf 16845856947) (lf 16845856947)) (node (lf 1007699) (lf 8265006136212335362102) (lf 1007699) (lf 1007699)) (node (lf 208915397443676) (lf 17180983304) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 107761669537806) (lf 4630585349)) (node (lf 57727649128485) (lf 113262784872526) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 1144001175227400222) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 9371900858127027437632) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3178857) (lf 96768029491236) (lf 9597722763)) (node (lf 26941189349415) (lf 9371783738148436525072) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 1080958476085477420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 1004407179904008204) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316511015049) (lf 89620398833688) (lf 6494019616045590200356) (lf 97316511015049)) (node (lf 7852154901) (lf 819738698689396760) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 1008908577555300398) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 1044951123972915250) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579275) (lf 123158389325870) (lf 1153019372953288752) (lf 10671579275)) (node (lf 69823350956091) (lf 8855193846986918133790) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 8265069186607118663734) (lf 1728667) (lf 1728667)) (node (lf 140204578824383) (lf 1153055654153191432) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1153051256509267982) (lf 1543577607)) (node (lf 792726454291169416) (lf 5829855753602429288464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035271) (lf 7600878305864728363048) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9371900862525073948744) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483268) (lf 3506545) (lf 17181229094) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1008885487811264528) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 8855274919476792344620) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 1044951121959649300) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 878307491057238046) (lf 8707664933691781955620) (lf 12013723795)) (node (lf 1107989974220161174) (lf 8855256894083166552088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023635) (lf 109959216431150) (lf 2023635) (lf 2023635)) (node (lf 16443654356) (lf 1062965524495695952) (lf 16443654356) (lf 16443654356))) (node (node (lf 999886538786652302) (lf 1080971125167358006) (lf 1153025970157371442) (lf 999886538786652302)) (node (lf 69823216607263) (lf 864777994169073694) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 7822284280641524072506) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 97865930522636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 6493992585651732906004) (lf 40133315338247)) (node (lf 1053936882281627786) (lf 711647914015047696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996939) (lf 8265006128515753967656) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 8265096221399022469198) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81605370651179753903570950) (lf 3383707) (lf 134152230699056) (lf 81605370651179753903570950)) (node (lf 62126769446929) (lf 6862900447727854010392) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595473) (lf 9371846803936382615596) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 14161526846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 107213658619944) (lf 1153051257985663012) (lf 2080579607)) (node (lf 335897) (lf 864774699392434200) (lf 335897) (lf 335897)) (node (lf 6510288921) (lf 123153356161070) (lf 6510288921) (lf 6510288921)) (node (lf 8121147497) (lf 78074452492296) (lf 8121147497) (lf 8121147497))) (node (node (lf 125905692598437) (lf 1144021520219095098) (lf 9003056047545201262654) (lf 125905692598437)) (node (lf 1581121) (lf 837756397210255390) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 927843785873408058) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 6494019602851450667020) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1153035863212032012) (lf 1204359)) (node (lf 26940786663461) (lf 1080973874818842696) (lf 1153052360450097232) (lf 26940786663461)) (node (lf 117111478853765) (lf 1008893184392658974) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1008911876090331200) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3490139) (lf 1153025968144105492) (lf 110512261177481)) (node (lf 15906218155) (lf 6863008529720864587792) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465414) (lf 9371954888128416448552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1004392885984198664) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 1144021517400522768) (lf 129757942218856) (lf 44533509398543)) (node (lf 63225610002451) (lf 774702701878804504) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135043605) (lf 837769590141796398) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1099000915631702052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118757524684948) (lf 107213927415852) (lf 9002866885365735079978) (lf 118757524684948)) (node (lf 138001528610987) (lf 8265096191712208519192) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 7600959378354602573878) (lf 1007643) (lf 1007643)) (node (lf 69826975227967) (lf 8707601867903835865096) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 130851414065166) (lf 4630814725)) (node (lf 3288670217) (lf 116559172272212) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 7084324435803647606824) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9372026958916594040896) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3342697) (lf 114360215797796) (lf 10403045515)) (node (lf 26941189316623) (lf 7822284257551779889168) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 131957302051044) (lf 1062965519932293132) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114908697043081) (lf 1080971123154092056) (lf 8707628904894762926116) (lf 114908697043081)) (node (lf 7852040213) (lf 83567984361496) (lf 7852040213) (lf 7852040213)) (node (lf 679959) (lf 105558217064494) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 1099000916571226162) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269901) (lf 139648916504622) (lf 1153025970023153712) (lf 1269901)) (node (lf 35738356146207) (lf 6862963501421172195358) (lf 35738356146207) (lf 35738356146207)) (node (lf 9224371956932425629850) (lf 8855392018564662329398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881518900173848766) (lf 6051198665889813790732) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 93468420816916) (lf 9597689991)) (node (lf 1044931881915957384) (lf 6862873421732043227152) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455598217) (lf 7084387486198430908456) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 954876376337989708) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940485) (lf 3424633) (lf 127554758180906) (lf 9731940485)) (node (lf 62125695688749) (lf 8265069165716397735952) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 864785691555921964) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 140751649538068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677893651) (lf 1008913529518686238) (lf 8560145024297365651492) (lf 1677893651)) (node (lf 532535) (lf 7379535382582227583000) (lf 532535) (lf 532535)) (node (lf 1826967) (lf 131948912148526) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 1099008059235991635) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 8781587025672157134898) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1008893184392413214) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 9371810782835944980538) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 127552744914956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3539279) (lf 9002749779680795328532) (lf 40134926082057)) (node (lf 26941055131685) (lf 756683910288834576) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576127045770) (lf 7600959370658021179432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108608430249) (lf 8855446074954330406990) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365063) (lf 3506559) (lf 129754318340146) (lf 87420906365063)) (node (lf 91882494649641645356941328) (lf 7600770210677578252312) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132506252353681) (lf 1080958476085723180) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 15570985064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 94568939110444) (lf 8560081975002093977638) (lf 10671562903)) (node (lf 8120508441) (lf 7822320290746845429784) (lf 8120508441) (lf 8120508441)) (node (lf 15101272277) (lf 139646433427502) (lf 15101272277) (lf 15101272277)) (node (lf 1040507) (lf 1153002877594271752) (lf 1040507) (lf 1040507))) (node (node (lf 1026913085091496068) (lf 107215269232704) (lf 9003083069142965534782) (lf 1026913085091496068)) (node (lf 17248559295) (lf 9371783745845017919518) (lf 17248559295) (lf 17248559295)) (node (lf 876645) (lf 9371900854828492554298) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8707628891700623392780) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 9003074034455920082956) (lf 1335435)) (node (lf 3288670247) (lf 116559171977292) (lf 9003083092232709718120) (lf 3288670247)) (node (lf 8412670170696942895236) (lf 927828392710619166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 7822347334334842257472) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 9003056024455457079316) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 8855256889685120040976) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 819749693805674540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 140751649439752) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 878296495538143256) (lf 130857722298476) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 7379472332187444281368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 927841584031383598) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347121) (lf 950357389721616432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 107215269134382) (lf 9003056036550084984874) (lf 1269787)) (node (lf 1581243) (lf 8855446045267516456984) (lf 1581243) (lf 1581243)) (node (lf 1810635) (lf 900819989085880374) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 8560081958509419560968) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7010555459613533536270) (lf 13221568645)) (node (lf 97318121824421) (lf 1080987068958376032) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 774711502937882664) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1008916274136842312) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3342701) (lf 134151425392676) (lf 13624500363)) (node (lf 34637770743847) (lf 9371810759746200797200) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 7822239236948668891180) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307833233580) (lf 1098956382189281294) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936828446616682632) (lf 1144021517937393688) (lf 7231916400593078714404) (lf 936828446616682632)) (node (lf 3691405351) (lf 1080947480969199640) (lf 3691405351) (lf 3691405351)) (node (lf 974871) (lf 1080969471201902638) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 1098994320306765886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120956615032972) (lf 878307492667850806) (lf 8707908134668730171440) (lf 120956615032972)) (node (lf 34638576148511) (lf 7600833264370896437278) (lf 34638576148511) (lf 34638576148511)) (node (lf 794717) (lf 1008906380142968886) (lf 794717) (lf 794717)) (node (lf 141304358772929) (lf 7674512144379207122956) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 107762072190996) (lf 10134610055)) (node (lf 25841543503883) (lf 8264825971336519286800) (lf 25841543503883) (lf 25841543503883)) (node (lf 7969930299079227113608) (lf 8264979106917989695528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1008922871206674508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3375485) (lf 17181261866) (lf 1171471)) (node (lf 62126769446959) (lf 954842293893496848) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 8855301941074556616748) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 11006631972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 107212987891742) (lf 1153029267752779812) (lf 117108257235091)) (node (lf 4362526745) (lf 8855274908481676066840) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002143725928598) (lf 1008919572671741998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7986896951) (lf 140753863868499) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 107214866579514) (lf 1153049059901898802) (lf 1351843)) (node (lf 140200551866551) (lf 7084369466302363254814) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 8855337977568157040698) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 17181016076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 8707628896098669903892) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 7379472327789397770256) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 9371846801737359360040) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 8855446078252865290324) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 878288798419763216) (lf 129755123646526) (lf 113810124955783)) (node (lf 132503030833297) (lf 711652312061558808) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 8855364991469339918380) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488242360368) (lf 2097363) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 878304193461829676) (lf 1153035864956862502) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 9371846792941266337816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272217) (lf 8264979114614571089974) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 96766150443016) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 1153035866970128452) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 7822284265248361283614) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1080966173204283450) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 7231916387398939181068) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8707664920497642422284) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 107215269593152) (lf 1153055658179723332) (lf 127005875298439)) (node (lf 1663171) (lf 900806791993557022) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 7822320312737077985344) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3359063) (lf 8781442893991406600212) (lf 110511187370119)) (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 1144006672785178664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992018976014504) (lf 1080987063925211232) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927828394321764486) (lf 878304191582781456) (lf 129755526299716) (lf 927828394321764486)) (node (lf 864788446778294416) (lf 7084306412609045069848) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679955) (lf 9371900847131911159852) (lf 679955) (lf 679955)) (node (lf 132507192107185) (lf 1004400584444756004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 107213927055404) (lf 8707655929791062081578) (lf 1253401)) (node (lf 16845889723) (lf 83570937397272) (lf 16845889723) (lf 16845889723)) (node (lf 761883) (lf 864791189114060854) (lf 761883) (lf 761883)) (node (lf 1711434936395595868) (lf 129751499767816) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1089541) (lf 3309867) (lf 91268994875406) (lf 1089541)) (node (lf 57727112241161) (lf 139651063988300) (lf 1153055660998295662) (lf 57727112241161)) (node (lf 13893181639) (lf 1008893186003435550) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 8265096213702441074752) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3162467) (lf 1153055654958497812) (lf 1006739467)) (node (lf 130303739076749) (lf 7822257235954015617040) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 927836086473179180) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 1004392886252634124) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 864780748853870616) (lf 17181868148) (lf 79724190736521)) (node (lf 958515) (lf 8855211858086892765208) (lf 958515) (lf 958515)) (node (lf 9003002018649834406036) (lf 864793387331960878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419117745) (lf 140751649767472) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 116559171977262) (lf 8560090987698906873904) (lf 1269899)) (node (lf 35738356244535) (lf 1143997876692516888) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1080963973643862070) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 8560172030501967134728) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 1153049057485979662) (lf 13221666949)) (node (lf 97318121808009) (lf 1144046259834699888) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 1144006672784932904) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 8265096218100487585864) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 129753513033766) (lf 9887797105876965343236)) (node (lf 61026049810447) (lf 9371846788543219826704) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412305) (lf 837764093791649836) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 950350790772703252) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82814444134824463330082835) (lf 837759151492251678) (lf 9002803831672416895012) (lf 82814444134824463330082835)) (node (lf 135802505322663) (lf 819738700165857304) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 954873077803057198) (lf 2023641) (lf 2023641)) (node (lf 958549) (lf 1062965523690389572) (lf 958549) (lf 958549))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 9003083061446384140336) (lf 10551960982613777367054)) (node (lf 34638307647519) (lf 9371720695450234617886) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843421) (lf 7379562422871689527354) (lf 1843421) (lf 1843421)) (node (lf 1157564758318907584) (lf 91268860657676) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 134150351650836) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 7822131135164449013776) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 864783492532666408) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 131949449314380) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789794823) (lf 3506557) (lf 127555160834096) (lf 43432789794823)) (node (lf 35737416572945) (lf 6346391613663047041048) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 8265042159511796252716) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144045712696983758) (lf 14161412144) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408773) (lf 819747502097350696) (lf 8781695104366632828964) (lf 14295408773)) (node (lf 532521) (lf 7822284261949826400280) (lf 532521) (lf 532521)) (node (lf 5973385241) (lf 116556286296110) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 76974940848136) (lf 17114783927) (lf 17114783927))) (node (node (lf 3020234789) (lf 102265521111098) (lf 8560172060188781084734) (lf 3020234789)) (node (lf 9371810785588751548574) (lf 819742001653530654) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345441489) (lf 1080966172667117626) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244301) (lf 8781388846397831544844) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8560172032700990390284) (lf 1335429)) (node (lf 8486322021408760414342) (lf 927851487487967304) (lf 9003074071839315427408) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 900806794946347038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 9371846814931498893376) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3490135) (lf 9002812830075578630164) (lf 110511187370117)) (node (lf 95119232770189) (lf 1008885487811018768) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 9371900844932887904296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 950340894362599432) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 129756331606096) (lf 26939175854093)) (node (lf 1080969475564830864) (lf 8855193843688383250456) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1728659) (lf 1080958476622889004) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1062965521542905892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119307280490633) (lf 1080958479508570156) (lf 8707664936990316838954) (lf 119307280490633)) (node (lf 12550758555) (lf 8855364980474223640600) (lf 12550758555) (lf 12550758555)) (node (lf 679963) (lf 8855301946572114755638) (lf 679963) (lf 679963)) (node (lf 1711434936395595868) (lf 6125057697579801018376) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 114358739402766) (lf 2483134469)) (node (lf 2751766537) (lf 1008922877850550356) (lf 2751766537) (lf 2751766537)) (node (lf 13893165191) (lf 774711497971826728) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 8855446067257749012544) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3211625) (lf 97867541135396) (lf 10403029131)) (node (lf 34637904994347) (lf 7379562399781945344016) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297806) (lf 94566053429292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 950367282910494732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059465) (lf 107212584878104) (lf 6567806592340562624548) (lf 114908697059465)) (node (lf 303125) (lf 837753097467314200) (lf 303125) (lf 303125)) (node (lf 729111) (lf 1080966172666970158) (lf 729111) (lf 729111)) (node (lf 9445818463007429755056) (lf 1062965522482430002) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550660251) (lf 131954482479150) (lf 7231979457584931782704) (lf 12550660251)) (node (lf 35738356211759) (lf 756691606870229022) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 8855364996966898057270) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 78074720927756) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 1153055654555844622) (lf 2617319431)) (node (lf 1044931881915957412) (lf 6346364587667236257808) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455614601) (lf 8855256902879259574312) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8855446071655795523656) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940491) (lf 3252619) (lf 96768432144426) (lf 9731940491)) (node (lf 26941189365801) (lf 1080943082922934288) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388905489) (lf 837764096744439852) (lf 44535388905489) (lf 44535388905489)) (node (lf 110621361578709332567834702) (lf 1062965520469164052) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013756563) (lf 900827138461597726) (lf 8781451909986754379812) (lf 12013756563)) (node (lf 1107986125593821334) (lf 819738703118647320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 1144024264971190318) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 140751650029648) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459926) (lf 100066497855542) (lf 8560172053591711318066) (lf 999903581552459926)) (node (lf 106115691405495) (lf 900806791724908574) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 8265006138411358617658) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 104463000387596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 6567779561946705330196) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 9371657637358869921808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 8855301938875533361192) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205353373736) (lf 8855392031758801862734) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 17181311024) (lf 81605370723237347941498886)) (node (lf 91880723694654925561987088) (lf 7084261376612771282968) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353737) (lf 927836086473424940) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 14966833214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691192343) (lf 92369916461096) (lf 9003083054849314373668) (lf 3691192343)) (node (lf 991273) (lf 9371810764144247308312) (lf 991273) (lf 991273)) (node (lf 8120901705) (lf 1144037459110920238) (lf 8120901705) (lf 8120901705)) (node (lf 8121131113) (lf 9002650693891923230728) (lf 8121131113) (lf 8121131113))) (node (node (lf 774711505958748292) (lf 900825489529700416) (lf 8781713133058793504830) (lf 774711505958748292)) (node (lf 4362592305) (lf 8264979101420431556638) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942032) (lf 8265096210403906191418) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 6567806579146423091212) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 8781695091172493295628) (lf 1335431)) (node (lf 2751782949) (lf 109964249989192) (lf 1153055658985029712) (lf 2751782949)) (node (lf 1026937276696404162) (lf 86869472280606) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1597603) (lf 1080969471202000960) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3318163) (lf 1153029266679037972) (lf 110512261243017)) (node (lf 130303739125901) (lf 7084369458605781860368) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 1080956277599633448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1004399483054063624) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 734173610880778264) (lf 130857453863016) (lf 26939175837705)) (node (lf 133603213631667) (lf 6715389545532692463640) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 864791188308672558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 140751649669156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972861642219094152) (lf 100066497314862) (lf 8560172049193664806954) (lf 972861642219094152)) (node (lf 138001260109995) (lf 8855392002071987912728) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 7822320307239519846454) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 1153011673687425032) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 134149948997646) (lf 9463472261)) (node (lf 7046832169) (lf 116561319755860) (lf 7046832169) (lf 7046832169)) (node (lf 57729796874309) (lf 7822194198753371848744) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1144019866925072448) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3178861) (lf 127554355527716) (lf 11476787339)) (node (lf 61026184060967) (lf 8265006115321614434320) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 7379517379178834346028) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152620) (lf 1098994316951322636) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559501) (lf 89620399194136) (lf 9002776810074652622884) (lf 114910844559501)) (node (lf 1387172460260261908) (lf 927825091356901400) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 778263) (lf 927847081589604398) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 140751649783858) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220749) (lf 139651063988270) (lf 9002893910262034235440) (lf 1220749)) (node (lf 69823350956079) (lf 7084324430306089467934) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 954863184614424630) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 6272559594774731063308) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 96766955749396) (lf 10134560903)) (node (lf 1044931881915941000) (lf 7084234350616960499728) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668971721) (lf 7379535391378320605224) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1008919572671742028) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 3449251) (lf 129753781469226) (lf 11611021453)) (node (lf 35737416622121) (lf 8855364976076177129488) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 7600923344060025405484) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 140752454844436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074131) (lf 1080953531370700830) (lf 9002866882067200196644) (lf 46730922074131)) (node (lf 450601) (lf 837753098675372056) (lf 450601) (lf 450601)) (node (lf 2023623) (lf 8053686318) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 1099008065611399276) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 878307492936286266) (lf 1153035865762168882) (lf 303139)) (node (lf 140200686117047) (lf 86869472034846) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 900822185156345914) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 129751768203276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 1153011674492731412) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 774698303832293392) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7822320299542938452008) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 1008919574282502222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113809185431687) (lf 3539327) (lf 134152364916786) (lf 113809185431687)) (node (lf 97318390276241) (lf 7822131139562495524888) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670280) (lf 94566053675052) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 15839420524) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 107213926809644) (lf 8560090982201348735014) (lf 10268893319)) (node (lf 1531963) (lf 8265042148516679974936) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 7084387493895012302902) (lf 14564368585) (lf 14564368585)) (node (lf 1007675) (lf 90169080578056) (lf 1007675) (lf 1007675))) (node (node (lf 1026915284114751620) (lf 927848738507571264) (lf 1153055657777070142) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 7379562407478526738462) (lf 141300197744817) (lf 141300197744817)) (node (lf 876647) (lf 8855446063959214129210) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 9002776796880513089548) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1153051256375050252) (lf 1597579)) (node (lf 26940786663433) (lf 116561319460940) (lf 1153052362060709992) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 8855392005370522796062) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 8265069192104676802624) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3473761) (lf 1153049057888632852) (lf 7379454317793297612932)) (node (lf 11879686285) (lf 819734305072136208) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300559) (lf 837764092583591980) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 950340894631034892) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 107212584632344) (lf 134156257230956) (lf 10035389073414974177288)) (node (lf 1089973376418857106) (lf 774702703892070424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704738771093) (lf 954863182198259758) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057660081) (lf 1004400585250062384) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959676955) (lf 109962102112302) (lf 9003074050948594499626) (lf 3959676955)) (node (lf 1532077) (lf 1008889887468552216) (lf 1532077) (lf 1532077)) (node (lf 2056413) (lf 9371846809433940754486) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 8707655911099364409352) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 9002803819577788989454) (lf 10000375941)) (node (lf 92919941079177) (lf 123156242038880) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9371720700947792756776) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1080973869248512072) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 17181212708) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 900799095412162576) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 8264961094718503436332) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302001836) (lf 140747018493966) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 936845489248256140) (lf 89620801241118) (lf 7674638258362913259556) (lf 936845489248256140)) (node (lf 105015642841255) (lf 83570937151512) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 105561169854510) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 1099000917376532542) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 900827140072210486) (lf 9003056039848619868208) (lf 1302559)) (node (lf 69823216705591) (lf 7822194193255813709854) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 8707529812508821061644) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 114359142055956) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 684626316250775568) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560226109437932765320) (lf 8855274917277769089064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1080980466318344268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3391869) (lf 97868346441776) (lf 25840603766799)) (node (lf 62125695688721) (lf 8855446040869469945872) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298487368) (lf 864785694508711980) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788374758) (lf 14966620196) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295408787) (lf 1144003926154002462) (lf 8781587017975575740452) (lf 14295408787)) (node (lf 8120705079) (lf 837753101628162072) (lf 8120705079) (lf 8120705079)) (node (lf 1777753) (lf 1080977167783411758) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 140753864646772) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368227) (lf 927848738104918074) (lf 9003074055346641010738) (lf 1368227)) (node (lf 140200551866527) (lf 7379517371482252951582) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 900822188109135930) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 6272631652368769122316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 1153014973027663892) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 774698305845559312) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 927833887450169384) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 1008922872817385556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 711647915559436422) (lf 89619861717008) (lf 134153170223166) (lf 711647915559436422)) (node (lf 106114751733905) (lf 9371657641756916432920) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 927836089292013612) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 1004393987374891044) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546503) (lf 864785697394393132) (lf 1153051258119880742) (lf 10671546503)) (node (lf 11585104751532957843482) (lf 927825091357147160) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564270233) (lf 8855274924974350483510) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 104462731952136) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120682653817520134) (lf 1008913531800387648) (lf 1153049061109858372) (lf 88859811120682653817520134)) (node (lf 565315) (lf 8265006123018195828766) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9372026955618059157562) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 8707655913298387664908) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p33277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a9c0c33303154c061e2819f26014dfe0d1933a8bbb15a426b85dca6fb02bc012537b80e23df29bcc4ed09614dde29c8444a6eb1dd499553738816440a9a2c5d926894d9e2ec83d526ce01540e953678bb20f5499d92ef03560092918c77526ce48c29b8c56909b2177a9a2c3d12475228641f884511da228c40188a1268a070a993d32702da22940e1880d909220329b7c12f03314db644e87ff91ae1ffa9b5c6a524494da62e38526a69f1de49a79367a4864caa9b2c8e111be1e329b1c83f108a23b445188031142070c2c385e0a5eb4bd447553618db212aa9afc5d707b21ec42d981cea67b172c0cf85df113223b40b683c126794d762eb83d924694cfe99f8802a6b71df43bd8618a6b314343bd873ca6af172c26585dea667202c99983f0a6ab175c3bf83df0f6d4d4e07c84ac8a4f14242935351a1d6433c16090c2a69f05c4989534d908a4be40e245238a12148a9a5c8a311414d260a58318814705b498940a18142002405153478b2e125c44988e110d94d1629785e0985f070c1e08c2ea6871ddc3c553418daa1b5c30c53378b9e4cda99fc8ed11314c062e79300a67b200c0e1533b8bb20f5499cc181039d4cde2f0889911da4c0640188eb26014c8e2e793228d0f05fc3435335835a03c40e6533391462112981d30310f94cc644c932f91da23aa1d9c5cf0ebe0ecc3cc532d913248da995c5cf0ebe0f2c3cc532987b6060491d53278ada1782992c3b90ba24c8e2de92f1260e237c29688e111361782990c19f0eee17440b88313077a0df441b88e1100a070a98fc16102b6009298ec18124694c6e2e985c70bd94c662138462a62f49543c5531591c2237a989c5d10756067c0e153119106228c473878aa61f111c986c87d10b3238442c530b8f16495491b487f91ae21fa984c5030ac2146c92b9236a60f173c3ba92f10f324c1646f930391c223ba3fec87d11c21ff2980c1c30a7a1e6297fc17503294bf63c585e124ab495446f52fb82a6065297cc8a310154bde0348124a5eb23b441f52f382f21d9c1a652f18eea1e2a943c5d3250d4bbe0d681ce83d300d40f446578aee172429246558cae19542ae52ed8efe4bae3b387b0a5d31834308814f063d4b9e3178680a5cb0784058829304dd4b2e32892caa5c718dc35e52e18d2a09aa96fc3f9074522f60f188bca5bb18f43a552db816e09b2208c3ff0902104296cc821101d214644b8850a5af042c06252d58c9a1862969c1e3002a0c72968c63125654b3e2bb855ca59b14843a9525f808e497a458c8cf11614b2e02f82108fcb236c3f247cb8f96001a964c6f10ccd4b1e34e85b4a4570ffc3148515082120060ee922a8faf1f5c40041f583ba18d40fa52c58c764b0e0ee81f4883f100c20f52c180ca15720f7c1dd00820a8c0f752bf80be083295ec63f03e307740f852a1806202a424092a10d5d4a3e0ee928e917b052c94c47d38fa622f240cc8d9103122de0548481116e098a40ec1dd009219040fa47cd8f9a2072455c5f90fa622aa95dc6b50d231a4434985b4a57306e42da52b79032236441542078c3200941038619004a1da495ac18306a1099e00d8267063d07de0ee863f0e6e07dc006831ca5671cdc3a5482391b6208a952c23d03ba4acc0f985fb0bfa4a92959c00900160834302826ca5631a5413652af83ba002c0fb52ad83ba07da955c8210fc54a260ee9288a553100c02486410835107620180490c821072953c1dd0c6a07c2410c8d910414a96106801304d94a8e2a48350a543032c45dc8bb0fd3225c3f4529f8aee4a762e48526a5371f9c427c8cf109d4a6639b831ea52f02a413f80caa52b07740f7529383ba012432081f29027233c40952918d3e02f4137528f8c7e1cdc18f800d03ed4a363f180caa5171a6c13648b78d5e208446c88b6a5130e0c18c831b001a17fc0fb52878b8a15d42f546bf85521aee35d85fd0d7d4a160ed8053057e07f2083c8ed100504160828013020d4a0e0f181a503520c7a940c74715b949ee93d9220a4ff133432e9208a4fb013c32381fca4f748943759226a4f338341b48b7aa4ef150c2a09275834e49ce05e85b4a4e3150c2a080b5017216d2937cb1502b232a2936c2fd01ae04fa42ec8cb10b949ae2e9857b09e217aa934caf115f6197457e468781ea3ab2342c6870bf61a12933c727061d499616f82d319b9498e2e985090aea1572930c221042a3e4a756c1a303993aae7558ead0ab911960d6802488bf11942a2845ea4bf100c290863d083d1a660ee864103ed1a5e34c86970b6949762bf8196a4b706940d38024a4b315fc0cc5257913619be470887c8cdb19bc2f9866ca4ab238444d525388d2121a439c4710965094e0ee81df04a51e862eb855d0f4216d23eac7d510e514de29e85370f3149462e984e3084e12c2927c77f0f6549363bf873b063d492e7cc82251f391b9634d82708dc71b9430286e2a4931d9c1f452478ba2067c3bc81c5248b1e64921c80b114623d2920c26904da06a434e819b8d3e16d20c8c19b0a92064291fc38f017609ba43bc84d11b621da369c6450d1a1b4a91ec6310cfd48ee0d781cea473025c23052378b9615842dc85e0a46b068c0e75233a4660da41ac8d90a4672db41aa8b4ea46305c40e1522f8b9613742b685e4815f02bc05985b4a45b18442fe922b808a07da914c1d703d1) (ReplayFast.packedGroup 6 0x4b82208c6250821228e15092de843f087c9304267803a099a44bc2db24c92126113927c838b17440e241f983b207e22f2c5cb0bc907f60ec81fc83f707640fd426183b60982131c1db04c5097e0ed825e84cb076c132440d87fe1032207c3ff081d125e2e684968a37140c28d45178a06145a2f1c5cb0bc51e662e78798839317440e441c18ba207020e3c5d1038d1e6e2e7879a8f2f173c3cb479f8b9e1e7a24ec5cd0939126e2e6849a892b173424a44998b9a126241dc8491075165e45185968ff3228c3fc485f9146217a3eec8cf0fb9213646d884c9023236c408489591b622e2433c8cb10cd1fd646587f490ab235c42a489391ae2352444c8e11111218e4708862911723b4445414791da051a41ac8ed106920f641e88c0912320f445a4853907a214a212c89708491fbe44b87ee8fbf225c3ef45f991b217e23e5c8d90f95223e46c88be8fdb23643f645f9914e17e2446c8a90bf1165e44a8596911722442cb48899126165a29fc88d0a7d2156445853e8ff3223c29f47d1911214fa212c8550849051e3fc8146800f1f4400353f18eae30d63bc819f18694fbe32381ff83b207fa2eec5cb0bb94fb6318874aa7d705c40e1c5d103854fa62b685df8b96177a9f3c01b063d4f960d18175039d1e762e7879ca77715fc9dd52ef8bb24bba9a4c1e32691195e2848656a45700cc91552cb83be4b2a96dc1e125b54afe0ef92be8d0f17643434ead8bb23ab294cc1e32531493e2eb924e90e71754439524d83c64932372c1e10dc9105e20184168e7b143439e523f83c248fa0a8c50f02a107ce0ee81f2841f077c107421183be0842134c1e104d117be2e985ee8bdb174c2f645eb8ba617aa2f4c5d30bd108360ef820c8417077c105420983be0822294c5090a511496284852488eb101c23a44198806106220dc403083512b62ea84ac8be3174c2f84433880a10ca138c1e104e109ae0f0826a84df0784137426d83c209b2257c5d5095d12ae2ea84aa8963175425844b38baa12ca3dbc5d70f6d1ebe2eb87ae8f67175c3d9431f83c60c7a190c1e306410c760f1831c8633078c18c431b83c60c6a0e9c5d903a507362ec81cca477176491d41cf8bb2073a0e8c5d903a11ec62eb87b08f6b175c3da53598ec24d62948c1e125214a9614492a4a7c7009498f817303254e2e2e385d327154f862e385d30af613bc2f553df82a606f20eac5d903a94f761d292358bb248d29edc5d90d0e033c093802502f63ab29ecc4d10d4a48429ebc1c10b26125a9eac01502d14c762eb83e12639026601b80988b330f842cc53d3836e050a9e8c5c901aa059c0de53cf819e00929e6c5d5084e15729e5c837100905760ca819902ba4e9a99ac5d926694f26204845ca78f239c434c8a310d14f1644188e690b3216443140f581e203d401253c382ea4e122f0c5cb0bc1237e0b688dea783234c3b853bf8ba205b40e153bd907e0fc242dc8d710b54eee0ba809303254ee625b8cf291d723b42e788eb0f314e363bc85cf077e1d7c3cc5337a66e14bc2968c32a71315ac3bc83c5266d4d4e2ec842709ce4d4a975c5d907c24baa9b0c86b10ad14662818518a69b108c222532789a233523e7c007112e1f3a980c5d1264d4a2e0f0928aa5db175c97652b189a63352925c42726c1220e45188828fef21243fb524580c2040a435c8ed10d530fe0f092b0987b4cbc46140738cc615bc039842309861112464c8cb119130ee8ba823b2495237e3bb875718690d2e1a588de9873174416d80df269a0fc261bd315108130d61e28c338b9e4912618c5590aae0d32617c77516012ea63bb8b018e864bf2405c5cb0b7a1dd49c64803986230f461a88030ba6171c3a18b01101630fc3de87670f6217b4893877b0aea1d32405cb01186a0e746198777187a1d0c618937f1752067c2e888030eae0f149808799220223b447a87bf07f2234446e88a3187643843c4880b0dea070c2978770960330d41ce8c3318624dfc5d488030b8e174c1fa8b010bda05b49c44b01986a30c49bf8ba9033e174461e83a507ae070c61f880b0eae1de445188f50f3121f62e0887c8697238446943498692156c1a5487d8eea1d5c28185650e8221f2401cc31186a30f461c8c2f186616f42b585cb0bc24dfc5d4819f113223b44018c3716014ede3bb93b58e861e2a61bcc31187230bc6198c3d0ad6172c2de85e11136238446f8777276230dc9d9c7410f154dde9bb8770a48b49140e153b182c64ec2617c39d18692c06580816d185d4ec60bc857903294c063bc9300a673140c3a0851aa653176499452ed87ba4bb261acc3506d630f297ad2f507e116662d0859926714ebe0499258a75b174c3df938a90fb146c43e888311c2228c46988ef11ce1dc43cb86eb0f0d4eae92d81bca75319bc46953a78112020401253a58bb2068c0e6868701e204bc98f8192a7471d5c98352fd8b9615ac2de92fca53f142494f53a182ea4e7e2bf8194906f238441b539d8a06102c28b539b806e036a618cc3d06b630c29ccc5c70bb205d42be923507ea17b29cbd32f11a1221e47688870a7d4e563b087650c314a76284929ca727174c277857b0bd1211e4248846a72323cc438c8cb10e148c62e883cb24614e3e2e587590ef20efc9c6c799266217829c5c4f50bdd4e262be8b00a70f045c87753858bb20f7c91d538382b2)) (q (ReplayFast.packedGroup 6 0x1d1c66f8cd9163602cc2be88ed176e05d42e381a31d5a25fc4c085eb274a532c3a3816114f612d466a85bf110221fc43388c911c6328444b8cd30832102ca2c8cdd09d21ee4387874d19ae33843669202912f2c6c059857d0b8e17ac25a93e109c6337444b8cd70d4a1b2c37d54cb832606f401b946091db335466c88ed02a616fc58d80b30afa171c2f58747096a532c66b84e309d2334c66e85630d4a146ca05887f0b22238c3c354cb8e8e16fca658cdf8a36159466f54d191ba1e1aa65c469163602cc2be85c70bd612d443d886b29961a9466e84f509de29ec66994cf81c25062a65c87f11c61e42476ccd919aa16fc58d80b30afa171ca3185eb0182532c295856319a6138c4768cd6a9972c6c059857d0b8e17ac25a9463018233643a38cd50b7e532c66b84e309d2334c66e840b0d4a533628b9409091d532e58d80b30afa171c2f584b528c6030466c8747037e3354248874d2992102c669926b09de29ec66e86bb01c21a9482580ad01b6002408054c98b7e494ca04851691db11a425a80b324d613bc53d8cdd01c21a9424b88ed0915531e43488f4a7534ea43b854c58eee222aa5cc85b10aa11140b594b8a92f525c0e054c38c6248f4a60c6070e9552fe1be883b907623a2a5ed34b0bc1336e39a874a996b49f49fb40b3816632d458d857902c6336a9fbc1630af24fda66dc5c90a4e149431e946c816732d458d85c90af2058c293873f0a4a336c2de897f1302105466a8191032a52ac034808708aa112c2aa817514f6496ca3a8bb709a606f43b9878b01661fdc47454bb8efe1edaa5cc069033152de0bc8198a96b109c25554b3810a05dc0c954b18b22122aa57c89310b64d9aa2cc6a528b21212a56d34b0bc552ae0498190a95311a444554a78a8e156c0c954a580861062a51c55b0329528607081c4a93f108c99e54058b721584265840b2809514602f8210996b32d46698cdb19b216e42b08cd50996102c2ef889b0cde5142a4ed33f0bbd526e0488190a92705d499a8687263d52460488198a8a31d1c28b54158936044c37e473d862e1cf2993c75f27f947e620591f8a5bf216c4499414a563190420f411f82ea3ab2059ca7b0182036c08f80b3015a4b7a65acb1b19b64c9ca28809314f633642b08cb502a6337c9589388996b2c6c66d932728a2025c401857f19be0d8c65a948f82f20652a3fc871113d5146a49867d19b216e42b0948f28a219bc44d949128fd52660ba8198a8ff335466c8b1b0afe118c2138cdf19ae12e4a3f5493a926200aa4bc53b092d525625c933ca5bf038496f549386de337aa48c4b50bbd523e0c88b1aa91b0ef4a45c19f27d54c9e9938cd8a913036c0de532799b633749938a7b09ba16e42b085df11364c5466a86a50e8e1e429f1c17727c5521e363849b093214eca42c5930381520e997886b29031dd436387970a72126a993ccdd1636024c993947f19bd4e960ba93a4a8ff158458d938928fb054c0c8545182a65142a3dc059049d51e6204873f0a4551de1f081cea8eb142429281bd289b010ca19442188425132a39c87111e61e72987c40b0b7e4c3c28c547181c222faa37c3c5277d51b6a31852528d7010c20d5469a78a1e1aa33c8630cde123c28c93df81824f7a3fcc5cf02de1d7c3fc88f50f2d50c6a1888f2a8cb12549c88796a8c706f40d483a2a8c302b406d545f8ab6073aa2dc42301c2516c470545d83023ab2a2dc85b08891ff60ac87fd28a951662c88786a8af011c0de54558b820564a28545383021d9c1f0834ca8a31d1c28d544f8ece0f843db544d80d211829ebc19f27ad512e3ba94398eae50e2a24c3df288f1dfc3d854458f621ebc1d286c1038e1264a21c8711011510625287b6a87f19bc3a28516a87b1b243cd543b8eea1e5aa1cc6c70f2d50de2c88796a86b16543cc5433815e036a925c575249550c64388498a85f1dd4a16c7570f2d490e06f83cd038e490c3cc542b8072026aa14c447284f4c3428b5425816e4a2a470c80710de23829c1c5672705508e01b80db0026026aa10c779283f1d5c3cc44a98d2e12a423a541d8816503aa0dc757101550662118496a82f00f420c54158e8219749bb54138b8e49aa923c183248d504697c81c6a81f16e43a0923724af495c28b540da7221252a05c40b0a321214a04c8671101501e24d93910f35501628c866f1136177aa01c4950df21f563ea88cc90b3110442c8484a757171c9d5540182f600929ffc75727fb1dd43cc53fb8d4a1bea9fcc5491d592c6e58d837119bd4fde2e485250a4e4fd631e841a8ea71b2c24d474d8ea617fc3a653f38b8e17aa9ebc779077a30ca9c7c593092d4e262dc87410bbe495c28d488da61a110a3e7c7cf11194de63b387b0a6e318cc20d47fd8ffa062a95ac20125694d9e9b387708d33012434c53678a7211029b1c1071132179299ec46909294c2e023841aa6131b1c24a52e18c66105a96fc4ad19ad49f601c803d0a49499602d855ca4c31a94887524b8b8a17a2923c17d0049490625d86a5090a1254476c86b10c123862e693d682bb15e40ae48b78c4a22da46fc18126cd236e2de930a8b97172c9b148a18b96228246cc1e12481235e0cf88de91ab067c9c448cf8ada4cf2465c5b9261123062b5938e917f0f1492348b989ca492a45ac5d526f122a62e5937083d318b40f448a783c2) (ReplayFast.packedGroup 6 0x47b6448881ea38f02ac15882efab8e0bba8d1c653257d3c862be85ec9e1b3c3479082311e053c3611482371e190ae615c91b323120b148e3519587860f345da5155a2aa0cc48f642b9857247d4159919485730abc15c91a2ab9f00c4206929b018d572605495c8ab9b00bc91455cb88aa4aa2ae4c68d05660bccae3c82304c157160298647056a0bcc95b81fc8bef17cc2fb86aeab8702a41568260a6c70384263936303895706366879aab7f108c25f8496ab7b1b2c2628498ab7715f40ca55b98c0e48f2adbc32f064a44eaadac32f064a453271cc4d1098a135c71c55b38d1e1ad2ad8d069065e42faa66c563299956be2b484bf0bbd56b62b485e4ab5713b417e872aa8b31de4a2c533f8a5614ec2ef933f038556a60c083d503a5569e2b7865d295d569626286c72b461e5c29685390bbe51fc24a55a391e623d4438934b092a14ac2ef55a18d8e4c243af947282cb15e4044816503254f8e0b185c90af21494293863d27a206f4067841b01264f8c0c9559f8d2a18ec14886b8ab0f447487586f5222d3e661ad837116953e460b185249f1f232444f421b843608b411082391f1d086e7c8823304363e627c8d5871f21567601c809eab3704a409b84acab33290432e8a12ab2f44dc8b58279228d3fa67f4916b050a451a627c3290656079c8508c4f0d52312aacac32b214d564e8a48feb050a45b2ac8d12104fe4372ac7c325214d0de61bc90dcab1b0c8c85f558ba5221a6c91f85b4ab131a6c1355587844e44a2ac2c3232161560e1239294ab035604ac191a904ea4532ac1c27904fa44eaac0d18f23060a0c897515186b60dc4596508f8c762002837d08f22a20ccc837508f86620cbc847557fa3ca1dbc8ee557d8c7607c2a28c65328a155ee2e285750bd955e62dd85deaaef16ec26885deaaeb22cc334557383be07741285571808a0124292556f84221d9432987b6aadb17242915509aa12226a403c80910e2201c2e880e1084621542c58496a8f3170ca3c556b8b221252a3cc7750d4a15d42e29287096a11a4a2588ef10c64c5424294790f0d531e23486c70916531c3cb55698e6e559e31b874aaacb1d2c31e8524aac71d2c29455618caa08420bfc55902fe12b423880248d271a4c23a555f856a432201fc03f00861492a06c6cd084611a4a06879e81eb550407a555d892e21c429f40f581ea1196aa081d303a205fc232555ba72a1ed2045c1a7034a022c0418024854f01041535559815a040aaabc6a72aab0b9487454b18f0e030ca5855538ada17829edc13f028203549ed55518ef223aaaa7c1af03a151b62a4855908c14faea3693eaa9ff1d14a7f554d8c1a1d3aa8ec0952a39552e3af880aaa934f2c1be55478e8e232a9e7c0d5279d55160ac874720cd550e2798142aa8305ec91a553f85020a1c842553d894a13f2a9dc4b92a7311a424c540182fe5002984c4cd08d2108c9844b758aca15bc5ba545f8d9a40d29afc7bd26bd39ce73986cb1ad14d7ea2f85ed0a8e15249af545f8b42167c1ec945f2a6f0f643d855358af613c42f855338e82449aa98c65d223554be35287770f1954b62bd84ef0be1537ea6f81c8a99b16fc20594ccaa57165c47355298e8653fa988d3110a35549e08484eb01fd54963be87b6aa47485c8eb832b22c5548640987e6aa3f159c2e0874728aa461643f88e3268544c6356878c9fe3096c898918505023fc2a8ec67d09e6117a460c5490bd906162de88c0829305240c253d580124f52a8dc0452a3318fc9565517aa2e54641e683c317b554665e483c51a29545ea8a83bf07962f2aa8ac3c707760f245fa55138016006c0b4464f8ad6193aa88c13b01ba0722a87c5850bc12e5699885de8c9f15942b98b9488af16fc28d444d88ae11342ae464d8c9e19342ae550d8b72146aa85c5610ace158c5bb550990c6122aa04c5bf0916502428d55058ac25412a83c1db04ea07a2a82c75f11d723ac2ef42a78c760a9c95655038e86449aa80c14b02d153fe3a691268a33102c28c54fda78a4bc2a7dc7570eb236e2a7cd34b0bbd53de27485ee852f0a5c61f54f58b82170c7304833910620caa79c40b2211519e2059466a9e315ec2f654ef85e2208e411882c9edb3ebc7b68117205553b626e85e2a9d7025c0bc9258882b10540b38656a9ab535422d54e98fa61aba475c8eb1131539e46a8b18a9cb4c5440254e38016026aa05c56328151f3e05b80248c5318a43e754e18c8a17e2a6fd443093553763bc83c30f31536e4028807106e1ffc0c5832506f95366058826ca9af006c00680daa9ab00f420f54d3880e16d299bc3cd266d532e2dc85dea90b1b64255546f8db21ed2a36d33f246d518e3a39342a8b30f0ca1e53d7878e4cde06f81c6a4071a7c05e826c99c30f040e24cdf833e0f143bc933699bb01049564cd98cea19ec30c4cd78d1e186266ac7750eae1e1c3b886eb0f2d334e94d840c99430384a428498976f03840e04b1b833e51ba44bc853102d02ce58d889702c602ca53dc65d0ade1d5c2e7846908461b1c24a886f10e252e4479858d0f2d02ce58d80b3112e17142be85250a4e18f428485d328da518c935841501b6336c05749818866157244bcb1b016615f444b931a92ff102c90048ed82e24f5a44bcb1b11da2edc0ba8cd919aa16fc059857d12fe26042e381a31d5a17ac9d294cb02a6))) (q (q (ReplayFast.packedGroup 6 0x58cb2f863d037a00fc20d565f82c64a72b2bc3ad2cad23060e881d30b422302aa6c5fd2a9959763ab87790d8e5192432c4690d4a1974432565b8ece1d8418e56598d4a197426684690846500ab2bc7570b7e1d0498356558af6138c2f554af8d4a1ab45e148658ade170c3a0840b295e219424255e589d617ac2a28549095a16c40e645198b7e1462af0c4092c9d3a5e0ef8e96ab8b0884ae2552f8b8654ba3fec5670ff950762b4941c89531674254530f8ac64c3a46dc74711b530e61da8c38ab875794af0540f84ee570a9ebc17127ad10962b0940e828f141c0a3440188021092b0cc5c72c310ece3ba83b2ab0700ecac14b758ae62dd2b25c0b704d151de0c09476a8ab159ca2a48b98bae22e20f4c1d703d110460188410ac8f173c43e562d82ea4d12b0bc5752c2d56960bc95baa5f31b1cab5879a90730df441c883725f223bcb16558fa6660712abfc8c90dfd1ece3b2876126b64d043d952cf8a124b3aa14c4bf08461252920c5b5095302e42544ff188d2170c9204c4f835e0732519c4030c2618042e49646932b11a4adf498d8ef256924bec3c11fe125a620184050c1218042bb964a8f23263430980230c1200641ce831f0f2225a40bc8195041a25b62a3834e92d325b41d084031f22184c300875112fa25a24b6c3a112da2636a4d839d0f2125b63008011255a183c35e84031f22184c3a8896d132a28dc512897103ce1d1c356916a92db180430987510e860fe43008011255a183c35e86130046007c1b7880312da1ab48e1916b073a0c8c13a826f063e463a4bec4031f22184c30087510f22526c10d86090d060644011831f0c1e1af4182872f026a25f4abf84031f22184c30087510e86563a4bec60100224ab44ca897103ce564a4b4c60100224ab43098023063e1e444b489e912fa27424b4c7910c0200449568a33032201a4a4d94ab0c26008c18f84031f2241bc627831313c227744ec89690e8626342e084cd0816198ca144c4f8c1e180435e89c712f6313c3a3899122d528ce3098023063e27944e6897d862641ba3c8c97d02a6100c7c88a3313c226342e087470a3621fc47187910d5a2772519c15308063e44b2a8a371466170c50f4a3388063e449db88dd11ce4cbc9a59657145e171c2be96110bd613ac9d687bd145228cca258a3aacaf100c7c8856b0bbe12d4b138a110996287ab2ac5c10eee2634988c747262126362b085650ac6290450b93e12c9925f60a984031f220e844c6897d0eee1d1cb2a51858e8e461428d56558b821e2c47388830a3615944ca4991acaa1a943568990acab288c3538986aca723bcb28d3150f0d531e25d94c69f2317247c8564f8aea1714291563b880e183c202860909d658eab26c403080a1824300857b09e2592e22d845d012a1a02808c40b0d5a4042b24c4030c2618042bc96478e96148ab22c7850b69590e2b1856f146d59063a09468ac7f56b4b1ec89b280b4c549db53898ad628cc5119389280a12d4b138a14aaa31d5caa8563b8dbe12aab1cd06f20eb0c8c83a56378dbe12cab1ac24703e558ce49c865d125558c6b178a470d9a26bab17c6cb0d8e26daaccd5991479087e2dc88ea843713ccb1342198436086410f912b04563e6ab16c19f2c570f14b14c7992c4314f40e14393872616d291cc57f0806101433e9238a9431d9cb104a1b878a5282507ca1b0972132c5074a1b943612fc5064f918af23e42b13c403080a024c2bf845cac4b13b4b11c407080a521210cc21b1f3a450410c9174ac070924b0145258b921492b10c1790ab9587e4fa840b13f558765138a19081628eab0dc0f308e212b2b0cc4eb0bdd51a62e094690a354fee26a93faac2f1714292561585ca58523c4c7890b0a1e42b0ac6a70df558462e38f209503584465380df150158460749610ac2715ac9c4561181c229dab07c56b26c558362c285952601545e1e583c519655456004801301b53c3631c841e9b07133c7044aa1955a0ef45504be98bae1764a8b8f0d17d254541e08d8297d3175c2ec8f0d2a2a545c5f4560b87822f1a14bc0b1052d2126350861883b30764424560983c209bc3078024ac0b581476f5607816209a2b02cee904ea3b92b01c635008207ca79dcedf1df20a0c7744eab8aa23c2a09ec059027915462a885530aaa150c79d8eaaac03194410555ff845a0a0440155fd850e3d6aafdc19f277d57e631a824b007607ca35cc6050d713cee1438f3aabef09dcae455f58bae174c3e255f18d160982af2c5d91e3657941e683c317d557962eb85d9180a0f046ea55dd8b722352aebc05f04113c6eaee8f1a9a6f0f346ea4a8d9a6e03845464f1b8bae176478d8d3307722f2a78dc5d70bb20eac1d68bd89e1b175c2ec951717b2575c6924eff8072027274bc6512bc93a5674a8229042e08bc74b4e959e1a084c781821d046a3bfcaf88e949d2f084c7868f1b2be23a5aaf9c059041957c602c95ef8ca20832af6c04b00f157ae086804b00ed23b63af88ecabd316f466f55e7abc62052af2c20d00321862af1c7e9018957862eb85d91a4e2f341e28d40abbf175c2ec83e8abbb175c2ec83b7076a0ea45fa55db809e07faaecc68d04c1575e1de8d32aa2f175c2ec9516abab17542eb95d18d365742ae9c0b70dc9532e2b094caaba3194c37355c788f631ca634cc6d18d212e463351f58cd2) (ReplayFast.packedGroup 6 0x13b40844aeb87022d6c5758ba0ada311a425c86cd2b461e72575c35b15d55b3625c957896b70d6c5ad56c58c764ab25adcb5b073a5b12b64c0b101b55b161b8856b0b760e84b6194bd11cd5b0e3a193b72d7e2c62b59c3051bed5abe29d849cad4b170c95153038c7e4b0a6fdcdfb1bde4ffc98193389b7f35f49518dbeaaeb55d41e283cd1a5955d6aba8dfaabf717249e4d29f2d653d062e485b497430dc457c4b5b86e22d6c5a54b8d81be22fa5adc5c30ba20e049e48ba107ae1eec3b38dc30f6a1ec45ad86d90ee62cec0cf93b7171a0f0446e84691e82222a9e4c5c325460e745ad4d0d833e35bc1e08d0ca5bb14242bb929f0cae10549e492dc90770f1441d55658b924a76ab2929c9a1b1ddc2e18d0d06fe35ba6d6c46708d222e46d65575878235ba200c4012ae9296626584d314b10f4e1e9924ea8f71d0c9784adb95b6095a6d7c3c12bf52bae1b88aeb28f636bc57f5551a4aa4d0a6d7c7430eae16ec574839d25e236bc57654f9a62a4bc2a3dc56b0b760f5c3dd87671b861ed457686d90e864d0c57a88e7097253e29e4c7630c2a5b229c4d24727994a8e3a196c5268539f6b6188dc9c6b5adc47793fe9c170f5c6fbc7bb07f537763dd91269b871eec9764dafa60a53721bfcd9b04b60dfa6cdc777226135fe35886189a13151c9514adba8f6026a41dd3ff0eea4c14898437f90760dfa561c3c5284127363a094b093971ab4061848a87030e0456d89cb140238bc50189cd02a6058ca498e2915862ae24e6c5bb27ca27346848a9d86b6363a4e6c4cb09a6382c9dd8ab893970d6c0ba935d2c5a4dfc9f283a51b76272c4e68d7f1b8616ec2b587570ef223ac26584d31b362a7469ed493277534269948d091ba12b6e1c0844b15b534262b583a507c2554471a4c0d8eae370a5cec0f91d5929ae07c81d088974dfc5a64381973a0e04717856b0b7630043e48c0d06b6363c0bc844b1c16495c714880b8b9215e4b50444b889638d43ab856b14d6202a648c77525f9112e0bc85d70ece112c9768dd1084a38a2612c77511d530363a08c0d0af238a2606c73f0e82597c7144b9d87022b6e1b88b6a94d70f3469e43818b862e741c08c250ad60d6c5f281792762307c3a09257181a15fc9d7819514d6054c561c4d32c250e062e18daf02f24ec43a18ac31cfa15941c093af1c9e102c28b887f11c64edc1ce8df687032b0c6d793b10e861d341c087c106de3244a7585011c9e5a9490b4381958636bc1eb92f306220e741d096bd1bee342446e819f0eee20d41c0825b1ad52b0e6d793b115861f04a944ac38ad636bc9d887430e9a05e42e885c30ece0e741d096bd11ba239c9a588832af2132c26984b915864ebc6ee8e49033e1ddc281851708ee222a561c6bb0b862b0c5418ad70afe1ab47ab93cc958714049c48adb24ae2b0a9c4c4d3222136be6d7835b1b7536be2e1856b2d7a239c9a59579096a134c25c96af1b5e054c0ad816302c24e243a196d09b5f15acb5e88e7269655e425c84b5110636bc7c88db58b9215e4b2f96490c7a1d2c30a93e3034a069c9d381909b5f15ac2e1874306b636d4b668daf0a2e15fc049842727915b461ad96d0ada715fc049966f0ab24962b68d6cd1b5e5b44213961aada3272cb668daf274e15fcb67c4272cdd5b366da92571b355ade98a866f0b8615943a085172d6e110292bc4cb0816495c2ef56cbacc6496ab64c427279a586c92356c18c7e1d2a5ced6c106e22e72ad9c4af0966109c2805525ab66549435a56c7873a5af45ae96c591ba0f14b61d32f27fd5b062b585c30bc2226c98a96bd873a0e84b5e8ccd0e865afe3568788ad7b170c9db56b98d5a447a212c5c30ad6178428184250e825ae2b5dc20324795ae644d9315113217442e1819f0eee222cb5bc4790f0d5ad602c8210a9634c5443185c30d5a52c2b59d2a90a515ac625a966ead5f0d6c54e56ad89962b0ab55c5792cbd5aa606f81c4ad4f096c1bf4b4d86e20d6c5a656a58996133c56f56a38b2a0712b50c16327ee49f40c94c3582da30d2b4fc19f18714ed698a93b4ad3b1b2cb4c87d50df55a6e26a86cb2d321f549fd56998d9654e261bcc3707e14c662bd84e326315a5e23480e103825a56a218496ad27057c0b38024ad231d0cb47c6a50f114efea0f8595277d5a3643488ccad171d5c2e187752d131d0c352834b8ee20d2c3c3565d88d2108cb2e568783c24eac05880248cf319cc33c935aad0b09bc2fe92acad071014285855cad031424a89567f8d521beaab9c6030c1619fcab952e78b76177235cd2e70c5e1ae2acbd5972cfe0a0c13a919eacff470c13e9188acfb17f43028682acf705cc0a856798a82153c0ca54a38a8e528ab3bc17700cd59d62cf85b3037959ce0d38471017d3ed67df8fb505063ee2b38c54d0a1a0c7c1a7496d82f225b40cc566f88c61174319841eacdb17242bc96608897112c967566b8afe3e440b184550325112e2bf8f9102c6112c0c94ad589aa134425d8ad4a84f23bc41b837c8bdb17b42f584ef0f85110628185bf111101fe2b785c308161d04a13844080fb01f4000807ea61f133432e930eacd31d5c2e18743260d599e4ea89d3263d5996363879d272254e26cbc35b1b2d53160cf94c482cb3e44b2f816527e959060bc9490928b1594b20494392862514012566382ee021c0c956619f22)) (q (ReplayFast.packedGroup 6 0x2440a1813b0e42095c12a82531002017c2fd96f5004a49c4b208210aa87024caa15703ae0e08647c885792cbe18f42e4964902c606440ca803d0aaa05dcb815707843236d67c881631b695c0e2e483a10e96336c30a9702ae0b3c6476b83291e715c0e92d9474ae03058c7c893f7007a0642b7fc1631f22064404b803d27ed5bf6082902a88a7115422982572563012495856fb8832105c954803d0c66095aa1fd43f10d95be60388f8cadef116434256f58bfa17fc3c256f382960c7ab78d2a92c9d5bbeb2787330e9617ec3b556ed8412082c03186549a5334a49548adaadd715d49b493f52c2d5ba622a927d08355b9e17280c31ffd5b9605e8270885710ac967448fa52216d2244c4890b06123a5c6c75717195b5e2a38549069d48f612b824d0ca248f2a20c3c5079635ea9b8c65f18ed4ce61e083c51ad108663a182189a53114c9b84b3ba49a16d2575c641100129862b293388433086457586a50dd23e643a6821914c22cea582c49f0b69298628485c90ba655ec3de9287096a51046948aeb0d4a1ba41ce83a103661e2435d88e710d22984550911e94c31a942e185b508ce122c5309653078a0dbc1b88b04ad7b0dc4b39c35b16a134a6a20957b0f7a2bac35286e9073a0e841fc86bb223e1a943c488e710d21ba40d99287096a174c0b385c90a12170c550951b0b6a119c24596732caa2984694965294c30dc45304d29a8f20f141e68d2894c329840618b2aace7530c56d5441aaf61ef494385d302ce17242848aeb0d4a1ba4a0984eb189a51043429672ad770dbc4015673873a0e840d981b707f24a54b3991c3243257fe80e95ff22d559ceb708aa10b6a11d400980b92b3a04eaa20c2ff2af61ef457586a50dd20e741d081b3036e1e2435d88dd11ce238c997885f1126447c94384eb2826174c2e485092dc22a842da8475017204ec034937706e22d545be9459166549fe35d91209677086457586a50dd22cec93f8c4d244949fe10c8aeb0dd2382c35291211677086457586e90d4a2cec7ccc3a12dc92ceeb5d821915d61a9493f851f14665b843748e0b24be5b5c3e08f990ece0f5c0b3839d074206dc1fc8789117a546c46e8c3106920d3408381df02d6491c1359441048a116c27e967301ba2cec55490e89677067c0e483c106e22ceaa20c25708ba18c427e8cdb288259ca93fc6e91c161404b5e94c324fd5aee10c8aeb0dd21a941d096bb2dcb1aec88f56bb8dd21f047cc83d72dae0bfc0db81b3073a1d9c2eb81670b92142492f851f146622f41a4834d03be491cb5d809528da04ec9f680b90ef616d2b5dd6d71f325af435286e905fe0e843c4951b11ce238cb5d885f11265b7e0349376ad7b0dc45bb53778ade197426693769c8f01140b44aeb87422baa71ac8d7172d2bae72396e507da06fc57581532dce5b7cb5e483b8b8638d43a08d031be220ec74156bd8d76170c1ce96bd0e86239c71a88830f7a4ce491286ad1a055b9eb7283ed037e2bac3df9502adcb391c3a656e38a8e15241a64e358b86174458596e30d5a3444666819f1c695b8e58589451d0637c41e29652ad770934b5d8256adc317f4306874a9c8f0fb40df8aeb2af61efc3de8e46ab17038424b4e0bab16559a5aec3cd2ca52a8639a87850bfa336a10ccb5d1c16086254acaa1078a0f2c54a56538eea594a705ce0b07421aec3a18b258d4a447a235c7bd07ae4de210ccb25043211aa71ac3c51a2238d4681446b873a382c23587bd2a5111ae2e1837108d55b7e2b28573172d30363ac8c0c98c71ddc3ba8c62adbb418c0c48f86a37b08a48de56d786e20dbc586417d86920d440be831ea98b181c1064b259c160fb45ad86a516ba31345924dff85ca470a626c3a10d752d7610c874c964b1d0c88f4219a98a08645924b0b8eee1dd46ff446b96ba4a8c5d24219aaf61ef41ce8e0b0742086435286ad1a225a9466642198742174c2ba85c926d2585c31e8cdb28ea1d2c306923f0e661854abd83f507f2382c2848a332dae102439f9287096a170c1f6878911ce21a4247848508d211ac23682192ae200f485c8f8721d2435c87e82290502045c15782ee8433174c92d841b255a5954215845508a6157412b818300c60864626836516155b6eada90732db30c8c84656d78c7a562c3a54a9b997e0b9454d56d58ece1ed2a68c7771b5a5342b29d65327fd332e2a185b49553332c1728aa8ad8f1cdcb6055b98c6e18e4294558b8bfe183435a54c59c16170c59285752af64a1c9b4961728261ef425a84eb0e7e102431e92a90e96106cadc803d07f2095c72386a50f12239c47188692b4e12142348b7306ea31d2723c3712d8e2e92592ce0b07421aec1f68b5b0d4a4484723929f0cae104c3a587330e6e336c20a83a1255a382c3e085d707da2d6c35286bb0b920e7428483f907ea1edcac58371164a56d4ac0832320e5391e1ce83ed16b61a941d085c306e22ddcb618b250cba133447288c90dfe0b5459d4e0b87da06fc3748aeb1b7f1efc6d9d57b2a5136b62e894c497430d6c5d04d998aca15bc7234ba19742382c6bec7430b8617446be8dbf1b66067c3bb93b70a06159446e88e71116220c6d6851708163662705c3052936382c62ecc952d4a0dbc62e4c9586de32525d0cf910af2597c31e85c92c920c143a5861527c606940d381b5274e064c0a1813b02ee) (q (ReplayFast.packedGroup 6 0x122643180c30d5a52c44e684890e7e57845b348bf86e2295c2e38b8d22ae2dbc3ab88bf01be2cc25c6c3710b8e2d8452b84cf0eee067c2e185d1037e2cc406f8b8d16de1ee48f58b65020a11a42118ebf268d2e365c68a5686ff1d5c45f42d586e20b54598434b884611a426688dd11ce2394435886910be232424b848b269a1bfc06e80c100d20b3409d42d586e2504c5b08f5516d6133432e86a50ade170c2e3834b03520e7c05982d50dfe230c462886b01ee2d94275928728ce2d9a1a5c37128262d847aa8b6b099a197435285c316a6067c1e0837f0166035c3bb819f0ade4edc3a1836f11ba0d2c8aa8b07020e14f403482f72a213d561b8941316c215bc2e18f0916de3d545b3840b0e82145c43d932f27fe0f3459854fb8d760c3435290e8a9ab15d49b454c18a724cf2a5fc57b084e138c22e5441a62a1e229e6cd171b12037c9dfc4d505be5a7293fc7c324fd4e262ba803f2dd54dde18690e8a67315ec2e385eca5c3138c213857b29aa4c62965c7f5024949ce26a80c30d52122a90cd10325c244328f5c7b929ed479e3a0939c8a63174429851bd8ece1eba298c46901c212f4b4b81c10a6222244024d41878235028b2c6cb1a7117a63b385c70ba64f3421384e30306491c2f4925b08e216d43d184aaa2af1ee49c951558f0e0d2c473853910be111284ec4090e7e593a849c4eb250d41d60ac9310a01b05644a24f55aaf64a1c27a87c29bab1dd43bb8dd49e7b3734b528e2c9e131ee49c54dfba4e623626fac62f0cfd366e2e18d9a9bdf21042ca93648107020c012437f8eee170c1bf4ddb820e4cbc9df40f7897603a4b4c4083a48e080404180f7085e019a6dcc6e52dca069c2da4d9990e222026bec46910d6222c298933c88a708642294d0d8c0618543a54c7d98fa0ed41d58d2c98fb373c62fc3c11a75316e2fe86b3107709c415546758bf65302209c5770cae4a7c2098a332dc21d2c66d86150e66105433a81a724b610ae923842a8ceb10542bb85c90a1206f42da80af271211d2229c36b06e22da2129d4bf2685091630086130e95086610c8253073a58443df87bd08a609140a9816318b511668de9164848b114c12285c70afa17acb088195032205cc18c867508aa11640478f910e9a1efc3de83a107f20fd46268c5f107631f43a28db898fb422485086f52139317e94a8c5e8ceb58443df84530d0a5c04122857d032a05cc18c817703221ef41d083f9189a19d404e8037007631f462f883a98fb1d3463e4675ac221efc62683f507425c042298685048a15f40ca81730632064403487bd0b8e17ac09a808908324a5462f86751075323e30486130ed65a0a631c6130c1e101cb22467b8c02182433f445398c605840a996ff0e9a0914b0887bf0f7a171c2be85eb0ba60e841fc83f5189a06cc0db8453031a025c0488085083213ec63c883b10fa01a433a824b0cf616d46478d990e8a3adc7a484811ead323e79e83311e1121f62038471263d19ee2d58c8e8c9b193433f46758ba219d4987835b10fa367a33acd971b3219748f591e709024032229cc63036658443df83f9074209140b096ff0b8e15f42f587bd0ba606640bb8d0d1afa114ca36867b0cea4ab4108824c9b733664352874323e13666a20835b1b7135f60b084fb18f235f4956824d04ae194433f4d7d82ee153c30096f5263e11c42da4d0d8afa06640bb854f036e06ccb0883f9074205843df87bd0b8e174ca098791027631e498f80b90b6a5bd49568c99849a4b2c12b4c63adfe0914b08857d032a0644b3c949b296605ac0b9808d012e0c643a687bf0f7a171c2e983a107f2313463c8c6319324eac3a18991223d3266a1987732dea4ab462f8c990aca16fc9884c999b2e53ec2b7865d0b865a2262fc74d18bd318e2e385d318c64eac4f293f1148d318e3a694332dea4ab4686906f18be1d1483a4c5f864a41ba122c39d0489316e62f8c5b0aca1d141b786a518c651a262dc36f18b5317e1b78c992d4a317a686ce832d4a37c2122c57d2c22171c2f587bd0f7e0914ad24c8f8c9a5bd433f4c778c12101430784072c6d09160b0815b02a64ec43a6817903320e841fc83f5189a06dc6be8245252a20ec63b845918fb31f41b7880318b61aa43a2921898fb197c40186a918b61d14aff91c298b7323cb528c5a98ef054c41d874d0ba21a1463b91190e8a32542b7836f2d16323a63bc65d0cbe31dc43e8c7c848b05e40cc80690e9a53ac11f8245107634342b7865d261e366499c91549b335a2c6fa4d0d992a15943a2845710fe238cb484c959bb65a947264c798c06182c0ef81dd0cfe093a62ec00901b52e86259870f09592aa62e8819f0eee5ada54dc05501fd094e12997032a51094e12983f507f25c0c3a683a1073a08641f685c30e862e841c08c4d0f821a942eb8f550f12470c7ab88dd11ce238c5548dad10be224c1ad8467153605e43b392f306a231740ad81b903662cea62ec36f0322065485080690afe0cbc9bb916b047e31e25d0c7bb1742317410c87430b863254a7581531b3255d46fd92a31a1935f61a883490ec60c7a64ac179294606441a8823f2aea424c197915697430d6c6be4253ae061d341f6874304a60e046268b2484a75c0c2e182190f220fe41d0839d037e1eec5d0815302b605840dc81b72a8636641298c950eea5a949888dee84a7) (ReplayFast.packedGroup 6 0x2d5c0a1813f012a592c94a897d166951be2ee95af170a2dfc3dd946ea0eb0f0436594de8ea7108c3a945af88a60dac2d78b6296b7170483a45af86d6114c70a836b1b9216f4b1e955288a716bc229856b0b860dac5ad84d10bbe226c98a837107425b0a2d7c36b0b5e53f61b8835b168516be229856b0b860dac1b88b53033e5a949db8b6f11ba239c3b381072696177c26884cb09720e045b08b65084e22e436c84670b5e1edc45a8dad074a037429a81c8a60316f498054f98e461f22a72c71d0d75533e1e08b34a97f1d041a5549f91761abaa46c601004951061da8d14a87f510444d53cd908e0fc250dc19f14354dc617083f0a6d303840829038a6c71b049285319815e11d2987c6a70f114c3604a8142a3d7017c07f51e7890a42743c341c3a666070a2abd1eb0db213a42ce859f0956155c3d74f3d896e527a69cc8991a7230ca6fac56b11a529862e08a60888b1704211856f032a06640a9806914c24c342224d9986b62d1a6c4cd891c7e198c6424d898cbe19746394d858eee30dc3c544f189e24a1a215c41508565a4a69cc5870bc1234e2de85e0918f4bb498c87c890bf231c37e46dba50e13c42ba817902c917b62e1878d0b221212250c8c911c90d2e26687f2861f067c1d5936284331b6492841218242479c2be821902c63e442e385eb26d218f4b74819084330dac46991e70242584410c830f1b9a15f43a185c31e7a0d6c9a187b91b16239c4718e2902f2217c449836f18d653ac70396df03310c3e10c836b11a604848f3857d0b8e17ac3a687430b860c3c27884eb09ea0e7c7038e1d1c5202cc2b7865d0d4a0d2cb5f430f86d60864469830f089b0d6c6c5430f86d6234c10c812123ce15f42e385eb2c22174c0bc830f1c0e11343e18e2909f61d9c1ee865d0d4a52ec25086db0aba44646fa8f56889b12d43dc84e91c5a38743ab877508d2108ca3286cd1a710c3e0bc8ab50afa171c2f585d327c253ac2f68e2918d60c3c3b382eb0cbe3c9422691be98df19749b848d38242479c10c9611279a1f0c10c836b279a31bc09091e70afa171c2f584f509de13a4a1f87431b324c3c47793751b12234c6c2530f8432479c090857d0b8e17ac9e6836b09ea1d0c6cc85bf29f131be1b5812123ce15f42e385eb043205e40ca819902a601a498784f12c8213d4637530f8242479c9e69611043252343e14c6f98ca4c3c1b78c6ea91b04848f381790afa06541b593cd0b8e17ac10c87431b3216fc2b2815328e353f428d4c6586de31926cccabd09de13a47078e25081627346cc91cca81b102c8e653cd86d64f348f381212c221ee42be85c70bd612d410c8743281a2a743f9943f09e2519e1ad8d84a87f0d6c54b540d8e8616fc2b2817928194f363a1812123ce15f42e385eb096a0864b0887b906d650fc54e87f30d4a0d6c9e68d848fe716fc205865d0fe54f36b2a93cca87f0dac8f381212c221ee42df85650afa08640bc8743281b06540a9851b10fe238cb4793b72d7e37449b3c39f01654d1e32f9118a3cf0dac63e51cd8aca16fc28b48bf81c211a445f4e1f851e5b22620c2db05ce310263ec2191c12086463e812129d6479a63ec21906de31b463e8e0986b6363263ec2190e86387c70484cf0ade170c0908c7d1b9e4734713874d0816145c3f9887f0cba238c71796bf01660be4b7d920723f64c663e2870f24a31d9c1ee94baa39b17242bc816327ee49f48e64c7d8e86387c2e1821906ee067c9a188dd020e34ec63e96a8a43318e420b47f38ade1fca70fce1f04320dac55b51cd82f2065a8abc57f02c61054b318f910806455a70fc36b0432170c09087432432054c0b181611c4e298443d887f10d6238cb5f80b301ae34ec928857f0126473470f80f71c5e4bde17e9542a4a3389c3a687431c121064a795219a936479e1b78c6ca39b109c273966ea2af496c9f151318b8644c28aac5c326853d567c885c90af2058cb2f96490c7a1d2c30a84152d964f8a75fd1cd212a0ca48ac4b8d8eae51c2469c5bf0aca102ca1f89cc824308640908452917f071ca218b8c8fe7145c440866f10ba234c9b344898d3e11d2210c0e108d2170c2e8819f07561ddc0e28531100a14d444442d588164862090c36b06e20b5452b88bf16d645549288b67024202cc210839f16a510863a085030d4a170c55494d1118a455c3608f5527f504863a085650af6135406182e509123afc43687f3118a196cb0a86c122ae479c5b280e12992125c0908409084149461b888bf16d61a9416a8a5724a22d9407093bf166149461b882d514ae22fc5b59155082a14242bd86a509aa170c49389290b8e174c271924b0f8617a45a1925116a606a43bf85b51662119c06f82df27ae201440488630fea1214092840900d252fa928d3b729ca52328f3d2512632037497b515788ce11a45b284e3296945561b882d514ae22fc5b58b610cba15bc35284d50b861d0c59880df05be1bfc46188c5118e041c98a88930f0e1dc42ca853d03813d5616f8b309d7f1a9426a82e50912231437f48bfa7c222fa5c6c4bd092d22fe16a88be939b133c23494ce917f0dc452b8b61099e15bc45f8b530b8e17440df8b3101be27345b787b923d64bb45b28105168611a42118ebf0eb205c4aae49cd86e22d84267856f0b861d5c3ba83cd281a1e645b288ef09d219bc94391e716cd))))) (q (q (q (ReplayFast.packedGroup 6 0x358299bc1072c8a4cdaac5c0e1098e58542f285870b0614ac0e294432b1516be29785aeac8b037cb51563d8b0e178a2d7c0e10b5e1262b1bc0e915214f369e688a4ac43131ca88561b89b256b2b0ac4c70bc6544444c5613820e4cbc3cd879d0b2a5882a87c63f0ea1172e1dc883f108a172c997934b2a1e14da99bd32f020e0f3429b9336ac1b16f42b09310abff008c0088168abc318d4400536da6da062aabac38306a155763ba878ca8230f34a0855298a1e143418e52f98f3a14e497c54d381d2534aa08c7752b82504447a852f2696234aa08d5c111ea03a4a0854ada95a23d2a88c86b020e03849c7c1c7038a14ec9c754c182da071aa4ac56d11a551b625c94c09bb7025ca364d39ac1a05b42b587571bb634e233bc6772929387e0208e1ea8db15fca368196a9a70ed40e354cf878235daa5ed3b71b91525e9db8d2685b30b6409254958ce21862a42c6ad091551ce28594d2a8df496c2da54418cba1be29d4d13922da09fc7f5537d8c02184c3a753578b7a4bc296ec6d90f914a8e2dc851691a30eac46851cd8eee1a9c3c65075898e038443581070b2a1644a4b4f558cd21034708c84d115d381e0708ca09c0b0d6c5294de785ca59fa6f2c5e51bc3226c98a8dc69943328429d849a8dff1a9c17286fe9baf1d043b84dc78b7a4eda670c19f19c136d6a068e2c9b5b21acadf4ce181be33826d2c4ed2909365e9d4851a9af7153c0bb937c9af31b1ca39933c99ab16ecb684cc582c6064264ad3592681321e06089da990b133498486c708d2108c43794650b1a21523d9c7b30f61114e1b88452990712e48894c7d82422c7a635c2e307e1319614390e898b3108cad6889910d6525262bd4bd1089312e0229294960f078c0ef835293b704ec0a180dd096a125a468c3b1288121d60908b708db7011498144458122050a041c37106d6174404186db10ea2d8c709857d0a061d042b294131c06276c70b865d088a361c0b887590ee2234444384231c2213ac9f944459c2e19742be817927e615f425a84eb088a38424edc57d09ea4fca4bec423096e110a36dc08306e20dac43a8b630db6366243ac0830bb604822eec6390c6e148a2d7c875101a0702212c4c1084603a483a42cf877a4c02041c36b010631f41678425275e05e42d74425884a0dac0418c7d059e38f4b808e5d0bba0e746f245dd8b8215bc3bb931102a6526c1b78c828b5f0d6c6d2442586d6020c2d742f786b632da049c35b1b45020e041839d05ed020e16780830afe024c7aa842529564ebc0a981610ab25ac4b094425812615fc2de856b29564ebc0b0855902f259bc25a85df11364c549db835b1af5020e17b85bd0ad60b3c4be84251896020c1ad8d790eee2c1c98881532935020e28185bd0ad605e40418777276e4a8c98888dd11ce054c6d6934b2936065423385df2b5e17741b78545096a3214643948518fd020e041961302a6526c1b78c588107276c3c884b509ae12fc6f38de1060a0dbc62c8091293605040b0815b01e6020a625cdd70eee4c440a9949b06de31ca583c35b06de312a212c7430b7a15ac92b842507421d0c66296bf11ce220c530815329360dbc62b497d85ee16f4167897d2e0238ec6f1835b276e4a8c6d188e71cc64d2c1eb85dd2d66397a4bec74305ee16f42b582cf2e0225f42ef889b262a4edcb5f83a1199125f61b584cb09a2365c64a838107ae5aca496c8f108ef224c3b8442b812210aa17bc2cf06d624b40a9816302c2056c23b82f72c26298425a887f11c65b4c1ad84b512fa27cc4fa8e031b0e135c25f836f1c2e384463380910606020c554c0cf028525f625a87430b7a15ac92b84d109725afc4f789f10702381405982fd01ae49b40a180f3274d0bde70982f71c0e0d6c6c594eb06de31aa17bc7430b7a15ac26585df1132226c44e886b265e4c5444996bf06b602cc6c580d706de31ac048897d05ee050c71488c719aa38b24bec2fd028604ec27680dd132a387223bc7430b7a25f4b098a6110fe238c9db8dc92d7e11dc26880b30702035c97b497d8b7a15ac6e68e13276e239c9a585df096a132c25c8e071c3a15fc04996ce925b0b3ca55836b059e15ac3a1897d125a2c1ca4d8aa8960f1d0c2de856b24ae526c632492d83522c1c1cf80b30b7a384c49696be960f3d54b36497d859e0dac6da8b0712f936661ad8d86960f526ca55847715530dbc63344778a061d0c2de856b24ae371c9db8aa911ba239c44d8dad1106177c23b91cc92fb16f42b58dcd1c264edc496c8e729564d2c9ab8e06859f0dac1678c7d06e22e0a2d7cc7d1c290b3e167839d06e20b3c1b585af16c6054c3a1892d16ce298443f88e32d7e4d9a496c7431252249c2de856b03524f440af839f01665afc473934b0bbe0d6c25a84cb09722d0c5b08b65084e586c04184528b5f1d0c49485bd0ad60e7c0598b632d7e239c9a588830bbe12d426884cb09720e045b08b6506b62d0c96e8b67239a1024a8e845386de2c1a215c30302850b3e1b882cf08a62e0a209c5c126210b3e1b885af08a616f42b58b57276e4a8c3a18d9911ce2e249a5888307ae1d9c2ef84b528de2dc4a8884130e9a2e0428b840907422c7c1678b850d761a9ca6791f0859f1eeca8e91cb16120b3c59a44138ece0f5c2eb892f125a104c21580cf074225f2a88c2ff06de2c224becb1f082a) (ReplayFast.packedGroup 6 0x4eaa654c747146d329e3a187471d0132966938bcd077a345a651c7431a452ec62eb956f29665bb2582c1731af521f604b808518f221f427d4a778e4e0c320e5c1cb1609223665582d5acc62c5416a8a770f7232c44468cae94ef32bcabd8ca9194a0b54a968ca30816598c58a8567111a32c43a0940d10f62204435885d1762167c53b85f10a8e1ebc36086d91e7a329a53bc4e914ed2ec6abd8ca9194a0b54a968ca30816598c58a85670bde53dc53bc4f5194e29dc038897c85ab598c58a8caf05aa32b465286a50d765adc89080b30f7a2ec46585663995e598cb51573b8afa5902b9cd3c514c15b2e12492a6ad4f0f5c3b392f3249a1ec2a6fc42309860384a6f461f8056187c21e8515081e568e708866aa86306a41c88dfa9a070a64ac14c4f87120c7a56ec627050e5732565c175189d1e5e36680e328621e5a3b6c56f0986216c3b6934c956b1b1c264877527f6230c29cc86b265e4cf429c879694cf1ab43528d029143228455a839d14cd2a9e2b484cb1b362a6692a957890731de40cf83c51071299e54c8a67154e2b745d48add02422b2a54cca9911424dfc55a4a9995320d6c56e54278626509c9c6543d8eee5a9aa0dc77528794bbe36684692b465702975c56b2835315e62b83f0a48b4bac2d994768b3315f40c085d30ece0f84a3b85992d964bbc2d685eb0aba128c922406580ca0832129c77704a55cde3bb831304a550d62be93f291430dac56e45cb907e172c450932f0a5a50d2b9ac3db27c95cce0c09234ae6305dc0439258a7ab544c9ea8102986f30dca9756eb8b8a49f4b75572f897255e4a548898ae5b1eac37148498a1614342d485ab10915cae23d843908195ca62be85f0ae4f409485882c32155557e194832d21790b2e054868b04c50aee15d90eb2abe40d215dd72705760b2c8615727a0560adc8134d839b062adab92c01300160272088c1111f9503be07787ef104d5c8e40f8829000b07f4002826083ab0604af285b303a95c863df94f6a30b17048c241c981f213b40e4571f82a65692b74c4f50f7e17c2b4ec6a505ba5a72b4ac0552ab1121e431866f090d06ae09781ab03994e462759390a67f03a41da81c5267e5a5231ed6ab1f2218f40b185c90af20644b74928682cb15e48ab8164ae3b058c2bc92feaccb12ecb324379a2020de487c571ba0d20ca487c405180a201eaa35c63d28d55c6600a801b02055c5e37886f5244535e625d8d78ae2b11a4281952aae2727241ad8a40ae232074961863508c1542623484b90d4a54242f1570f91ce4d2ca65570d82ea4d72a46c1dd291a4b0a9efc7370635121e205851927be121ab85d0eb0f5643ba0e4c175266a07340a081ab274d05c60cf8171077a0722a88c62103b21034426881aa4df02dc1384bb1a4de1ba43c9957b0f86598c58a970b2a222ec2b85d57b0dd21e4c3e1836526fe3272b84c69d04dd51be0c8819902c2153c2aa817728dd5c1e2ec81a328e55c0e2b585e4adf71ef4abd546da65e21ac366946d0f2d10be25584af085e03fab42c28d07125b2418f801b2d095bd601d81f4856b08b4ae6405380a60ad40fe56e580b208fc04f56df83460742b69d0bd20a2145485949818caa2602b68c3ed06d648cab67c69d04d523362dd84d30bc514ae46188cd10d64d2c2f185e50b0614ac24a54a98b9a16eca54563da14e0cbc8b9549d8a1214343a853d789a652749eb55e58ece1eda9c8c0f92bca16742d084ad0b5f15640e6453d898e381c44c963d0b5d12760e381c50a7614f42c98595093a4e443cf56cb82ea074ab64c00d00160e24146826f0c1a0c7a946c48125195b0e014861d090249fe21e840c85230a44b62526b86320c6c00a8a7b8c0e0842446cca514f629dc2e3888d195255ec3df8c8586e602ca446c5730e820dac05987bf2a5a53dc2f78ca3194e12d4205940d00e2108c4464a7b8f2649fc059834b8b8e4eb216ac5c7195a0d2c6588ca524d6328c266865d14f62c546428ca709d60b52642c56f099a1d5c2e7965d0846321464f8d7902d605b41d2923b176129ee9358ca30afa29ec2f584eb194d0d2e656834b195255ec3de96a2869732943a0834b2826328a93fcca507da32c46578083176249fc27a92871952595c64f932906be327293fcca524fe32b216acca3194a4a1c16a8ca8a4ff1a9493f56bb8d8e4472b5bc3ed194a29dc65686bb061a1a9417690e8ad671d1cb58d3110a5a4c1ab54d6a906e22c52b54d6a32d520d6c64e56a9ad624ec465487452d515ac6a7596baad534ec46549663195616e42b28ca324ae3292b52c5bd0ad61d5c9ff88eb2ca623c43798476ad470dac0595663acc632bab4cc6c72896108c47894650b1652e2b31c5db194a04849cc8bb0a4df061c654926f2c8d54462ed8caf02423292703c86b020e381a2d7c5e30bca160c2d74ca181c2041c4359511074a1ed43608ca0ab17544444c958aa39b16f48e644a98b6212a2a86c5612a194a8e2b092a28e7b1d8c39e45198ac61462ae1c57f2cc53c6e78d95c2ad171a7cb7254b98ade52e253dc4bb14f550562649414a8eb1724a3a52df8ac64b7a946c0312519201e261880682ff05ec0bf48b783b622dab44c2e5199d55462de955111a559e639b8750a66f0f3499b5381a7024bc2b15c19f265e041c3bc962aacbf1d1c6f956458d9a2a42b0ac0e101be)) (q (ReplayFast.packedGroup 6 0x388c60186a501c24efc69f431382ea499c04b8198811b058c0a9887d011a1594189845711021a94abf43138aca17046cb87591b0e0dbca758c6684a315f4b0887bd0d0a02141669435096a1ee42e385db09f6094407e883b0626216432e86bf0ade054c0b1808d0fe617045308d97110221fc3ac88c911c6361c37e936329791afe2be85c72c221ee43de9435096a20ec2ed88590d0a1afc04687f30b82064403492df11c652f4987936690b3380c0908bf68d7f15f42e396110f721ef4a1a84b510761a1404282cd0bae3e4401f96a10d7e5984204817903520f8c77f86c128ce1974ad3885e90771a1470c8e331c1a300c35285c30f4238acb50966102f206740d48d911ba61ea61de97368f43170c2b1840b0a2e220443f886711c617b2342c73f2d5632b20b8c175039902163428171010a58443de87b90bb6216441d887d0f421ea243ece170242300242cc1a328ee20ec54e835b152e0b7c68b483b957638cc16f8d3e8f532ac416f8d348f43048453282df179903f62eb81a327ca05d40e680fb0f521e940e580fd2d06143c98f8025037a00dc0c943138e86175c70b812118024f0c0d193e502ea0734a3b8dd12cc21e940e58d8f06261d34a948f328d0b05c404296110f7a1ee42be85c7286a176ca0982510d0a056ca09943509d612d41d78e191c1a388c35285c308d2108c39a8e2b0ac6102c42c86f11fe11cd6a0981630d7e06421d7c08317f62fe45fb846908461a942e194bf0ade19745fe885908123e42128c00f13de28144f98a0127ee52fc4fc4171a86a12d4b0887b9075e05c430181dd03c2184430a874b2d560944a0986b505d2264c4c1898b130a263c19dc7430fe50ba606b82aa84a305c4042825105da0b7447f4171810a05c4128836b05ba0bb45484251810a58443dc808705b60cea0d2c36b148905c61d780852c221ef43dc857d0b8e50d42ed941309d61a140d2964101221cd406b839f07c605c4174850902c65aac9fb95712cea2ec4a61825082e305c41b58c2882e304ec06e80831cce37f473c8e511b8205c423484232886276a39ac88d05ba0dac68742e982e60b741748bd717a62f3ca5f8bd085d3020c6918d3129ea359c0cf87472e6d06960d282dd05d22eac0418c44834b0cec16b81a48d0b175c0d193e5274a1e94a3943af810a0b8c16896110f720cea0b0c16101aa06f219dc36b1ae106961b58c9682b7385c60080c7824238ca043c36b15c5021604281b70afa06542eb8085007e1a14b0887bd195a05d40bc83af02ea153c2be80872966175c042803f0d0a328cb0887b9194e171ca1a80af018e036406a86bb1962056ca93902a82b743a432b874301be1a946ab40c78b8e2c1463c85c7286a138c0da833a807f171ca1a857d1f2228cc0b196ab007e5594a3586150e6a32acb35408d9c2604845fe4085810e031c41d874d1952021c063883b0e9a43b4a1a96110f7206940638087012221f40ad809718f20234042925b031a15f42e38b3b1dce175c2da87a10f4a49346184b3b8bae2f24a948b3a97930c9c86f41a5ac221ee404380c71076023404287bd0b8e06f40d481a507462f249d596870c06077430886b505552f263a686132506328c8448325235520ee04b86be818f021cb0887bd0f7215f42e380c71466058cb559565296606f4b708e0b0c2a069c0d4925b074655c441d40c7810e58443de857d018e590434284a3995a1d0c25147ed8e8e3982251c74706aa36da076c1a90379031e5e480870e9a084cb0887b9286a061c2ed84fb0922128c8158475196240047d080a70052012c03b87d90fb61fb43f280ed018a031c13981210d762b8c35491c29e3b29940908ab09dff529c65ad6750f6d128e3a690ed010e15f4b0887bd195a1ee45e4943509f632d477384a3191a127cab988d10b8e51bc1d7c7a50efe0eba65ac74d195343b4651c74319512f6e1b58355153d2f26a09943509c62344b7e874d08ea32c487648d18afa526234bc0b902051a163a690ec8caf1d0c3a38c2088eb3f2c0868f7c875f43840b9c8d102e62f6c1d48bc882e70e9c1d78bca810f021cb0887bd0f7205ca19dc54f28e62c1405785b5041f184423a41738afa06440b1874d02c243b465681990ab205ccb888331215905ce342833a811f4a6c06540878afa171ca1a820f02a61a5ca09844f011e115432b874d010e06f40f78173191a3c9419a8f0082e707bc0a9939f0a9e05ccadb85d7063249341cf9432810f15f410794350d2e023c043844f0b5a069c0d481a5291a323418c95b6991b175ca50494b834625344a5925a8ecb0cb486f420f841e1a5e34b86bf8b8e15f465a4697ac221ef43a690ed195a1ee4a1a96f70677439c3b783670e8e3232107c20f0366415a107c57d286a11547c8874d09c6021c2278eff2c221ee4b7b85c70bae083c7649083037a422435f8ca7210a1bac84387a30d2e4c642da420f8e9a056c0c690ed0bae3b9c2ae87650f521d9c3d3965b041e438415d90df0676328a77fd4352c2215f42e38055025e3bfc227845509c63e4405a874d2d2a06f40c68f1d020202e477387a09e3b06342eb93c328ee48d49a487a90aba3c741938f249dff015477f9056816b02d40d18100a5031204ae74d7b9af642b2896c27f225935ee867827b1f9532c69408745114132b63a187471c5532ae2e38177160a) (q (ReplayFast.packedGroup 6 0x18ec6434c798c7202d461987650c7609cc63c8fdb190f5b8435e4c798c7202d461982730eca18ec4008c4586663eca619cc331f9209d47e24c33850209dc855469184e65b143b240b58c721d9413990cf1f9609ec85680b50d220124b62469184e609ec856863b1002415c35e96e121da438c28a85c91142030c3a18e608cdb3844336468f8c1a1af205acfcb04f642b4139863b100206f435d86bd0c1a1a3c875874b1f9609ec85682732d8a43b47e5827b215a09cc31d88012bf61ba40d490570012012401d90e31efa145445080c308ea04649158de320564394425825b016a1c5c44784910da6439a31cc76504e630ccb028c4518f206ec0da86390d221af231cc1bb0c7131e677382751db518e60db863920ae09d482846398c6e18e48768335215918e613986bb036e56e431c863704ea5b4c4508c871eee00dc63c4c87823a319a63cc273036e56e431c863704ea5b4c45086bb01b602b4812811518cf42d438d90be988b30ccb0282730eca3b8c85581b7037606d482a86910d7a18dc19a90da98670a9c3b2c273179e2ecc3b28c331df23bdc86b8275217206dc0dd804120c650cc06d95190036447c5f2832d21e930ce139828304f242ac7728ee3008206dc0dd80db2866006ca8c8be517bf2f7c8684be5871a2f8e39d831e97bf415419690da8ecb09cc5e78bb3219e43a47748ee704fa42b402081bb01b650cc00d81b720ae01045ef8cdd2a3217fc876831f0ec92f8619990ec97bf06dc82b8041071a54645e8d0df065a43b25e7cbcf050a09fc8674bcfa1ae09dc8744bb39f963f5c13c8fc897631a1c9e74bab8ace2d6a47bc3b92c2514d69fb84188a6714d42998c32901b203447b880910e20384a40453791de20143bc85372625225e4368805271d18b6316840f112e07a259dc5c903792b8ea15809b006e06f256ec3f921c12806a3b85b3289d27cea00855c93df0ee4b1593bc93b7108c2348c8724a5273e3669406939711a44e5498f8fee0494034925893170b6c1f845838ad612fc2c195bf10d621c444c88f30bbe1614a0f45838ad61d5c2c8858311d526167568019003e040a4c1d5af0d9a2264435932f286e50a24a2c03b032106ae0ba933503564e9a47fc3b719a9228e2e08563262121f639a8d8f06d63702433d61110bf00fc3e14859a6862374473810726964c4c41dc52f11a51fce9e5943c8f3f16ec25c92ee8e6b1cd45a68dc08e6b369c3cf8dbb0e6a4e645f2479f8bb6369c1f683811b811cd60908dc08d7f455c9fb464987861b343bc879e8b33129437144518aba11440cc43b183c6077c1a442538c4249fa002c6490d1a0b04002425184a2133425b8d5e84a3352c25d8d4483fb07f48f6866681fb17043a093a2810f53ac1ad8bb2810b0ec41d58d80807f0c4c128803f010a58443de87b90b8e50d42be80870b32499c0ba83550332273c04b80fd09f5021eb0887b9010a00fc12883130d7e021c39a82cd182e30a45368bf32a5e239446493fb0fe606745eb952f11ce220c2e194350d960ea460e973704a6138c5f38325181e4ec428c8c208fe715f4b0887b9010a094435f803f0b8e0c4c04387351852305c53682cd17e654bc47288c927f61a94a1a84b517ae1b2c60e84e32cc2303c3d08c208e6b0b349e18c17185229b4352878911ca23249fd86c124a20d545f342638646477a043c03f0d7e0c4c12880852c221ef43dc87352c2250d453b92670426021c131863d0e99098e13988a305160a6414f911f21b642f47ed868b15ba02a4407882104c65a7c1304087810e2aac568952f0756067c2e188e704a6220c5ed832527622284a75851915891afe35f8735810a58443de82510f720e7c18646bf84a215f439f96ab196258443dc8ca70626021416685c7286a1afc32b81751d5a037439f96ab0e8e28d47308d6701fa5a6c73846bf807e0c4c39f96ab2cbe58443dc8ca7010a0b341d583f110824c543a3952f1cc1197e286831e875f054c988431386d600fa128c03f010a50d425a96110f7a1ee42be81310272504c08f819902f21cd4128808306260d7c19dcbe317be0cec5f2431386be2f82128c57d2c221ee439a9435096a021401f8139282606640bc825106aa36a2128c1790322054c1aa8dc11b3a36dc352808d8b861464a05887f0b22238c3c6403f810a50d425a96110f7a1ee42be85c70bb600fc098941309d6047c41d83af10f900fe0429435096a58443de87b90afa176c2eb868504a2138c046803f0cbe2aec70c8e331c4638aca7a86a508d2140c18980b3073e374ca6893a1180500feae1857d146600fc20a95650c2a4eaa32fc5db0afa5844a1a87b90f7a021412884e3011a197c09086bf273e05d437ec35b17b91afea7592668cbf15f43a682510bb65844a1a87b90f7a0214271808d0d0a385c1ad8d8702f253ac0c996f7268e319a046c2cd02a6058c04686bf0dfa385c32f8c6729d6366237ec1210fe61bf47108bfb1c3a1a949e189450eee372a3f9cab914ca228435293c3128a1ddc55146fd859a1bf447388e5110623245308e2922ca4fea37ec5c30dfa4f0c0d181751d5a51dca4b80dd2d362a7237ed69110f91afe0b18685157638647198e2329ea1afc9a18dd32786300cb0a969b1a7d1afe47288c927f61b2c69f4313ad7e030c9e39484811b1a1416684b50626023455d8e191c66) (ReplayFast.packedGroup 6 0x554029827f1f8a04cc13f8fc5006e191c139822503fe4a14a30902480f30554029827f1f8a00ce019866a809b014c13f8155009a00b4019875d00f209fc123814680f309fc13c84991ef90136029827f04f20554139804d215a3f2c0208478809b0134323805304fe09cc05a815500a609e413f804d00f2191c121804b042618947e2807b0d5a103203dc8530fc201ec0c4866a80f31914323862500f2090c0918fc5204a42a485d812900be556424884a5216a1bcc23d972b109e21e426f85db217e0fe438887c88247191c13980b5847a3f1c0209519219606dc199905280f3191c13990ad1f9640ac86181dd008202b402f951921da0ccc1938cdd20ae437c300814b00490136109805304fe09e40aa8273009a42b47e584990082051ca8c90ed0ede187c028c1b720ad013603c831500a609fc139804d047a3f1c8138041028901360aa8079062a090c109862500a609fc345827903b609cc7e29025215204a402f9559009a103442888b30cd21ba485f83f9061901362488fc5204a3b6476e862507fe11ec35481b7216a19a482884a5115a22bc45981892176223c2fc884d0fbe01f402886cf081e01ec091875b0a26013444387f080f3084c0ff862507fe014c13f827903b60554055928500f222b445788b3109a1f7c20780b50486012c03d87cb02ae100411e875d9f8a19ae0db905088033f1c0db9052816b084c029827902aa42b486180b5047e042caf68f7c80f3084c31282730cd619a435486f3081a214c3f08079215a3f2c02095190ede43b203cc2130486012c03c810b080242fc85a858987f229da200c23d1f8e1dbc02095192195090e1218f79047a3dda121c243048e42a20ffc625103607fc40f4315842610040ec805304fe09e40aa8273028e0c5424cc273215a3f2c01d8479aa3206dc876833320ad1006109862500a609fc345827903b60554139825d057e0b0415e804f028e100433488af109a103423d8315016a3f2c09a90e488031ba43798401048e3f1485890b5217e04cc1f98a76880340ac87590e121ca5c2c2cc4315848e3f148128037026651820a3c2731eee3d9c0209519036e3e2c1998f70809f18941ff804f0eca22b445788b3103217e43e5884d0fbe576c282972b04a6103c03d807902de0c543ae86a908f2159c0ab81230fe21fd4435814709321624200853e8ecb013c312866b0cd21aa4129884b10a620643f095db06ca01ea0a2c0ad02890766323843d005a1894a8881d90d5247d235cc04104e64a52035c2730d31014e0aa90ab04e6014c34c90d280a71a8c0aa90ab00a61ae47bd8409004e436c3b2806b036e3f223b2c33320a91ae63518bcf176606dc82a827302aa42ac3518bcf17660104a8c8cd4849318d466e405382aa42ac3518273007657e486a861d04922f3c8678bb30dea546486d851d042608fc86086470ede199c456881900a640a409387648a3b09cc20dc03b252909260aa90ab03ef09ccac1415584fa0a1c7e4832f02a9051609480da804f09cc95e951b0c7e546466e8213004e012401d8249179e1474b65823d0836435c83191071a2e4454b6e90c703b602a41ff8647009e01ec3ec88190f96576c0a2833903ee43d220dc27f20aa434c86a90c1087a5b0c0c4804f10a61f8403d4249842609cc7d98bb31fae3f447b396cb047a18947ea8fc7087a191c027818900f61f6c3f081ff909a224420686a90cd1010e021841b253e107a0fec64703f905560db9054800f18e4139800703fe09ec0aa4007800e18e413982492b0614767c3827f1ef50926003863904e618ec12494e51f19092601d963483ff18e4855827304fe0922003c63904e6001c0ff827f04f6092685c94e5217d07fe003863904e642ac0aac28721ae539486e406b84e6546c400861b0c7632a2003c2730c72147463c80072562434c0ff90d50c7601a44008c9720aa064486d851503121dbc5cc400784e618e463c81ff0c761474958806915d6001c8849105100241740c881890ede01aa003c2730c7231e428e908f04e607fc9588069000e419c0aa9061087a1aec38f845f20be11f472041ff8e32092435c41558ede418438c86ba80d72e1c0618a5e800f0ffc05481db005209cc00381892d9655f488c8213047a10f48658647009e01ec3ec88190f9607640ff8145057a0ce487b928921fd001e1ff80a903b600a403485151142030c915885303222e040358155000d31e631c851d0e9a09ccb658d350c36190463c8ca984e65b2c014804519524a54109823d1a8a09fc88a91071a2e431c323804f0cd622bc459884d0fbe103406180789a8b435c86a90d321825b0c21e86472b4531e60348c789a6b09ccb65806910024ab40248c7998f209fc82a8cd58666436a63cc19118f2447cb6e910720c614545cc451d818218e4139851d2a362bacac883f9074632ae2e480ec95d718fc1398c868a3b32ac31c827319aa2b442e495fb15d6423cb6585770a3a2b1468b827f0902434a68bd115087a441a66ac27301863352575d3c915d6148a66ac5c92792200432085231f2215dc5c380711c8132aeafd8ca984e632a440086350c7631e2654c27304fe436c40086350ede435263cd11f0ede4452348d1270ede446a31cc2730eca18e405a8c330c761a444008049007631e413b905521a63dec08b8c9721b61454afd88a0992f)))) (q (q (ReplayFast.packedGroup 6 0x2040d5860b0c2a269c219876b24c506ae0ba857d033206ac1fa972886c305d475687910b1226aca49949b07420d822c4c57d26de50d2128c175275e166412885891a92357425b8d528b1305d42cc83d5275e16242fc84bf06b634622fcc35b1a3916660ba8b9c84a312d40ba93af07b24a1cb9495bb0f7e054c1288d551ab2355cb238d508b1f268425f89a48b13353425f8d6086c30d842c4835712c50d864b2879106c2247a2c4c3390d0e068c1e883d90a2616240ba8ead02ca524c69e9335173a592c0449295004a59ec18d85ff0c0e183435e86e70d061d341d283f507e61ca4acb8743194e35d46a68d612b42355a044c089032116261ac83571605155e3af93fd11de4c546cd8359166905fe5ce80f902fd146e2b6954a8a270d5c40144df91e621c479e449d86ba0d7c594449988461304363956b2859124e09089868917343c0908cf48803166489243098f72155a183c4f5250d0bde3af88fe85d723dc99642c78afa1efc98d423b8faa4cf20ffc4c904750766997886b0d8e132497c408783b207fc04384010745021e2009435096a171cb2a94132c22176c183830905d6021c17b82c7101a286c6638121199d0b1e1638cee85ef00fc17b8cf888f3561487842eb87ea4f92043d41306120c1c2e39655007e2f1c5dd8bbd178a2ad4175808710050c262ed83092732298a207c30914c51006200839d016510061f6826484770ee411d438d8b8612ec35287752aba0c56363853911b90c2653f812115090c1e2ed93e11a1e33d4090939917850bde01f85db1a264e640908bc6858f176c67f939902422ef2162c86109150b0ea95952e84cb4f8443341ff99d607642ed826501664e640ff426599d6076401f8ced0eae50d425a85db058633a427a84e919c629f41328ce485870fb40ec86e910cd08ee363880d01c212720ecc23b19d608ec58e81d9190908ee0ec823b057b02cc121c36b165108ee11d81d928261ba435d824314fe02cc2ed82bd05ba223215ec6a50dd24dda121d413048602cc17686e929f5090e059837319ed08ee9f08b2706e2343a0ecc23b04864dfc0ec8cf706b632e20ecc2430af6171c9f094132caa17ac25a937f26be176c0ec8d1119fa343c6068a8304cb1dd42348797111907662e1937f26be1a940ec8d13150a330467f8775156a0e743af8ccf298e0efc087966483b34dfc9af81d916560d9466141d9a6fe076412ec7750d4a170ca258253a6ca23ba121c57b04862eec2e393e12636170cb2a8bc5178652bc3de8bbd178e51e4a258775177e23bc3a09650848715ec12185c728264f8498d96550bd633dc53f8cf50f7a33bc25a825d19f1090e129824284bb0384a25880d11e621c4a4342538af6176c2e3941327c24c6c09096550bd61ef46898a851a1e33fc25a880d163609261ce8cce8487176c58f8121165107fe0ff8bb8847733ac11d8bb926fe0bda11dcceb0bb607fe0908ce283e325f403489da83df201c42a858f176d076e1f096d483b332ec1b28b2083a74b044c0419b83360e620abc0b9153504f62e0813c82ab16ec9eb41478ec20c6a016c02d04a505161088254827b158c28d40ef81c62ef205ac047083101e60e981d10ab616cca9b407789ca52d2029c6070d05013e02784bf2771013e67384b919c500ae31084370dde10347088664804f09cc0aa805304fe013c7e281b720a202d41d180270706048a013c155009e09cc05a83a306ee014c13f8fc504f242b401390b3036e41440dd8edf1db61a2c09e838d289a042c0998129026e3ddc8129727216a012c0c4802b015603bc13290bb104a01e43ee8076827b0554027805304fe3f140db905102470c9485740b582aa013c0298279016a42b2077c0ab058e124c077826480f3084c11d83090e1a42da027c02700a609fc0358fd104e60104a8c9109036e0ccc82e4027804e055402790b700f2414419290af25a201ee19990bc80f30554027805304fe01e2027c02700a609fc0278fd5036e09cc020951922320ccc830404f80a609fc351827300665b2c5d9403384e60922013c05304fe09e40aa8033087a009c0278079836e3f12027c04f036e3f2a027cd03036e3d9a026c5790a45009e019843d00a609e40aa802720a23dc46819056804f05540298027006610dc21e827f1f8a42d41398279215a01342c490be804f00cc21e805304f21a8c013833321da340c7c5404d826604dc7c1403380a609fc13c8155009a00cc85681ef1f9500ce0268053006609fc139804f03de4a5468181f100123d9c2fd820d1f8e089c0ec404f84ba09fc345827903b609cc0f780791f9e0fcc183830900f63f1c32382bf05823ebc0968f67005a089c027407b80f63ebc1638fd90ca61c4c09e820c80f7196c204812d02623d9c22f81231fa501e615e82c505863f1c7ec91a31f5d00ce026865b0812014c13f815504e63f1403c90a900f600ccb9383f3060e04cc09b8f77216a117c091c23b2b8d00ce32d8123041a194c019412388120024009805901b604dc85a845f08f6350a019c03300f6409485d812308f642d409b830b0e4e42fa091c625081a1914375868b1096223c36886d3217e1e4c24983f90f861c9c85a40b587f242fa03dc0ad025247ac183937f2bad01e6029827f0d1609e40ed81550c8e01e403d8f77044e07fc0ec928504ba0b04027407b80f2) (ReplayFast.packedGroup 6 0x282439a8b8d0b8e174c008850b0032252c6314735940e28243ab89ff098e28243bc89f508d21e5c4ce46c593062672361c8eb0786267216cc2d913fe27d41d787b90b8e4e4c4f884c30846584449487770216004400f80190b861b0c314894d2636152408181cc8c53067c31446c3833a14c44a5462982da5a5a16cc3af098e16f416c923913e2145eb1f8a0685b316f449483af098e281c1b289bd12522674467931d129901be037899d01c60b62283d46d133914169bf87348383158492b40e78a2e0c9c83740e58d4a041c2de8777098a17340cf81c101ca039ca548d7d2a1214142838f450d861b1401886288eb305d44c24713880e142c379c1b32571187e0cf833911da187a377d4ad27191b4e36381848a6305b429845338b7e14ca367c7850b8e5c1a332c3ad0cc91aa6367852f11a6226444d88350d511b3e2de87770756067c9898805106e1aa698a837d064e4d0a335c181130914ce1d685370a662222332c7790d8e1e6a30fca4314764fac4ea45f98ba6171c0d494728b1305d4756858913090ebe51683af06d627da2f8c77511b516662ec81af28e50ebe1ce83ae8a7f1714b2443af93be0ebc51486130c021d2c51684032c9e2ea451543af945a15940118613063e277c2e08777075e14449be8a2d0e8a004430085170a370e849564517a0de0c94b1c424b84965bd2271c1031d590f261e4954a892f12d4b138a0e889f16ac2d3855c87a30dbc1b88b1284bb0a6495e41f18d6635fa0c2c42308163fc20bfc63f2cf10206345940e808f011c2de817f07a20f541ec83a5010221f46978d7306b24c9c59e88ef2e3a4c54a318d648103011c04083d107aa061468a8a8909ba06ac68f971d165a48bc44d9315239a0e8464e41ab8b7a5c3ca314185808e16f404083d107b20e941ac81852e3a06ac5458d331a5613743ba950483570e941ec83d1008e0d640c2971d02de0f540f8418596822cbc99388ef262a54bc59a4047874a0f640238d6f02fe35ac1ea8d210ebe4ff4477931507a234b4a978d5282df011c0b7818507b202041e883d5074a15ac2de81ab1516345469984dd0ebe30920d5c5bd0ad606141ec80810eee06ac54984dd1bc2177a0d5c3a50e865a920c2c04707b205fc1e883d5074a35ac43e8d2f1ae606ac9934047808e146c1ea83d904ba125c22784e3030a2d02271d28709c6145c1b28d1b28f23472227d2870af617640ba9499089e1154b7792ce8a2f2cd4a3c8b36892f05fc1ea887d2e3a0d6459e425d8a3605fc1ea825d10fa0d9429f425d892e1ddc023851b07aa0f6412e8d251ad235643ac85650b821d0435294690f0e054c47388e31106224c28b83630ee20d942048c470cb6376c5a0425d8a36125c3bb8047074a4ffc477931504ba160e2e093b284bb35442e3825d2caa356a023c51b008e125c0bf83d9074a352c6a78d43284223bc2abd3152a5d146e02385c71a9a0fd4a7842c58b9a11a444582c4808f0f640238d7507b2011c28d93991681146e1ea83d9008e06161b28d24808f011c0bf83d5074a061443e8d2327fe1d5c9cb851a8a7f4e6459e4185892e4e3424b80470b82061228dc5630cba375a223d4152699011e02383d51a3e111c9cc8b38888f0d946b3404787aa0f640238d251aea5c741b28b40808f55ec1fb817f01020f541d28447008e21f4b8e83651679111e223971d167d111e1ea83591a45011e94384b50aea10d49ff856f0eae1974478889310b61dc439f964f29aa1024023844700d2526428d8b2d00e22a2228dc36306ca34a4581449787a20f5468a835b1a610d860878f668697171c2f7417f82fe1efcb08817f0f7e55ec04081a30b8e4c6cb9085491d5a0e841a593d503790d2e0568c5d2ab10946a5280b50379087e211840b08d225f49b0849682ff0f441ec83a502fe34cc69692eb1a6105fe0bf816f2e3a0f541ec83a503e206aca10835b1a4907c66ba8d230b7a359c9c68185a60a518a0bfc3d507b205bc0c2817f06b234920c2cb2d1682061459f41ab8b7a5014477417f87aa0e940bf851b1a4505fe1d292ea82df0f54690835b1ad90576469852d27f902060ae808107aa06ac690408181020f541ec939103e2087c691816f1ae20c143df84f52a5a35d46b0957b0be235346ab85cf0ebe359c2af817e843f02040f883d506ca0d2c43e41f1a7220f541ec81ab1a4a3474691825d1a3506ae1ac808082ff12dc21185030b7e102c3e888870a7e218c42b887103e102061ec808116820f4459783d5165a0e943bc938d284e23bc2c39315276e2cfa0aec08107a20f641d2815d02fe2cbc5a083a10aae2c520bfc35902bb02041ea8b2d0ada0f6469283d11a2a1de42de8b5b1a3e068c9e883a11a3632740ae92551b3505764cc89970bbe5b3425a817f1a3902061e880811a620f6469983d51a2a1dd40d5408182ba05d41ea83d9074a02046928d2313323ab45ce8d3d2732037468e8d190b063482040c08107b20e941ad8d750ebe1de410f85b90ac20944475421fa73235b20d5c759010215941d28251043e0d820aec3d5132e0d6c4d84081810205d499a83d107aa0f641d2825102ba15a4b8e8d1f1ad234ac3af87790b7a23aa0aed3af133e26840ae8d46810305d40d593af010106ae0d58175275e35220d5c1ab2e3a358a0d5c435010317641ec83d502ea15f464793910332)) (q (ReplayFast.packedGroup 6 0x176428586648cc7068c2ec850b0cc619962e48c628cc74df430086090d024dfc30787c10d6a328c93d8b4c8a6701bc295c7910eb1138e4a889590c1e184c30087610e921ad44a9874116490dfe1ad887c86bb0dcc491430f898e131448840738e8228ea037c06f06d601ca0ffc08306e62462051c7410a5501ce03781ff14820ebc039875b146e48dc44c932f0146292c3bc83ad2b8226ca051c06f03fe29041d78073061e24e43ad8a37246e226408380a312ba0d7498e89d0861f1d6c51b8a410b7215841bf8a452472086c4b8891305ce131c2ef88a5098e138c187895c89c7068c0ba81cd01ba263a1bfca41098a138ca6541ff875e01bc039837f1272504c9f0803f12262914525875903fe25721bfc06f00e6504c1bf88dd020e028c4ae866b06ba27421bfd3e106fe2912161c95500ff0484510407380e601fc3e483af058628545228a3d097e1ddc2de95ad276a226a161c3af0586290450b84c52b5a138e44d931506ff54bc51242c38eee19ec3a1824524424bf4acc409f8eee173423482c280ff174c1bb850b0b8e01fc04f81a58346318a04fc5db00e6027c4ac8a450242288a04fc07f00de0ebc04f8a171496199447988712612289204fc07f075e027c4a78961098259744a8409f8c1e01cc304807f0dba19ec04f8083075e007c00c81010cba445c81886c7024b038448a409f8bb60dfa03fc06f00fe00fc4958373142d01fe039806f075e108c04f81250ec2069426084e3010619744a9807f12a1138e2e6895d146e28943bb85c32a5e067cb8a4363a2da407c13d91a0824b00fc2e3801100465c1c3b0812509c61e941b185ee89c7171cb838011004648d42a493f306c704ac0b49674813f171c00f8019013e5c1c08181259d5a5b7c2a487a52635027e01f80110032026c33d83af0c26007c30081010ec2590c3a4809f024a257447e895912a601c432e87411f55049609283731225049605188090fea05b40cf83ab098601c407094df06e6516c09286f11489027e30986010e9219ec47d8939123224d449880e12c661d04822407380de0ebc00f801900e60d8c2718533013e040401f87b90c2618043b087490cc623ec49c893112321d04070904e8cc70dcc28b409f8f72007c00c809e8a67171c1d783770c1e184c3c2970706d62894489842112b9145e2118a251226257425b862889c73c2427a85d306ee173428584e308d2171c63192870eee06740d18517149628dc299895c8a2f020c4a9965712c1138e1bb85d30a16171c6318a250106068c4a8436386c601ba1bfc12114190d8e1b58a16813f4c6c2a484e280e701cc5098ba9142d01ce039809f075e15a4b66889910d6265406e81070b7611a425f806f06c60dfc4e883a70a2e522c4ae4517823e0d7449c437f86fe51744ae437f833e4cfc4d943638ad23784b6642d981c626ca04fc3af013e01ca0eac2771fb9027e25f85bd2b5a226c98a8075a76e2892039c06f06d62902037ca07013e27fc2b583af00ea242426381d512d616f42ef88a50fee01cc037892880e701d43ac8072813f281c04f831303aa25ac4948375140d027e361807380ea24240ea896b140e0ebc4a680e106ea24a403989ff0eba0dfc504407386ea24a42858405098e562c3e583c5077a227450489bd10b63234039857f13e101d60ea82d913fe1b3c3b2896b140e0ebc03a87b90f2e0d8c4de407592d6281c20180110c12180400c85172a6a55ec49489f10d06027cb0f866300ea3e9a367ca0705b227fc39a86c386ee183c30986ce85b30ebc16c87d50fa21b0a3eac4b913e91f462dd89f48d87281c50487570ef215ac36142d983aa0b623cbc60f0c121b8450042d985b21d964a68083140d1d6e2bb8a3285b325ac50383630eb5075650383af05b224240ea89290eca27fc3cb84032a3a27c425f8de10f97100ca658f9113f51e5e1d782d912120754494876513fe280c2628a070ed715ac6f24765940e174c2be973b010625340ba875d191d145e4fa97292a6a55ec25a84f513e227ec4328a0283ab0b6448483af08060754501951d13e2145c4ff89f509ea281c20186130c0212dc94389fb2c3e1d243a091fa8a2f280c4fa84032a3a27c42dd84bf0a2d075650381d5088f0d944de41d583aa1ba41d7860f0c12111c21a867b133a1b8436591168ae7585ca8d964e884b067c2124447940e15cc16c890913e2111c98e873581062532223c3af0dd259344ff84c5140e28243bc86c7285a23d49a5957913e9075637482d91212281c1d784030c1e1014304865b0cba27c4b26809513fe1184262857713f627d42dc94cb08d222644c6886b14120d944de899d0dc2233cade894d01ba0f840ea42d985b2280c39a84470eba24a450387770ec227ec4fa86a520191d862ba8a328ebb0c4c503452b8f164c549e0444785b2280c39a83af088e1b2c4ce44479406281c4ff83af0992042c20184050a5627eca658899113a227c435885b1192111c4f8875d1252025c2bf84fd08b91d761d78a0713fe14f44a683650eb74c744de452b940e27fc26484031f2224a4917852b11322274435885b088e28cc2bb89f08e6b0ebc50184c9140e28243bc86c7285a23d49a587352e0627fa39aca03075e281c50486c70ef250b4478885b11e621c44648447267227c2223c4c90ade1974211844685b3281c1bb83af05b2) (q (ReplayFast.packedGroup 6 0x489a187c6cd076e1e7216cc07505b20bde504807306be4ca44ea42d980ea01cc2b583af05b227d4b6687750a0e226216cc073265217646478175059f0d6c1ae42c78e82284203ac77f0b32172430980730c021d2498e83df0bb60ebc201840527ca0b1c25c93850a92156ca2493550f921b04387870918b2116c03a8365137d0b1e4e18365125d0afe03982bf06d6253215fc06f073a252210dc4a12ab9069607080e91201049601390e881ef226443580f71335039607486cb209101e64ca80e9133501ce03c8a2500e601bc4f483af01ca29042e9857d034a285c25b812512ba05d499493c3191d049603983af00de27a44d981250c1e007c3048019037e042481784f5148a1b842c041a584365932072c3af00de27a40398079136604945128403003e006424b81a502123e4451b902d2996102c44c8a1710d603920d2d62d2786281c525932905ee2742092c0dd01d22b2c4ae407980de01e44f440e592ba01cc1d7801f003226cc08480e901ee40bc2798a4480f30e7449c8369140d01ce039806f13d217e43bf8a4b12260ebc307801f0c1200644d981030dce038ca2f407392260ebc16c801f0032040c03c895d122601cc49c8a41075e131c03789e90b7a4fa444c886b01ca1b04a9c8a2481cb553c81a89b307be1b34525407980e60ebc03789e91482244c29e8913127203940d484c70bae1dfca3985b727d2226470396210d8249440d24073922601bc4f483af080601cc4ae80791482131c7c88a37299622647039621024a06964e883c713650496360925101cb292c36689b280f3244c039895d0032007c08089b3075e03843078609007e292c373945e80e701bc4f4801f0032040c565406f80e601bc1d781a5148216f4072812512ba4dfc4e882bf122601e426386ef14950afe9bf89d10eee28944d983bb057e1e7c52542bf860a1922092c0e500e6069452083af033e049449c9301078226ca092c4031f2204940d58a3681cb01cc0d28a410eee23e41d7840307fa183c3008a45144a1ad415f819f01ca24e47c88a370a061584b9740e58d4a16f43bb955302da226444d80e52ca10afe0398a45034a29041d78a2512ba14cc49c856d2d9a155c44d41a580de069416382be834b01cc49c81a5057f01cc522806f0ec228dc2e383af0c1e18243008a250d6a1a9415f87bd14961b74b5d42bf948a1a9420194f112fe285a0d2c06f0b8e01cc1d787bf0a364e2c9c98517142d049626384bf1226086c50b407f8e8228ba03cc01f00321eec1ec810300f101d6201892f125624c425b8741081647ea039c06f06ee01d4039812500fe184c30087610e92069430986010e920044307801f074209bc35e8ca3255a565c24941a58b8e1efc2f787250d2105be95680e680ff01fc092c0750ad601cc092819f02de06942de88d5127a0b3c4ea41a580de1eec77d83770046184c19090f9033e06fc1d7860f003e182400c82710212084486e9039219a0dec15f972f134505be03a8073024a01bc1d7816f06ee183c3098023003e3bec0d283d704e20c7c1bc41a58ad6067c3bb972f0b7a2354513416f82de22646fa416f8f76041cb15893d1b5e26da039c12500ea067c039816f147a24d498083c1135d05be1d7866500e601fe03f807480e701bc03a8761024a184c300874902de06943de80730eae30d43a08930834b1d8430986010e92171ca78867b0d2105be037812500ea0ebc3078609224e1ef436e912302de58bc523416f8eae1b1c61a8934824b01bc3c881a508063e4403a81bf00de0ddc1d7860f003e182400c8101061e1b74092831302de0384b18903482df05bc48a43138c1e184c2e995a50f0a1c4a092c30f08063e449be83130ba615f46478ca302d640dc9f8812486270c3c2018f9106260ef430f431388822412187c4031f220ddc189864f26fa5c4c651830f0cc6038481b466383562282327c61300460f5c18f92f2834b01bc01181a50c9e198c3c889150f765a9a331c66308063e44651866b06b62412335c56b08063e4410d835b138e270c4df85b924ad198e163802314861eecb5397128c9f006403a81bf003e042c08083af088303842018f9126fa328c81b41a580de0b1c2018f9100ea067c1d783c5034a05bcb0783c50ef20b1c2018f91033e28bc51080e10b9a11a425e8441112d06963c8806e82df243caee88a080eb01bc1d781a500ea05bc16389550cc6258432784b912a1198e03a840302de3e440d2806f0c2618043a486628c9f100c7c88953058e25542dc85650c9d198e2018f9112a61d046ee464f8ef21d5c47583c3128105be03a8371123101d60d2806f06ee0ebc285801f003217640d1937f0a66146c327830502063ab4b6f854902de0f645198c630b6e01d2327d37f034617641bb850b0c92318c2e486628c930f646fb40758eee19ac3ab8649078623bc47a9315269601d44e4879f138501d632780752d9a0d94499466b93aa0d9449e451b80de068c2ec83770a16171c271d35f18c5069603783770a16146c2e985c709c64d7c0d244e389c6146e1d7851b12aa2564332c4c50ed5146e037937f0a66146c51986638c2618043a4837700460c8400883a1255a57fc07345818d9640d228dc06f26fe0ddc008860f003e182430080190a924d7475686dd0422040c33182ff0cca160404a851b049919962a4935d0346) (ReplayFast.packedGroup 6 0x6dc01281b502a11386206887709c11d96139827910023eda3aec75d05020a1413b91348ebb1d647f282751fe91d6613c82831fbd1cf614082851e1d1b6e95486db0a45098e19882628cdf19bc70d40cb915a22bc40c87e527de000406547358e4e1402392c4811e851c4e31b949c8ddf11fc7a346e189b2137471f46dd8a123d02367c019003e03fa362c56327391b0e0b680710ff91a6e34d84d509a22b0234dcabf09ba38f2341c3690d030dac5d1467b8cf6404c8fe847f2401129e2ea854b094e16d233dc67b242211f480f467b88f6120480a466f86d639aa335c3e3237a0fa2332c015003603fa1cad24907c50e4e1ca83928cc71d8c96a4649867e49aa30fcc331af514fe150830c808f14fc4d689b30ad6192425a85bd0bbe226c98a804728f626da023c663008e01bc36c861f133a0f643dd87b50ab64d72331c9b30a7e26b403780470c92268c2dd84ed120213944d08407080a007c00c80ff096622a436086d9113226dc997942e8c9f16f42b58b95285d19260238589136e01bc202840709561b0429f89ad136615ac4699331285d14fe0378047061226dc4d98757080a101c27484ab0d821804a1788ef11e219bc449853f13521d042b287711346196c31692e1134114fe0378047136613a4925853f0f7e247c1b9899c8c5b1d04a0640479346011c4d7806f1366171c3b09655135252fc4d04047808e1824300860f135e26b40378407080a18b427384ab0dbe268c26891130f4e1eaca9292608c5b268402386010c1e26bc0378407080a1ad431684ab096604c433d82d88c5b1b044d789ad13464b9c44f88c909ae1a94a2089b2808f18b44d78901008e0b941d08976808f26cc31689ad135e240426e9703113e232448089af0c9e007c00c80ff008e4dfc9f286488c9f01bc203840509661b049fd89a28c93247c1b289988c5b267430fc36b1365172e1dc85ca8a6705cc65242df85be14ca2fcc0292bd50bde2e182f6806b00d431645e98aea5baa15ac281056907062dd81c08a37143c28d450784fe141a1c5c2790715173601d96e48b6f31dc0374599ac7601ba254c5a90951163e14d9602891302f42444589ac4601ba2c0d62500dd0b4e16d82d301650ec62bd85e8840f0ec410345578d3636e229ec5cd1af914ce071969a8a5713546f3451b8a9e59c228bc5bf2815141e34588b689c71704a31445386d6114a250c5c5271112660cf8ce107821fca24bc7810e790e2e15880ab2be1053e1c5814f2531124e14182851f89088e194832d22e5087610e8c3b046e08d47cd421d843a08941118f9c842f124c10b821d044a4502249c493045208c48ba4493a25208dc89544658bb216d42a781ce888f565483b444189722b5a1fec1e10016007c05b8464835b592c0d643af8e861fb21bcd10f0902440a1afca5914ba133c5bb43219f820c9c7dd42f7897a272a16cd587059f0b3c37686f122290b3e87486eb21cd06b60e881ad04d10afe17892b703f50ade146951a834b069486482b32181069615b82ad21b103de5fe8741180501e69c2855b26a901d61db941a80e7020c1b5890880df01cc1ce806e80e701d4039807905ee04844fa407980e6176c03a860f0c0201e43e482f71406020c35a89f509fa4f6203cc0730bb601bc03a81bf075e007c30480190106040419081a5207240bc3e2870f0e4e494410882bb06d62672037c06f075e01d403c80f7057e27b416787bf13c650444cd42cf857e183c03789ed00f201cc1d7860913ca1f0436e86c70ec2184c30089e10e921d0489142bf80de01cc07b82bf06e2249215fc64f06b626ea07bc06f05b101e616780f700de0afc4f183af00f227642798c8313b901e6039806f057e278c2b58075075e12fc2f2889910d601e44ee42bf80e601bc30986012af627843a4953281ef01cc03782bf00de279403a8073075e0c4c4f1856b13ba03dcb6643138af64c6a15fc2bf13c90b3e03a81bf00de0ebc00f80190202241c0709038857f276433d953080eb01cc189806f059e249403a837313ad01d615f806f00ea0b3c4f185c70346176428584e2859f0c4c03a82bf00e60b3c499835f26fe0d944e4435f859e01d4039831306bb24cc1b989fe859f0afc99482cf0a920d7498d85f90efe0e743e1435d86be01cc18982cf0a924c6c3df835c86bf0afc18982cf0a9206bc008802306be171c51985eb09ea05a4008801f073e52221afc35f07da0ebc30786090dba1f0cb18912486bf0afc167855b0c1e18241ef944729761ee437042cf857e0c4c03982cf268a0d762238928859f01cc1678313857e17640ba831306ba0d7c2be9329191d0d7e15f83132c5a01d403989ff26520d7c4e4435d857e4f0c189c2bf00ea01bc2c489e282df21bc478849880eb0afc03a852b00e601bc18993290022184c011860106ba4df418e95ff073605ba1aed3450a9228ca190c4c709722432189c92526fe0d944dd407580de0afc03a82d985ee275a03ac073075e01d416c831314121d5c2de8a330aee1b144f8431385b201cc51985770a9201d42e484031f220c4c1b9893c86275c1c3b980730ad60ebc3ab85bd0626163c9ee88ea8627260c47f8a0c85ef0dac03942d980ea0bdc1d780730ad60c4cb668899265e0b642a493dd27fd0c4e30980730c021d242ed80750f8a287c3a089a3075e183c30486cd0dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39412b8c2d24fa237a119c5c50aea530c291823281cb0bfc73d82570dc635d409780e484a713c449985c5275a24c4b7d8599250e13ac2ba8861274a24d47228e5b183a170c35282531b625694a5b96410db604e4b7b8c8b0cc21162129c77504a64caa49ac575250e17149d696fb0b3213c44998861274a1dd425a85391c82305c211894090c31dd494384b509e2218449a85391c822e1c21189491bd2252c60b95a91aae03741e189ce929705b42128d56929324d42789287096a14e4720842310c21dd49948c171283355c49ec3cd01d2273a49ac8610b8a4eb42788931250e13acb7d8e5b0d4a24d449e8ded079e4ca460e86e31ac20f348f7493daa5e237499794591ac124d694384eb0d923582430d28709d613c425a886117220d646d848618eea1b1c29c8da91c822e1c3af84230ae251942c587f88a731b1c3ba85c30d4a11a429c886111ba479a244c4890b6924ce3018d0d046524c62ba8e0b0bba08ca2cbc59711ce4eda34bc6cb2cb118ce2be8632894f01842a585b5094e1a5a10ec217043a00ec962492b899656b245ac45306d20d9c58845b18e92039a2d7c0f909da12bc45a85b10b5d249622992328457472c8b9822b1f59098e49289230506098a492c323064e3fa220fc41f22a60cc48f249239fc644ec142914c80a717fc029491fab022466192825890a3101c428422f845e08a47d14911880a101c255806e920f1014203806f09da22962559425240612b2362c5bf0d89013e0278cfb19de132c6724851880a241c037425990a20964452906c920f13b4256490584d209ac009801b0c0a1834106831f0691022694a8c4b0111240679d85b48ebb009c480875d21d1240601390d68ebb09d485c44938eba124c85c82811fad1d768568c651f9513ee3ae84fa91ff0f046ba48fd84ee23ee8408327211123e601d823f252923de142918291d70c9c46ad1891fee0a148cf48cf919e09dc13f9084919f3ee413c8fbe900320042ff96f2916f09ac13485fd255d219643296c9255922ce13a82811ff1221e443914889f713ec4598287225922ce7f0827d1fd92296428827920e5223e44788a51d4d22a614195b52db11fc6b8d87f120ed229e1418323200d2296452828306463cc2452c3231e3d223e44788979e220a14781488f86460a1c798488d8ef2067c1e295491635222eb8485b491132224197832321012226adb906c910f462c13d900290f30c9c78248539fd6452413b913884b3096413a885290ef58f4437c331066641da432c5fd0bfe4f9c137485b8c7e337242bc241254d214e197907b04fa4212428d07d20f60a0c835484d84ee09e47e1884b854e428a41ec83d05060a147b4483d9f2a0a047b54823859a564c1418281203d207e88a9107086e443a40dd05b064a43c2406c77b0e661eda07dc0fb10e5202646186fa900f0114b7985ff2585200e3a391268e4708bc11a91408e1b068c9e8467788ce12aa319c175032514cea1d8c3d0df1142e3bf839889f71d748a1918704f63ffa247c3f1107e21140aed32f26960572227c2db076e4bd49ff4085810a2f9c1d38bf2883f0c8c1939172836309b4901826b036216d220cc385078f48fc24743bb979e2eca0b9c1730a6610641dd83c717d51066a678bdc85f70bec8d58323228d0bee198832722750bae7fd8327200108ceb27930b29a9089e3128031081904c605b8102825b43947c181171fa504a63db87110f6103ce25284fa807b157401e85ad0b3604a4098812d28ae1424b378418807b04c42ae8ef30aba00f411981310b3604b422e85eb01e616a42848e931de210e423e8e3f1c76380c71e8e39095603e477e8d430d82301c1da82eb1dda1eac72140f38aba00f411981310b52166c096845d0bd60bfc17d8e931de210e423e8e3f141631cc6718e3d1c7203cc255928b2346009c7708ef7044e142c77a423382523a8201ec55d02523a842ae803d025a04c422e841f0dde3bf43918ef31de23a4c18182fd0872338c6398ef704663bd401392a5044e3b8201ec55d2d06113c01e441f8e3a3bf201ec2fd06064a4c094812d0262200c20f803d10123b8c403827f04f63c3a20fc5a90a1a142438687190c66202420b841f0d42003c33b480385fa0c0c949812d100608ce7498edb1dfa08cc3918ef49013142409885a905fa16b4a1280b72c964b6c25585fd083e00240848385039d201e7468eb51d4a09f44018eb904661c8c7594805804e3f5c86b827b21710de61bc8fd28fef09048d147f58c760a9440047f384f2044c158838b10460bca1ecc3d914d51df63bd877d2682556a3f8c32522a51fb62688a992a5d1faeb6096f08fc31ef479045238c6618c429147df801a02723edc57725391f662bc929c8e4b1d0c3a38db68cbf143c32f46ef8dde1c947a647d5a32a582c66847d18b5a166c0de47cb852a229a3e0c455282d1a263448f528edf3b3c7ab85151e8d127624e8b168d131dbc7ab44638dda1a2424086ae807b14242a585411e1a486401e84628ddf11f437747b5894a1c3cb9646d18d1a1e7c3788645105220f436847a7abc6209a3cfc2b32bb11e7628685092a1d1e5e42987eb01991e460cc81688c97153c2a081988a17192c285474f8a1a1424318874e8c5f1d1c3a18d048a171434285862f19ad1e06286850f07060c7a20cc50908311dae2a08cca82a3) (ReplayFast.packedGroup 6 0x12ecb4e46cd87da22d22d2c2850eb106be3bf81ae844f120411342b58c460ad2254c5a5095115fe36b86d50db201bc30c44878b7e121a228c57f08a11a661cf94308c6f155458241cb8baa072a314c4bd0c5114de31b8c8688eb0f1429b43619eda11d408983608c9b1cdc3ec45238a4619322b9c6990ae5137eb0a8bd701c63072187c6cd09be0c3a36dc2db1ae9168636685a08d970e1440244b788d212da0f7c405080e07ba364d09d2d1d060e0c18201069d19861c193488bc701bc2768910896f12dca0c45dd86aa21f22e8c6f9280623142c89364891f0edc24745a189721684a9d45c58d9a137cae045af8a12177495d45a1a8fe178a256c4ad00dd113e352844e8b3f0bdc689421f8ac612dc10f459986d22bf22c6cbc5183a074c60b458b876e0ee45eb4533875a0ee45f9452b870a0e241a644fd936a011c012448f85b6123a0ecc4c90d8e076440440658aba195403240eb8fde03aa278d2cb108513062058c0e84a7130412941298ece1dfc1ee8128898743bc1f7910089370f7c92741af87be06bc1cc402b8c8a00aa23bc355169511ae98b88d2889f134437d44018a565a3493943fb87aa1b8c91143f78ad61fb21eac3f707aa39bc3648d5a87ef39cc74143d58d9a1b1c6b243d1ab6613f21e7c0df1ab50ece3be87b287370f44a7643759a0a0d6c65e425381d21d4a0f7c4b300dd024e1ea81ef0126304a0f7c3751bc6094c73181ef2bd239721bac39d07a9094e1d98e1304a6378c73081ef1cba37d444d931506b61d0c6d18dc31cbe4c3c1cd8cf084a739840f78ba91cb9024e730937f012507be0f783750f7a0f520f7c1ef1826094c709939926fe0f3c5c042539cc607bc129437586ea0f561d98e1286eb58445c081ef18260dd42f78e610b424cec1fb43759aa207bc609961117020dd446083d5079f0d646d1437583de304c1ba8e5f26be398c364840086eb0dd49c588a086eb042c0f78c132a5a38ec0d185c72c224c6c5c0854900e23ab47c6805515c507be0df83b31c260dd445083cf03de1efc27493691ca907be0f78b812c220ecc70983a10766384c72f8375114233c435d86a705ca39843a6874307f2470a1e7c1ef286a2e021bac3b31c2607bc5c0857d2dd20ecc70981ef17020dd473187e10b3e11ac6d1835b1cc10dd672f8e6103de2e042be85d10eea1d5ca0994351c7612d4275865d2d3239520f7c1ef06ea32020f7c1ef11420ecc70982ff089e0fec1d98e131cc205b41b28da307ae0f3c73193f11bc5113e0b683b31c2639843de8e6327e20e746f143f786ca368a0f7c3b31c2607bc72f844f19e21aec35382e521d244841fb87bd21fa35441e68e62889f0ecc1d08e1286eb0dd473041ef83de39541848e631cc21dd40b68757248635420f7c3b31c261efc0f783131c7507be070816d0ba215c403884c308462384730876d03dd05162c6814487a30bb49e64253982635441e8825311410ece1b58e6084a70ecc12943d1889e39821d9c6c10d921b3472f85af1ca9094e50f8a1d076623d49a582531cba11dc4698b810ad234f471d4253943e28741298b810afa4e94a1a4253a7223954a098e3b08460ecc47988710eea15c412984b507a111de1d988f5269652521d9c77507661e6c6d18459874a5cca1e8d43517020dcc7304253892a126c2c580dd0ff23ab40c08da283a70bdc9e3913082ef0d141a381d2828b162ca3240e589e25c042e293ad01ca5bec0a28e8b06e22e920a2c5c5275a4a1c27580e5028a39e42788e5108461dd425a81770ebe1414614893d1ae105de07285c5275a13c40a28e51250e13ac73c84231cce11a43ba84b528ca1b346b8414581ca17149d6928709d605140bb96ff06e22e3a0bbc4f10aea17149d680e5028a05dc211835b10fa59041b88b7882ef15d42e293ad250e03940a2817708d21d5c3ba84b528ca1b341b8835b10fa590459e417786e20d6c5c2964110f905162788575250e17149d684eb2df6166449980e50eea12d41b8836f19122c3c63d93a508462eb449e8c4281cb4a1c27584b50b8a4eb427880e50eea094c3a18757028a05dc1b783d10b8614e43c38c7511c615bc32e847687a31d5c6c48c7f0d8e14ca0bbc14501ca094c3a1928709d612d42ba84f106e20d6c0bb865d08b251e41e896411b2505de3ab87750a661b1c0bb85c30f0e238c44987710ade11666ca964116e505de1e896411b41051607282530eae1d0c27885c5275a4a1c27585750d4a05dc22c835b1b2605146d04459ac820dc41e8c75716fe2dc40a2c56f0cba05120bbc6a50eae1d0c6c4836f18fe31cc2b7814588ee05ba072c17701ca13c494384eb2df615d41e8964106e205121e8d6fb01ca05dc9d883d082ef0394b7d817706de0d6c629417781ca13c42e293ad04665bec2ba82ff06e259cca48809102ee095c12a8a7b0fd505165c48b7d172659643658b4081cb4a1c27596fb0b8a4eb427886610fd6181c2ba84b5046639ec73586a501ca371422c82ff06b22e9ca48809102ee0512330c4f10b8a5bec94384b5275a08cc2758e7b1cd61a940728dc508b20bfc12b809106b22e9a22cce6b08d21a94729842308b10396b7d928709d639ec735846909e2394c21184b501ca116664d866128061b2c6ba40e589e217149d68233126624c4b7d8599250e13ac2ba80e525520e842b940e585fe)) (q (ReplayFast.packedGroup 6 0x1b6c7be405d86d6162c3dc87bf0dd21dd49f08141286a13d4274871b0e4201740d193e50c6659b41d2815329ea07f40498e4b1ce217146b341fd8eea5aca036c5e7158901762be85c70ba612141cf819300da59b440584a1034e01741b040b5a78a1b12036c1930cee14cc27181fd00da0944a5280b5034e277c1b0406d88120b6c173806c83fb102c738842314021302036d0fb220e3bc47c0910507ce1aac0bb806d03fa4312271cc171bd2024c23a931509c519de6078ddf1c82108472241938eea29b45628aab11da2a7c0bc81931016054c2f3c8a311411216a1a84b50eea171c10781d3074627743a683a3090a06a4128448588120b84231cd0519ee18bca7944099efa438c21e90e6841f2b1456c8ad1150a11a42e191310d5a239c43484850812102c7c888a08283171c2c587bf0282068c107846282a30e8c2a4806f02a1121e5bd8b91167e17145c344638282068c9f0877506d6162c3df85d30cee260425a84e90e1e1c6c39085e7090e118c284876b0d99118e2e3825113c609cc50580711efa3e047c48f871f0a0b9c3128645259222bc408889503d2118c7bb82a31ecd278e0e9807113c63e04682840b19ed074e0438e4103a63912243c77515a22b1456c8487114212844f9839f15560eb42e28a9093e714242e385d3150a15cc1d1869909f5121e23481a30b8e121c43696451e7926069f0877506d6162c94389810e9a27cc50580711f06133c1d74a0b9756392a4c0d2870eea282a33bd3e10eea297c5bd867709d22e1c5c881d316520e7c5af83ad0b8a2cfa33bd3e116f6068c2e39287173209445c384cf26e505063ba836b0b16050494384f509d20da425bca5f15fa2e1c5c881d308422ca41cf8b5e828305044c0448d85c218e41c290e082834f8427a93f3028605042a280c101ae03741b494f50eea2bf45cc8b8716f62ca41dc840b22621ab446e88e710d64cbc43484b70f3612345c886c10ced2606507836911d32bf45cc85c11302211e1dc88dd11d258ac4238b5f26e20e7c5944a0f8eea297c505cbab1141282625b848710d928061dc88bf02d606624fbc0fd2cd2024a4f6c9ed114127ce88890ed023a3e2a4f6d51f155912860db84a08ed75b4412a81772e65083e27a93910d0e4fcc0a1814113b201bc2a480ad01ae03541d1815187060e1c0a8820f0ed52796316858293c70b849bd49df80ba064a4eec1a92cd9276e2e1809293a315943a085eb8b8251c22c5c7b90f7e1c9c2c585eb286a4a1c7158e370eea2eac5b645eb8b161c9c38e87bf286a114c17c85c70bd6150494385d301660e8c656874d0d32273e013911e938f2dbc07e8b668b171c9c3dc87bf06d6162ca1a89c705f21b324e3d43513b20f6e1d183db2da1162ea1a858b10830c0c366458b859a162c4e88c2c8b170b342c587750d9a0be44e389cf07e22f1442093152262305a4ecc5c7246a15242f549d7980a048470d495992b22bba4eac5c727f217aa4e8c9c7139f272c6ba8ba701be0ed499994c09397162c1f8883f266e0da459f49c786d2297a258c9c70961272655d8e0d099e38624e3c4af0a8a16742f5495592aa29324e1c44115bd26fe06b86ba937b049cb4a47ad854e050a1c9c5d70f5a0e4a4ddc14d063112b620284070959004e00994e2936f02c49cd41978a9e065a336c27304d900b621e866d005926ce08991c6935f015c93249ad80764c0a34dc4db0d351906320804925860be495649ab88a61b341b68b6c93531b743a849a78902023a4d2c6470ccd268e139826a93430d646c643938726155a4cfc5d913e52676a008eac82031b743a640cd8aca5322064d247069d000e06480030199017602e8100800b2084002430b82660c2a4cdc5f5281d266608795c4932b1a2c15694e92e45263e410879e931b3e3cabb44d789ae1b8626986e0888311045674987855a191c33488912e451e5e3288241257d1036018811b08fa334c066408f8062023c206422780620a142408797044d046608c847d2b9d261613996c489af135c26896ac930709cc35d44d7959e135c55f459986d616624c0c74725e111de1b4847692ff1a74937497d899a2b3243ac87516f525de57984cf15e125ae4b58a8d01be03a4559496b94ca2fec0718bcc92cb2d7c0908b5692c7048456644c1982e130461040c7818e385a4accb6302422db24aaca5f0242296a22bc1590ace115a4a9cb3502422cfa4a5cae502422b4a4a4d2e90b6900de01b943292830eac61b493d95e62bdc2058af0926b1d6461149338b865572479c66f11e62fb41d68bf891e70ee41e28dc891bf5a2c96348c58d4e1ab473448c198560b9453747598eb230b245ac3c515b921c634e878481471d5c3ba80a290c3436c87682771fb5210e6e9808317d5202601390628ac71dd42b18ccf199a1d5c32e80a28ff31dd45d547ef9d2a0192347c5ff0d1d1fae35386ad170918b69e2862c8fc30c8c7fd47b39fca0cac80347878d4e1ab470b477d88924b3a326c5790c9a149a363d3371a7d14e63a386c489771dd43bb8e0082df12ec29c41458eae1b1c0b78423028905be3ab85cf0cba05bc21194b88adf15bc32e83270ee11db62bc81790fb2149c3b1873706991d666158c19297e30423a9ce330d4a38622dbc06f01f221442db46f998822a3c16d82d714e51b5e5a2840b168d165e3bb85968dab) (ReplayFast.packedGroup 6 0x5bc353878d11ba239ca41888308b105be5e28d05010e158c4768cc081e70e843de83f9073a0fd402e85db189a05bc079819386fe5ccc2e78371095103ce1b880f30bb6064cb9985cf15fe04845c4419381e6176cb3993e5198a1d340c98435010e1d0c46291c323e2555454a88c0832733149f28193129624d20c9d3e5198a064449a81b702421aac6f583bd1b5503ce1b880f3086a021c2ed86a703265ccc2e7955512a9064e0c995571c09064e0c981d881e703cc2ed97330b9e25543f5821b98fa2b9a079c0f31c0a076666281911142054cb2340f38b8e064c079821a832733140c8815313a2024c431837482df0e843de839d00ba05bc6878e8b1bfa399c6cd88dd265e4e34282962b185105be02e8c4d07421ef41fc839d07ea171c0c981d9086a595404386a72aaa2b4456c8ae50ff205bc45041d980ba0fd41ce83f90f7a0e846268193106e01741fa839d07f21ef41d08c4d032615bcb99836d0ff207644508a750ae608cc12b41d98632305ca578bc50b3e0b947cf41938b8e171445a8193086a595404381d927ca331425d94f50d4e1e34aaa88dd14da58ac55548b595ca39ac68988638d4a55522e2d7330b9e2e1c2e2858b0d4a46c22e7c57d296d064e2e3819314be254c079c4a101e5064e2be8191036e4f940c986ab10c61a9c2e7483795ca394c689807105ca3df218cc83700e20c6445a8dde906f3dfc7be83c52d111816302887c8adf15bc1ac836d0aea15cc6ce8a9f1982314403882e50d4e48f43648f9e8adf0d643fc8db686fb1d5c3ba8743033e0f1456188ef11e220dc98a889306fa4c3c2b7808683b32e8c52f8ba716be2ca45a78b910b8a0efc0ec49cd8e9a2e8c5cc858b0b8a1d1c8d9421b92a62d344c0821b06b6294c26d8b4493030d6c5a4421b86b6294c5a88b17168a197410d49538e9a2e8c5d38b5f169e2e642e28747077e46ca4a0d4fd246523861b88aba917f0dc460148af86e238ca44ad7390f111fae3f5955490c743f4aaa85ce90ab300c7068e2302da109469f481196da020c577480b8242024a173cdd32a3e38aa16cc75305ce3832079d28706c224c411980f305b11e56656874d1f163f6c08b90ec861b0c34aaa476b870e51d20ecc6a703b11b6e4eb8e368c5b18b455e46c98b8e174ca6a81b30b5d1aae8708fcf022e3dfa316c7750c591a1670c808317f118ce78e8aba87cf0f141f3421b8d4e170410d86fe8c5b22845d58a568c0b0d645d145ed9d1637f41e28c288b17162c57e45e78e8e1c941ac8b988b9f2f14a8b8d128b8b297c1728b2886330b9418c459f981e01c4536458b974e0f145af41c38d4e0b8c63581c30b0e37ba121c6a5262a1b24121453986d62e1a271c1b70775119e1d48bd8863301c4043423b87da017411d87c310ce068ca3b96d084a701bc0d19477037a034c06c82a301ce078c18c97191339090e43193150bd908ee1f6805d10ce138c1f6805d08ce1f0ca0983ed0bb60da42cc808310ea2e1c11d8b5f2a5e2374473886b1106090c5c890930a722e62121c25312a508ee1b483ed0b32020c5c386a5073e090c1cf86bb28260fb42ed808310ea2e1c266823b250e1d345cc8747241d08ee1f68083170e176ca098875099a0b8c2758b9108465b4492886c1047659fa244c391091115c61b58a5e88cf138c2ed836912aa0bb4233859909df0dac4b28941170d119e02e84e307da1f0c1b4839f04861aec0d485c70ba61006353877f1dee5b441b585b524a22e1c23386c10b861002271c3ed00ba219c02e8682895305445d1448b89162f0a23ac47511cd129e1f684858f261f0a07dc0fb133d10ce03084a708661814303878488eb220c29c446588ea27bc98a82ed2a5e296a0fec5c103f911667228e710a32396a1efc27307450b9e0388f8682a32bec0908b8480f3068c3bf83df00f2119425496de81ab1f0c02ec05d0f721efc06a8e370eea0b9c60193e1034638340a88b6d0c6659b40a988a31c55054602e80d50f7e1ee41738c031c324f847068e370eea05442748e2306b23644b998d3f074a17120a8c7bf01aa01743dc81511c6d0b9e02e87bf0f72035471b82e716da50d413284f509d2383470c8abb1c46170c4e6886d262a1a1497842e780ba1efc3dc80d51c6e173c0b68e190ff238ac94384b509de13d4274870f1c1a2aec711857100e2038421188e1117e3a447c4879510a905463fc92871c5503562e3805d0f721efc2ed80d506e22dbca1a8265096a13a470789d71c3638940d1811f08d259b406e8a091c59035602e87bf01aa15f4a4c82650bb61d0c31e81510242170c5fb8bfd0c5a4bc20a8c09328fa274206ac5c700ba162c3df82e709ea4fcca098143250e035c06a80cf036a10fc343939102a2276221fc08317ee2ff45fc877513c90b9e3df805d05ce0dc4204ca5716c6170c20480b3073e2d4c9db88dd06b64cbc5a1845927fd1026356893311ba239c997886927fe0bdc1d28b6509d22762173c05d0f7e0b9a1f3c3c317990b9e2ed837112b105061b889c680bb0dac3dc87bf0b8e01740a0943504ca12d427a84e91ca639ac5728e7b08d20b9c61681a3023e59b406e8a091d090b9e4e6842110da3804431839f0b3d05063dc836b00ba162c9f08e5302822b9427a8143250e035ca528e851a2639ac20586ad22063e04883843f0e2a44120a0cba700e2))) (q (q (ReplayFast.packedGroup 6 0x1e4c04387c301aa0e7c0d4836b0b8e01742e993e115c6016402a81450a124a1c2b9872709d21c3c38d94230912201415d8cae828b1dd41cf8a0f016a0b8447489cb01cb1fe461040d58b8e017400993e1094d016ea1a857d0b8e0174b558f9124fa11549fa405780ae016c93140a3a7c21f0a009c1a300260064571401383462b8c0098009002e01544ce40a18ee60e62044c2b917f1021e043839d0f7e1ef41fa805d1616022405080e501e6028c0a280e501aa0dc45cb40d58bb61fe40a840a39d162e8c3fc8e808143022404387bd0f7e0e7458583a107f20fd402e80a3014203540a2ce8317562e9206ac44b01aa37c471a8c1e81ab2c2c2ed8bab0951028e3df87bd1d1637f43028ba326fe1fe461485ed1d0215ccac2888c8113021c3de87bf073a18f40448b0b1d163a0c1ad856510fa5c7c20940898c7a1d343df8087194e0fd49f2839d0112028c6f88c1f078a43fa051c9d102a656941bf40898c7a1d343df8087194e0fd49f2839d0f7a17b487f408781120e841ce87bf0f7a028c0a2808701ca1d0c3a680d50d4e3e6206acb2b19a2547c6834087828a0e841ce87bf0f7a0fe402e80a1028a028c04483a1073a1efc3de83f900ba01a42ed87430e9a021c3538c4d23865af417289ed26fe2552043c087150e136c06a4145814602241d0839d0f7e1ef402e8069286a12d431e87430e9a03540b786a7282602443c481452dee31bc88c416fa86a12d4051808907420e743df87bd07f2017403487430e9a0354353878902de025c20d8c4d2b2e45ac8e189b7050240720b7c8e5119205144508e4d0cba1bfa0a2c8e71106238c96f8a6102a60d6cad28d9e81ab021c6688d0725be1ddc4718582814702241d0839d0f7e1ef41fc83f500ba12ec0518ba717563a1407280a18d760282051d3e5185a18f40518ae528260efa051cd1305ca3804742874d0e8e23fc8d9408980ba0fd405180f301ca1d34a0983a10f7e0fe42ed808901aa2dd462681d881ab02243ba805d07ea028c07980e528260e841ce87bf0f7a02d43538c4d29ea557446e88e710d6220c06a40f3adbe04bc4ec40d58d4e0c64a2a80931c9637cc61084cd26120f1473884eb23d102d61ba8b288113028c072941307420e743df83f907ea01742ed80910afa50d49f28089096a13ac62680d5016a024c090814481ab039406a9435026a124a051c3a1073a1efc3de83f907ea01740b780f30146061421a8087189a1a9c050874d11420b943a191c2830b171c2e9821b047606141b88b58830b0df41b88af6814714443a686bb014503ce1fa83f90f7a1efc0b783a1073a0174626818501422e64079835926fe36da050c5c70ba614242ba92870ae6028421a8455010e1494b2781b72dc22a841e384fa81e737cc6828c210d4e0f1407941858eea1efc3de8511030a4dfc5d58952847715d42b980a08437171c0d1923500ae2b8a0c2c5110ff227320b7c3a10bb64f940b78c4d0c7a1d34051809314ce228409086571bfe2efa051c7750aca17043a085830146237432e932f010e50bc35386f12385051660d8145181505be9f283a1073a313431e816f01ab0354682416fa7ca0e7435380f302de0f2c1e28d811bd22aacad281b72dcd05be3a68a6d0cae37fa079c74d236247c41728cb081ab17042888775010e05bcb8f88a2814349f428480a101362b6c02b8522816b17043ba85650b06028c46e865d265e50e46048ac31bb1017606a80b5047601747198a9d0b9e03ca0adc3711c31035606a9413016a08ec02e88670f86250498e88110d0a0dc493c84cd02b6424c275874d195a44420adc86712824c74342941310220dc493c84cd0b86086c711842305b20e7c92880b30d76056c36080c11e7a06147f885d110d638ac21e88c30ae620f437d42d990aa210a15ccbf7180652fc5fe410d91c2295a06ac0b50476043446880d5035b4c744a0415b81661e1c35d96dd036e3f5a086c15b016a171c11d805d0bb6035401f863312b222fc10d81ad1f0e043403896551c06048416c41ad85520a840d685750f29086e1b88752835b0aa470582a10d921e52086d6dd1f0e06dc7eb810d020a40ca06ac0b501a9056e11d80b500ba176c0ad805d0d7608ec05a80b30f0e176c18686328327001c7eb40f3915e2daa05ac05d0bb60fd41ce83f90f7a0e84079941301ca313405a821b035a064a10dc5db04365af4b998935024237ac049951f1711086e2ed857d27ca52dc49a812106b636aa0d6c74d2826176c0d697330b9e2dd40ecc3710eea1d5c10d86a70e86470c3c488dd11c64cbc449942d0de21dc20d6c74d2826176c0ec833b2722454437181ad0e860ae219dc37116ea1dd44c085c10b06028c46e9269265e2b0c4b241d98bb650d49f28191096a054c4e8809302420d6c19d40b5a8260efc0ec8dfd1cce39446538e8129ea02d49a143bf9cd6394c7008d131d0a11d46cd41d983b25ccc2e78319097653d41ba86a72dba1e340db88dd028604ec25a84eb01ba520c3fc8e7086eb2eac68243198e9a162c5c38b990d4a1d1c8f841d986320dd40ec85c703462764b6f9541035a04ac0de8169008a13ec64c851319810766a7a941302de1a9cb6e8153036e050c09d84b509d607621bac74d170e2d7c5a786a50bce0efc8f84319a82650d49f28191096a13ac0a981b70276076606e84bb29ea) (ReplayFast.packedGroup 6 0x4c6c2a483a1073a042c04540c78e8e53345bd409f9cd62e1c0498de928aa0d6443d8da9020e4dfc58d8c16811748d475683f32c9618e2043c5c30eea55743c586ad0c5d01b63a680132a0501760099611002655ec02e806d16da004c1898e0d00e2042c4e48e191c56159c20581590a322204442885d0fae110c29d938280db0174009837116de0c4c5b0806d2af62d9a036c10b16c6176ca5f895908122daa02ec05d00da0da45af8ba70ef2042c0098087096e2bf44748465249613a45d14087970e171c98d81a30aea15ec128874d17322dec2058747240d017602e806d16da38dc009957b030901b60098db280bb0dac1cf8369170e2e9c594877506aa44c45a7884726522bf202dcac501fa2b1a02bc96b209d00fe009957a806f413c08791ca8027004c02e808700da00dc01f943509ea217a01fd41316c22d8c2ed895916da03cc9c883a516ca108c01f87b916d61a5c598403fa7222d945b787571af22dac18389c6802700dc03685c7010e01742ed80570f7200fc5b5895914ae2d8c009965516ca0b7c598405780ae016c0458057286a15f403685c7010e01742e985db10ce099439384e90e360e8c65680c70db6076497888dd11ce4cbc441809f01aa048447993fe81ab386470686c51c55031e65693e5074a07646ea878b11ba239c9978883018e035407b8e371b6a383a07bd3ff264e364206ad3e5074a047c02a81750346040c09889bd08665c9415581bd047e054c28d855d0eaa4ff471b8a611c59031e70d8e1928423722045c06d010e0e7c059805d00ae50d43e0857d0b8e174c2ed886704ca32b43a686e90e4e13a438d808b0c661b6c3ba81d90f162374473932f10d2220c04f937501aa048406381791b0d035670c82f71c45031e0908e0301264bec09e409f81ee2fe2045c1a906ee047c9f28055070e0e1408189bd11aa02e42da8eb71eae141c7a44057806e01b4043805d0bb625640b780d4806f01b42e3808700ba176c01b941300ae1ee409381bf0106031c34287531c1a170c266808d1c56424c94385e9094208cc4988e23027206cc04588430eee54bc0cf88dd013e083c29e412780da021c45f808700ae061c03681ac80af021c02b87c2811701b42e38087073e022c0594057806e504c03680870bb613d494381270d0a1b6c02b81210309049e01b84f5250e061c036808700ba03cc1d2812702820b9a093d3291281015e36d843f180500de0c3806d0b8e021c02e80690bb6049c11d81bf02da086c31980c702b6170c09086a5140a281c3fe8e2b0a1215d493e80371ba61ddc0cf93210a62364471187670762015a01bc57500da171c043805d0ba606a41cf877f0b5e02cc0618036847701b4043821b117e061c03680870359086e04381270f8507662e089da824f061c036808700ba01a42ed87b902de18cc36d88bf02da0dc470c85c303b2374c0938c350ff62374296938083b301b40438e19073e02cc35689330d8e23720c2c7f91c5503de07b8bfd0d8a2fda093c1212c56374a01bcef7006e3f5a036c369024e504c03685c7010e01742ed81d910ce06142cc853906d621d435284cd03fa424c49892870466090c5c8813910da108c23482cf0929083e7a886f11e4507f65cc87470f410766433868083a71a94046c1590119049e093803f03a606141b485db12a9074e0e98185024e00fc03685c70ba6176c176836906d62bf427781a9073e1aec2008b2883a701b4093803f0d05015e02b809a830b049c98e803f2da1049e04387c300db01b4043805d0f72049ca1a826500b61f04337874d030a0dac742418586d6394c3a394f282df171c9f0801282a32e6c1b88e84828b0dac68941278f7201b41b4836b174d035604387c281470da45d1406d80da021c242408b8ba614242b9848909f501b6036836b010e13d4a1a923306d601b427a9435250e028c043879301ca01742e380d50746035c04593f281cb0da449c408b87d215242a38b07011600e4a8096e2811706f404586cc81ab0dac03684f5286a021c420923300da0dac05184f5286a1dd4943839f016a03941dc93f30a92151c2a094130b8e01742e981450d3253d406a812709621b043cd88ef262a4bc489883ae81ab0e7c05a81a9037a00e4a8080d50c3d05161dc814481cb039457e40a380da01740519435025e047a051c79300ba01b407983a52722504c1b5808700d2028c1cf87c309ea0c1c4ea80dd02a21de40a2c369090d03562e6834e814701b402e80f3010e0f6a036c793010e1f0c06a80a3286a15f41b58793010e01749f0872709d2016c3e081450a660414036815307d205bca47818514da2a7c9a78aaa830b0b6c5eb8d3111da348a0b7c74d235e46cc81e84c12c2a32c2036c5330eea01b40fe8c211be639c42108092828b01741b580d501464f84a1a84e900b61dd43e08727096a0e7c107874d03a616341dc848d08c503563c980870f861dd406a80a3286a4f9408f87b500ba015406e83a5034612d41b585c7010e01a49f0872709d21c6c02d83a30262040caac816f2e4a06f41558153047e01b40d2814482df355c6b38d4d043e35820a8cdf31bbe37a410f8dec828b13c41f840d5814650d49f2836b010e0e7c994838514ee0d5431c8cc08147028c06a836b06d22d7c52f8afd108e20e41939155170d028e2e3805d0026021c3c980a281ab)) (q (ReplayFast.packedGroup 6 0xb7a17bc35501650b9e1b480b285cb3414b51839d1752332216fc80b1a090b66b548cae844b08944d242d59b9e317c5ff42cf8ed2181c1a8834f07065bca162c29329b10aee78c95fd1d7507560ea90dc857306b457342b38662449a132c71b0f59098e85f9121050e3f72129d173244a0a1c81042518ada16f40b68333010d06fe0df8ba281930034011814b0191090e2738968826304c426b8ac112fa2b7a11dc625134d07be36781ee809b15e440e957126060132098c6e10262393c2678e64846706ac049421f89a613646c9421d8e861d1c73f421b91be09c2107c405080e01bc3678ba0841739f46e342098a8a15640cc41fd8eae1d0449693fe83b31ccc2ae41d395c2258c53441cf8416082430392d2837f0e045c2416d8ada05b49b69552835b2ca4a738b2a802b00543ef41a58faa327a0cdc33120a1061e19390f8830b563487c416fa1f20cf4866415d834a4d420a8d68b0b69050610989aa823310e408c40f3850a03ca09ec4ad27b504e6b6889408263042c34d412780261f22081c2cd04c503f62dd85a081ef1e0c0cd40f38eca1692077c2130439038e15986d0811b0ee404640e189962aba066c757061d02d605a955c818f221c4598852816b23740ae88e681470eb41f3409f9ff20a1c89c408d87e220fc2e58107265e161c2c2962881131584aa840878b7a11aa02dc19f00b501e61f093e480db13642698e0280bb43741fc90ce80b70f04a1e4057804e448201fc6ad2039004e02d80130bb6584401f839d07425bec9af874d00ae1aec02e862f091648943528093163e547c663405d807e0e8402b86bb00b65bec3a68013073a01b402e96b926be5becb0885db1962329c32b81212cbe1d1c5cc96fb0626392cb0c8e7102da10946b3406d807e0e8402b86bb0026016cb7d874d0626584402e80c30d5a01b491287470e862e62036c10b07423f5c0db94232db901762e985c7002600fc98d839d0742016c02b805d0d765bec3a683af139d01762a088d92d9e49da02bc03f00b65bec3a6801326be0e842ed8f090612041402b82d50c5e103c82780df01dd015e01f801300b63c241a584b52df64d7c1ce83132c22176c02b805d12aa1ab445085bf1962056422b887f11c61e3c2c887770a2e2a9202eca5b06e22b4202bc05b06123c2401f935f002604141a584b52df61d341ce83132c2201b4061805700ba0764356807916b22e645c58777033e1d0c0708ebd058901e60099611007e0c4c02d96fb069612d4061839d0d5a07649af805d0a06031c3a294cd16aa2dcc3bb819f0589015e036805b06123c2401f935f00264c6c2a38105069612d4b7d874d0abe0e841ce83132c2201e40b681d90d5a021c02b87432cbe12646b34057a06e015c1e7408780b600fcb7d80132c220dc40634079818604143a686570d5a01e46058c1b17a601c40718f6f28463ec203cc159299a50242348c0880db016c1848f09007e4d7c00981052df61d341ce9611012601b45c38af316ae2dfc59a874706b603841e08b4707ae410a036c05b007e4d7c78483092df604143a6806d075e0dc4b0a903680db0dc460b405d95fa2bd457b8977127a1d14066405781c2328423488dd288a1dcc3c7403f8026584401f805728264e2c1a584b500ba01b47158e1916da38343a9808c80db004cb08803f00ae4e2c02e834b096a504c03683690a722dec35281fc80db004cb0880a280bb0174009803f00ae4e2ca09836b010601e202bc0132c22016c02b806d010e32b47158e331c322db42df94550d4a0d6443f8d9111c64bb43c787771ba5021e02b805d00da004cb08805b0bb6021c9769232810f0da45d18a5f15fa0bb427740798112300202ec0132c22016c922923300b6004c922961101a9015e2e380132c22016c9c9807900ae48cc18492ed013e02d455d8e23180601740438b6c816b03cc1b48a5f016a2bf2079c369170d03561b5894080af01e4009805b06121d34082836b195a015a02ec09300ba2d8a03cc05b06121d342e380132c224c6c03c854907463ab49ea8252816b2d7c2108b90813f2b1433b8e0c81173d2c7ac84811d71021e038842301c218a410f8dcc80bb2ac45fc86c31c05016e009805b00ba0d2c25a957b2c324e2ca09961101160e741d083bf013e024c7408e710eea0c54043409f8ff22e1c5d18b910da62dea045c34b096a5844045866f174e3a1472981d31d15022e04587f901263a041c68e70811758445b68b870d020e345c8405d8026017402d8ae52c22297c3fc957b1141016e02d80132af60e8402e808b27165864626809f0126299c1fd409faaf653fa045c74d1962449a02dc0132af6016c009961100ba176c045866f02a20484537941327161d62045c05b0026584402e85db0116504c1b5843e811725541b9862c80b7068c2e3801306964c6c2a481cd00b604ac0de81532c324e2c2bd857504a21d34045866f0dc61d0c903922720420f5424088948117068c009931b0a92073c1d2857513ed016e009931b0a92068c0e783a50af6171c2ba825100ba22843a68cb1240e016c20580fd0cdd0176009957b00265844036805d00260c4c98d839d0742157c25d809f016a031c5cc8e851c9637cc0458071184205b40cf8b1b078a536a063c0c30d5a004c2e385ef096a0c4c063874d01aa06dcaa240d58e9a1d1c7ed408b8026) (q (ReplayFast.packedGroup 6 0x1fe01f8a2f0186243c520807f13fe184c300874900de100c2038a21019e011c16d80f501e203e43e288b90b12284c39a840b236d03e60378403240e11ec205921709ca284a07ac03f0c2618043a480f901ea472a07cc7c50e361622078c03f0c2618043a4922523861f143938588819f2884520807f007e184c30087490c1e28f435a87c926d5030e520806f080e03f451080f926a6214450994bf147900fe037803f018603f40d183d90b6d030e01f890f019e290403f83a1009e184c30087490022183c00f8a2101b61af4061901c819f0e8402786ad144100fe1d0803f13220e843078601007e1adc00f814504da03c41fc80ce81e3183c1d0801f01e200fc30086b704da013c309874900de004420384052b36328c956959681e30e8401f801f0022036c30786010d6e03c401f83a10c1e180435b899107f2051630986010e92328c912403f8742013c30986010e92004430780230c2e007c00c818b007e15fc3dd80db0d7a0f4cb0480cf060207cc6518252807f0e8402786130c021d240378011080e183c00f803f00ee139413680db0d7a05840678a2501261c44180874103e6094a01fc03f0742013c008860f003e180406d86bd033a100c51b8a25028a244a0cec19d11425074486419dac8616f426c85df11364c540ce8093144e1d049ab419d8742013c65194b0807f0e8402786130c021d24008860f003e242c50b82c701b61af450680c3007d062e2c0806f0b6e011c2f186c107420c14276804f0c1e180435e81a5031628940498a2712a228342b58741061e193c1e692a3086e07f20c5c5bd0742013c20186ad03162a9c0ce839d13c1069648386130c021d2420180112a3a07cc6519596833b132c8fc418b942e28644a782c716b905861d0806f0806101c2028911114a19ec38880ce828b030c8084037806e408207ec2c3148103ee1d08493009d03d638f8707122103c613680cf8742013c0088601255a13ea059c0b3179634cc1dc8d26816702cc1da8d3681672fd41db8bea80d30eac233404f819e0c1c02780b300d205e49d882df0e9a18bcaa3912702a60fd419794a303220d4447c90bc80d3013c05980cf00d20c1c07a8ba901e25c3468940f5809e02cc1ce80fa81e30c1c5d481611789013e1aa80f500d2051418380f105be0fb41d1804f019e5cd43a687470bb64bb446392510f920b943888105222243b481b81151502298a027c0f10e9a0b7c183954702a60fb41d1874706aa033c2ed91270f921f1407a94ab0432231c027911081eb0dac66040f186aa0fb41b583a30352033c0b185c90a1201a43268d131982175c1ee86990a15033e06783a3019e0c1c07a830701e203f45d4830881fb033c07d40f1819e03f49bf83070ada234c44c8107175203c45e240cf819e0e7415e416b8b7a21620b0d321198103ee659835b199d03d65948ba9163103c66d782d880d301a4078831505be0c1c07a816301f62a14594856d0626234a07dd6a3060e01a418a82df01ea058c3c985bd06e20e740d640f580d20c5416f83070b7a1dd466f80f52d561cfc99292fd049202ca07ac77501ea03ea07ec371199d03d63ba806901e20c5416f83070e7e1d0c94f80f481f70c1c04392fd0ada2ca2034c069178a0c5416f80fb15ce5aac39f8c91060d03ee0348371178903d66758a85165201c412840f181ea02cc078806906d62f1207ac06901e22f14183806901e20e745d48bb481e30c1c07885bd19be333c18380f501e201a43c988d7034a34e207ac0f100d21e4c18380f50b7a0ae207ac31505be3e44b55840301ea34349f140f581e2067418a82df060e16f49188cdf276232ca078c31505be06a41ce8083019e1724594899302c21afa067c39d05cd01a618a82df060e03ec3438775019e15b44698899265e03d40348b9d266a48d40379693074a25d4ae0898880d30c5416f80f502be054c18380fb019e15b4469889d0ffe068c0b58181031601a407881d1074a552c4bc897b06d22ec405983f3027503c60c0868701f203c4037833b2d2503d618380cf0ada03ec3c9877503460c5416f85c90bb62cec043873f0a4e4a7c2a48b9d1d5a48d4027812b22260fd43e240cf862a0b7c07d870d01ea033c9dd93f6819f03ec18a82df034603d459d80cf0e1a0c1c48e891b163e50044ce8b15173a037407e8b2081eb0c5416f80fb0e1a0c1c0b1891d123603d41d292eb165103ee1a5831901f6068c2ec831505be0dcc1b282f7162e15e40b1876a85ef0d2c17b4365869602cc07d836486e70d2c05980fb0f260f941b2d3e509390d2e07d831505be0c1cb8e937f149e2c5c1ce875f16322c54a6e88f52696233458f40fb86960e741a5937f060e15b407d8c9f079232ca07dc34b26fe0d9419d83070ada1de41ac8a79193a0f0c07d8cb72c3622649979421198103ee18a82df0a1215dc20a837311324cbcae087990f3632ec3aa86c1084e03ea1b9c8d3060d0d961ac897a869702cc1b580b3060e2a142478cae86770d644bc4319a6520e8a18ac5f1060d04f607c813c861f21fc471830e8627226499b82d8861f1dd42c1430780260c1a184c35919810c1e1838309197e0d6c6854309a6fe0c22186c19f0f510c265e08d0b024233ca183c0b306d6342a172d2dd0f890b7e682836b05ca34040598d0505be2efc9cc937f16460d9465e42df85ca) (ReplayFast.packedGroup 6 0xc9c8b040438fea2514b624021a52202c40da81bb11150076010801d008612f42638e648087270c010cad5004213142648acc80432b5456484dd1cad007673a844109a6396200bc057009d003e037800f140a01bc007801706e2249a00bc06f001e01dc3a18d0d03ba078cb5589f901ca232a007c36b00ee005c00e800f036e01fc30a8603004203c41cf804f0e96030a010c369122d0076007815300ee551c021401786aa078c0f08021035e003c0a98077003a005c04d80432e6a15843a385eb2ccd026e0f181e1035e003c03f8077036e0e7c994804f1242274c2b68775010e1cfc0614021801e054c03b89e70eee5834010804382c628d2007c0770086003c04d83a5014230bc1db89b08143257c0d193e5127615b40508743149102860f081e32aa2021c05089ea8137003c03b81dd03c60da404d80ed0ac2035c51c40ed81da4c8a06bc00f0c2a03d449d409b8b7a18540ee81df03c6315c166836701ce1cfc9f69323049e25ca007c0770c2a003c3bb8ba911b6026c07a8a3481372ea4010c369126d003e0218021001e007400b809b128e035c1ee894306b6256a04dc1e103c606bc04d40438c2a077430181e3008616c206bc1e103c606a4285404383c6077403b80d706d6010c4f340ed8e7e039a021c6150c06172407d80ed0e96010a07dc6150c06558a061c1e103ba201430f871d018503e686e90bf04f63f7207ac5c90fb103c60ee81e301ae026a077c27520ed0396aaf90f6819f0b44074803f07e101fe03f809b00ee039406780f101de0ed41dc89b481df00642de80ee81e306a42de81e103c6142c1cf83a5009e03be0e182e30a5e315a067c1a903c2078c067850b07ba1772067c07700de176c06740e580de01dc2ed81e103c603944ab81af019f1f1c06740e580de01dc072893f06aa4ca44cb40e58bb618440f081df0c16180c07287c70dbe0e7c02786b70d4e46848bf82c1244503960d481e10042003c00e81e3002e06bc28583dd06aa250a067c61503ba180c0f1836906d6107c3f887510a423e4449b407f819e01dc1b480ef00fe0d5407285bd132e21f4490839b02ea047c4818b9d01ba271436a89c081df033c03b836901ca03bc49d820b126d03be067806f00ee176c3e3836901ca18443058d0d0dbe5aac07780f10e861d1c51a40f183c2077c8d291810582489a077c0ef041626c2077c021001e007400b84fc81cb0e941d383a9075a03949f2893a81cb01fc4cb40cf80ee07740f180cf01af05ac1938331215d033e03b8ba912b5030e0ee81e3083d026e1b589e680ef004c03b836b147d01fe3b381df03c60f840c0835280ef01bc00989fc80eb088c223406f80221844010806f001e0074301861507ea081c1fc83a103ba077c03a86b70e2a093c077896f06b6259a03ac06f07f20e8402781e103ba078cac084fb00e706dc48c4071836e1fc2037c06f0742185430886030e961af41d0804f03c207740f1958109f6565c19681b704b101be00883a1009e185430881dd0042003c00e860303c60fcc103806f00e21adc43e86a723c20c8c8b640718022184401083f3001e00743018615040e0e84027830112ce079c4cb83a1009e07840ee839d1372096c855406f83be078c0b7404781ae013a01fc83f108a041c9a5883b038d007e00881e10f9d00661cf804e8023011c00f803f08063e443b0835d002200fc2e497070ee62c0400f401180de00fc2018f91002200645198577013601c40238075121227c4039892880eb0dac00f4073841e5be2037c03f0eb601cc03885e30d82101403784071b4a16dc023801f007e1d8407e8083129e258432784cb01e101ce038840500de101c6d285b70216011c00f8073129901c6023801f00de183c30486010d6a01c403a867f00fe27c44fa8a03099a1974352920900ee486a03fc071008e007c01f806f08063e445198549173a07fa03bc4eb0f9101d601f824300dd01c601f84031f2200fc3b08047007e1f240388a33007e100c00886090c0200642af8577013604c433f8501241a47f47d489112b3210f4360890b141a285417680c280e3011c3e486010c1e1ad401f89ff13ea280c9ec875b0a01011e023803f0ec201d407e4047803e37d444d9315007e100c7c880470742013c3a196bf125d011e1b8801e80470e8402780fb07f2098a00fc03f0ec229042de8a330aee285c2018f9112721724008860f0046007c3008019048a14a40a98047140e0e8402792ad00ea25740b6836d00e225c448982ff073a582435e875c80eb00fc51985490b92183c309839d26ba1e14b834047807e100c7c880e4807f004c0378407007e01fc03a8a0713f627d43a081c113e203d445c8077008e1f1436080ce81eb00fc03a8a0713f61d044fa86130c021d2430786b50f924dac501407580ea011a078c36b1449033e03f86130c021d240378403240e033c90b864f09ca5872067c4030c2618043a4920700fe16f430784d308fa11ec8109225052e1af407a91a501ae0abcb29891480eb0dac03a40c3931a113a03ac07f007e01bc201860f0c0228dc512856101861ad43e48a4527b255dc35282dd1132226c44f9201265e4c54464840b00ea54bc2278a17149627a436084e7093607ba061c07f146e1584512806f080e234c44c932f018601dc50b8ca30381030e03786c10db2292c3ba83b70f35))))) (q (q (q (ReplayFast.packedGroup 6 0x4c92892ed05ca2cfc5c883b5019d02d62de83b901690e9e1b5836916bd09be009836b1bf1094e279930c82cf058c16c4061adc209ba008c1670a12081c129806100210e8e39f96ab0cad0e864d08b6881ef03dc0d8439f91aa470c13f9000873718d439543998c4210dc3228f548703402c7e1832d204109ee91b8747287d00fe1da80df007e262a0dfc01d0701033613d8793037e28c45cb81790732307c9bf8e291aca123c450821d173a033474043998b7a3a041b58e2919be0e746f841bfa76206fc1c0c68116d506fe2ed83ed037d09ce70b83811c6500861398020871b09cc432438784e61a3a021c2730085013e1d0804e86ff09cc61f437d84e624121bbc2732bc10dd6139885a86e709cc400436d84e622da0d8c27303610d96139885686c709cc47c435f84e60f1a1aec27308310d5e139960685a709cc16941f183e2013a1a9c27318950d2e13992a6867709cc29b431984e64b8a18ac2732d950c4e13992bc861f09cc66e42e985d2013a185c2732d9d0c261399202860f09cca8c4305a5ee013a17fcc5b009d0bf61398dfa85f309cc84742f7ab56013a173c2732af90b7e139951a85b309cca3a42c784e64b6a161d26d009d099e133804e858309cc94842bd84e64a3a15cc27324590a96152804e853b0a7402741eb83d6013a159c27325590a86150804e85330a6402742a98552013a151c2a3009d0a3e147804e85270a4c027429b8536013a14fc29f009d036606c804e852b0a54027428d851a013a144c289009d0a2e145804e81a7034c027426984e609a2155c6b1009d0a5e17e804e850f0be4027426f84e609ba13ec2ab009d07b60f6804e84471acc02740d181a2013a066ce831c92024c6b280cd1cdd0656111819484f7004c13ac27507da39941c08e8684eb38bc1b58e8684db17043a383b90eea5ac2135c8670f91096e33093df00f504de03d92990245005e1d0801681af04dc8978327226d001640c80048187035c06140118022267a129c011133909460088c94849300441d942458022198a0f8c01103e1072600881c884870044a004223802218da10ec0111a79083e008946e8417004433c420780225a4a0ffc01127c507f60088cd883e70044a4941ef80224c7a0f3c0112729078e008935a83c3004492d41df80221862012c0110049027e1b193a904fa027a0eac3850706247a0e8c3a12b0501ce0398fe8838f0d5c1b78d908337028c6a08c0480f7066c197807a8247071c1978122838f416419190508337066c83341c388a61b3463841c1823657da0dad149064646b20d7c1af10f23c4a0d7c32306623cca0d6cf1906463ce20d3cf1906623d8a0d2c2b3217d05864308bdf066605820cec0130439062e1ce87ca82df0c8c198900882db0754877416b87f2107c43b839d2de501761fc82cd0742013c7ee90bf04f601720b0c8fd0641051632f8948826f0cc4191919082670e8430f804e82630d7c5c140f581fa09e413f82ea81e30e8445b401d803a0e841ce88b70742013c01380f081e703d407e832501e641ea07ec8f71fdd03d6467827904fe0c947fd40f1989a44841ce83a1003a313402783f901e2216ca8d9519251e002cb70826f016303d419280b081e303c46268f990666418a04cc09906660c948ef40f187f20e7400e8c4d0742013c0db880101e203ee07a83272386407413b919e81eb46a48038277231d03c600e83a1073a22da06dd0a3064a4782058c8cf20f902668508327211901fe49191a90502401a011c3a1073a008200ec39d01e2008c0db801d074201fc17f94d707f2036a03fc0f107f2008c0dd81b70742013c05881e700fe007407a8099001a036e94c887681330e8406d80990266545207ac30b0321026606d81330131036e1fc8c4d00260e8402780272dba2c345848b0f27b204dc7ad80da81e30e84027807f189a1d72058cc4d016242e2076c3332b2d036e32f80db2866006c5f140b1874201fc013804e80ff01fc011409baa7e3ed2039c0b1050e470c14080b080e31bcc44b8ea680473134011401d989a0e84027801d100a313400e807307f201c2039c3a1009e01ccac0401d81e20e8494880ed003a013c62680f501fa03ec04d826904d602ec2fe860d135103ee2aa8553069a03ea07ec3f9036e5c6a07dcc4d0742013c5f4855080ff0e84b03401d81360e84948801d036a06dc97280fb0d3a040200ec3a101fa5624b2580ed01364a44626804f01e2007417f826904d624140d385fd0c1a1d4403f86dc81fb0e84626804f01fa040e0db849281fb0e84027888901f603f4ada8285064a3c140108fe281fb0e8402790731d860a140108fb481f73c1c1928ec481eb03d40db80fb01fa0a1c3f040fd864646a207dc281114d03d6454888881db0fcc04d83a12522313402780f101da03d4080888f036e222414195b51da103d60da81b311120a0414195b51f6903b604d80f107420fcc1fa8c4d009e03b4447892301ea06e4192907681eb0e840278c4d07e60394b70841881e30e84b6740ed87e6026c1d09291189a013c0da81bb25ca17f434e949d12010396780873d1d49026e1d0804f189a026c05040d785020a1c8e1832b2351030e05887b306560a0c7fd40b1a03a0a0c80040a181ce0bec0db810281370fe420f407f97d23aaa00ec0132b660f4400e90b480ef040c17d406fa296) (ReplayFast.packedGroup 6 0xa94150804f042e093c0378179038501be05983b7001e0d3c167876303e1019632d80b3054a0a84027824f00ca1d340b1892480cb004c02783b705420a94059865b042e093c00282230556003c20f871b0e061f1403781e726b207c432c8431085a10a449282090026013c6348039013a00fc00781f301d100d600c83e2800b00d40028623052a0a9415482a105f605bc06b822d005e573405488150fd24b5c1528035076e003c009804f00ca190c0f89359016b1f1420f406581660a9415080050cb6019412b8039049e0aa41db803505f605bc311822d2b9a205c44886e90cce19a421a8adb031a063c34882a5035e0edc0078013009e57d43e2865526b207c2032c2a105520a941db8005006a0bec0b7829501ae02a4311822d2b9a203c410879f102e2244374800f0026013c1e5841f0e361c0c3e2935903e2190c334806524260c9c8ea40658236132c5384035876e075c3818231036a02cc92f8713000a196c11182a50542004c02786752ace336c3a687c50a22147c2eb880d00ca095c05a8435006a0c8c87940b58bae003c02c96b5016a081a0ebc1b50166497c002862303ae0a5415482a103d208a440795670e6208348c591b923921a341ff94e0841b0edc150925f0e9a1444382820d006a46e2106d1b9086e46ea0f4c3b703d206d4059925f000a188c14a82a9041a0854902420da332404c05495cd25b21e7a0f4c1b5000a188c0eb829507fe07a440b820d0c8a559c39888ab0d1a0bce1919192841b06d41db80b324be0aa410682158e0a0852106c32323c50196032820c84631d340598163054a001432d82a1049e06d402781c2845307a4ae68ffc836b08c4002c2a5054200140da82f304260d8c195872304523e72195c6752be50bce00281b5076e0bcc1da832b078a482c38d9220878b00140da82a905e60ed41959019054246fc14a919d076e1ba408d95f7243a1c0c91043b585e600140da83b7052a0aa415091db200a469c8c6862b005e02a4914880f10421e7c8ec870323b90d8e191833123b50bce00281b501660edc14a82a90542497c1919005239e469c8c682f3015207a4382880f131e4762179d1d3200a473c1da91a680cb003c031805904ae08bc32a80650e6607c2117c51f0e9906d61db82a505421c540da83b70ca21c5415082f3042657cc117434da6b2125c75683e906990bce1db8715054a107c1db87150e2e02cc154925f042b0d8c19191d6800b02cc1db82a505520f440028715042a0bcc20f925f06c70c8c80583b523a10bce1148215876e1c5415282a10369001615080050646469a002c005064645da002c3d101660edc11186e9052a0854002811b076a0d8c15682f3105e20ac409882107890d8e8c6832b06c50ed608d847d076a07a2002c21501660edc14a82a9200a3fcc195901924be403ca83880f000a405c381901a87a30f441db82a10e2e1c548dd917d076e1c54380871701660a5415282152a4648548cd925f000a47f4407950687a30edc88d871b22190f3e85983cd886e188420643cb8df231b21e4c0931142134c25e8e6c8337045c06240b3854a048a051c0130bae1f14b8240698166066c0518068878f579c91443c5933657321e1c65f1e6e3c5c1958f5e8783004c5b38b5303562da21dfc8bd03490ede152804f076d0ee639c96f2876f004c3e48e0b03490ed6a90800287670ecc838833322c10ece197833121310ec611192b2875f02a407143ab95de2faca8f8bfc86c7465c966919c80eb01d48a9836323c908e611c8722874f47dc8ac833521290d8e19a909086af43947e9810f205d0b5e56484bf157d03866c184d301c10b461688ab709aa09d2168c4d309a22ae214fc013182a00fc70a4281873a0d5a136c01314d200fc55b419f9dbe3b041948eea833b0a7c013819d053e0c3c2fe82c4833b0a7c013812307120d5a074c35506d62f9a067cedf1dd20a0475140438666202201fc043007e067c1d587770b7a1aa205ac17708e21bca021c36b00260d9c6498369173e0d546de8d6d02f200fc0cf800f18722b840b29641293639fc2af8153230900fe1b582d7019e010c1f6801325da494417286c1003200fc6b68e77076a0b440744043819e00fc16b80b507da004c3e293b10e9a06741b58e891cfe0ee413691f7064a0e0c8f2403f816a033c16b803f059a010c3b3801307da1f1400c94a3036e130c1c2816c808700640bc852b011a4ec43a682e300860d8c1dd81b703210b8e30f8125836e01ea046d575069d00fe04682e3019e006416b80b507da004c1d3803f0f8a0f7492881290e0604941c492f2807f02d406782d7011a06a497683af06d62b9401f8d74874f0fb413592ed06d63a2a171c0cf00320b5c05a83ed0dd20b8c046826b25da4ec41d343af801e07fc1d3c36b0e9a200c74240e981d20fc4ac7883f0b26041c43596af29a50b5e16b80cf016a003c00c81a903fe0d54009836b1b7a36dc13d86ad1b510b5e1aa801305ae0dac6de42d786aa0b5a0b3c57902cd0b5e1b58a9f007e348a137c1630fb1033e13780b506aa0fb400783df06d6033c1d38df32cbe1d34aa3912702a609aca4d82971a62318416b90ec874f05940bc8d80819f0dac555826f06d600fc69840b5874e0da400980b506d62e7a05ac36906d600640678ba7016a1ab45c340cf87da0dac00c8355169e)) (q (ReplayFast.packedGroup 6 0x346284850f01a603ac068850900ce1074286850f0a9a153c14c819d189e1e0418e8ee306a209fc11e8eaf1d3e0c4c28a8eb681d703442848067083a03ac0bf876e81d7142428780d3808a05a42a785411a060662068cef701a2034c11e92a51dc60a641a9825d04fe0772069c5090a1e153c2a080d3008a340c3c840d39a06034414c816f0a9a153c1a7831501a60d6408980eb1d51044e192833d1d8d03ae2848067083a3cac74c8f2d090210f45b840d38a12019c20e80d301d6056419286d71e5503ae2848067083a3b2c7668e8f090210f46c940d38a12019c20e8eaf1d3e056436b40d1836e0a6c020850900ce10740ce83070edd02fe173829c80cf019c28492b080970ac41c58113009603ac413408d87923d3a033c06701a602fc046803b01a20c1c4c281fd03d23a7c1998eb681a302fc03384350a1a143c3ce8005051a3b8c00c831f026a0774068816a811b15042a58461017e15342a7812b06960d9433e925d003a04e4046851a83fb3b3c1998f5683d30a1476483331e4904ae03380bf0a82152c2308635086a1434284850f00320014146831f0ea23b8c095810b026a05ac31281dd01524a020eece9f1d6e0cb4754416b9d9e3d5c1968f2e826b3d24765832d1e5504ae0ee85410a96118422e863500ce02fc002828d02d6006402780d30c6a14342848751026a04ac07b416b8e1619c442441358a9e090492e851b027102fe0ee85ab0b521424287859b0a8201140b480bf041d04ae284826b1d723c9c7af8e9d022e32c205fc50f0a1201140b48067086a07742d685a9012e0d4c4d692c5258608b402785fb0c360a3400c80a5017e04d409592bf0a3504d67a48eb7134e3d5a095c5090945034e033854b0a82340c230831505120a7477184351d423bdc77880d1815208ea033c54b0a82019c2c7829b03ee1182033c2a7008207742d585a90a1a152c2a0813508c21174b88867d0c6a07f4120830f051e1a84069812b01a2019a069c0d3002654f2069c0d300cd04d62a585410496116c09a82a31c3e18e2099c18b02d608e4027839d070e04cc31d87f500c20acc006831f02c104ce11c813302d707a4027801d06020b9c1c3816a800f10bc003869103963eba11cc1e9054e0492118c22f07f2013c0f482e282032a84080422f87f21d74027422dae6207ba114d23b07fa090a033c54f0a96143c03342238d5a2afa110c37f00160a4210bcdad113108561ee92f28043008414940c980360322106c30304a5046e39d811a83e70e3414641f189f609f20f4c33b0009079e18c800483af07cc97f41cf84f226520e6c221130d072e26f8ad92c6e29b20e0c2e105a634fa0dac67d048e190422f406780ce009208dc39710e104567ed9111023643b2088c35702223ebc08d902a8223045408840f3856626141cd40b19ee609dc7b2406181e601ac1ba82df2d8e1d340e081b500c20cec05841c3a0fe0c948c941c180d60b7c3a685250a86172431f8cdb2dc25b1ca4e83752dc60d740e08cab07bd07061fa816c81e703cc0c0c307001606020dacf91027103ce351837505be18fcb6380f2832f402c1928fc2831f3fe413c901e831b3f74890828521dd0186183800b073a01820c0d6e10cd905be2a08196828306cc0c081cd2d1625fc37940f78282070a06bc571021902d61c780f6816702cc19883231e6902ce78a83271e0d0276059809d217a02ce198832321ed027619390ae80cb3c2c1918f2880573b7c1918eea800b0014ab4802a80c70064b79402b805600141db822305560a94154800f009e018c00c80652de64d2439d809d04921c0caf2409d80261f140d2406f9e363bba032c00f00ca092438181e71969019600980690f8a0e9a031c02b000a006491a8181137500ae00283830c92018c15282a1049e0014ab48063054a0a84032821700560692032c33f039d00ae01587a5076e1c0c02780050706004c0328c5518e22ea4636406586d60d54032944f18a1019601f836b175d00ae02780130f8a018c1528005009e0e0c1f282a1076e0fa40d185d90682197c1d8802b10ee1cec0dc86f3039a02e4920869303961cb2031c2a5076e1c54002800f00c607c439b81a480c70edc38a800504460a94303874b003200aeb798876800b0edc11182ab001e019403181e7000a1c0438a865103c61eba002c0630f260aa41528295000a00ac04e806305520a941db8005005602cc111800f0e0a094492f8fc5216a0f3c85b4063876e0194031806f0ca61c0438182a9054a1ba4002802b0e0a0aac37384910166107c92f91691fd6458c8ae811b086e00c431080d680c7013c00982a1054a0edc0028065005602cc11182ab0426018c11c816f065602d20b7c2371f25018e109800f0ca23a5caf79601257e14340318245069a08bc3f7406f8026013c3e282a5052a01bc002913880df0014152816f22e20a94154800502de3f9c05983b7229e0c9c8b7925f00561ba414a871b0e2a457c037916682df001415282a90026013c0b787c51fd505be0158005076e1ba415281c118cd035e23e84e0813b42ac85b8fc5075e42ea037c3cd023644ccae4915a80570a8415283b70dd202cc00282a91fc2452438d913f0e2a4504381914505f6497c89e803108fa0e641b7802a80cb0edc032871500dd0196152800500ca42da037c2a5000a42fa032c0650cb6) (q (ReplayFast.packedGroup 6 0x3400782070e9a014c33886732b39014e9ac80b301ce003c0f1807703bd01360108049008e01c40028019002a004c3e48721060a10ac0a18053027d01260198021001e01cc66d874d0b92026c0b18579009203640ca404980e600843a6809b002600543e287c90bae1724b70803319b61d3c0388005003202bc7c885c9009a012433e853481370054009802100e61f142eb874d0b925b840198cdb0e9e01c40028019001a028c04d80af815e077204dc0150026030c006802101461f2439080710032092c06b80f7025a19f404d40c3801a005400987c528a604e2051c2a3036e048a04dc01301360a7c07084cf06d600fc607409b80da00fc1b4822c80ff189424086af1176000a03bc1b7000a06bc13e869f0de501ce03b80730042003400a8071013a0a8c12580130f92035c09c872128a608e40964077802a0432039c00d013a092c0c8800d2d56008400a8071013a0a8c1258013008a07d4120896d0f92091c39084a3022900ce3188635001a0272010c00d004206dc01980e7004200cc0db801500264fb403883df0f8a1f2419d870903aa2032010c00d00420c54030837702b205840b5828501321c54acf4021802a008438a8126804300540068073004201dc318874f19b61d34b7080a30b9206c203bc07300420034073407380e207c2010c02100e3005400994f88043003401080c301ca06e40d9801500260f7c3e2877f028900860dc81b3002a1d3c3188cdb2bea0bf200ac00d009e0e741fc818f002a00840f88077111e01fc16086310e9e336c3794021802a063c1fc804f001a01841bb8198802b013c019818f07f20e74027800d01425b84972822e801b4b44006804f073a0fe40c7865f002a07cc1608071036e07f4010407180e6026cb79873b066201c204dc09b066605bc8364015801a063c1fc804f25a203b431a830f077500369688013021a00540758389070653e43e487210e121c54a5d965b001a03cc07640eb87be005608692d10032071cb558015048a4f941f093490492096a00ac01500261f2439094f925a204541518124802b071c086801900261f24384814d0e4253e400280eb002a011c9d782c30286014eb3e824b24de09f200ac0eb038e043400c80130f921c240a6865f0bae054400a873908a2014a00ac65f0bae0c6c18f876708a200520a8d2590322014cb7940eba5a2071cb5580130f921c84a7c8151196203aa0a8c047088903ae0e380eb0346082c0b840eb80261f243848019021a19f4968872104da082c0f281f302a25a2c1d984af01d60b5a0f2d2d1038e5aac450801329f20014188811f04da09340a981b704a607940f8424d838e4b44124807a81d703ac070424984960642105c0130f921c2400c810d001e082c0a3864925a2071cb5588a129f20014188824904da094412681e528fa094e19b88332a19094612580ad15350926a27824797b604aa122c3a3007e32b20e3c10d038e090e0d19477027108ee0098b6d16a62ea45b4422d80262bf45768ba915f1071e968810d0032001400994f90f921c8411681c7008e050c125807a838f01ec12582a3038e08e607b867d047108b69a481b703660544a3b81f1045a092c33e8143038e08e606b820f022a1d0c4e441c7828604b406b41518cbe175c0a581b3037249340a8414d829a26ec0e3924d2bc908b60db880703e1083e01f859883fb07f478a832f1da507f619883331d89026e19a809a83d3006c138410d80261f1206bc10d06d2035a076c1f1036e03b20e9d2e904e102be05781d283bb09c413e41d3a4ea09f20e8c3e900d23c2c1988f3e838f0d044dd41478f6e57940a3419b8052066a0ccc09902b20a140b540ed81da096203fc07f111105660ac8320831f1c5400e4085859a208c0c782cd050a09dc8d08061244a066402296c90109066614282cd00c2489413b91a1056617fcb42832723c1063e0c780612042066415985ff2d0a0c9c8054199808a5b241c041938b92155a03fc07f2db6248c14283251f6901fe141832300fd05fe1ef83890eb905be7da828520e505ae5e888fa81fb03ec175827911d603f20acc333064a40220a2c5d705f901d600987c700e902b605b80ad03e101c60db80e500e102d61c28389016904d61d295e502e5046e08d85b482572a5c1ad8aba8227004c1d040eb81d612e40e940eb86d62b62069c0d306ce0dac1aa8c5081a7071c638835b1891034685c80bf836e0672046c14506bd022e0138192810b478419690a280b7016c0428c03077a364202dc0851ba501060208a5f0ae2295c9bf8e048083010402780d680832934528804114aa016c41a88dd07be295404581bf011a29746e38a5e811b36fc52f408b94aa47340098a5c808315c41ce8a56807b153c2a08041033200f42d6850d0b360e7432f96c100ce06f40ce82a70131019e284850f1c8d01060e8803d807a0a6c0fb803d00821424287864b02d2192c01e829b0b1e0104046850900ce10740ce83071e8e3d4c74d8689087a49e201ec013011a034428485a900ce107404980d30a9602fc27b85410a9a153c2d18501007a12cc17280670a12107404540d38a12024c05f8727011502fe3778eaf1d6a11ec758408d8fea1c4c04681271daa0ccc7af408d817e004c06885090b52152c383871d0e3e0c0c255808c81a3034406982a70fa1034e06882f90539) (ReplayFast.packedGroup 6 0x1bcc0ab81110f9200e6015807900061c3c0ae8070806b06e40d9810b005601e4006801306c21f240828cdb0de6127c0244021803e010416f82a30c7e01140018067005a00ac03c800f047e0084085836100be041433280ff0baa05a405c851f00321bcc01a81e3040600e201ac3e900d21aaa010c0130f8a008400f8035101a5b0201ac02d003e08fc16f82a30056000c093870f0286035a010c01f05be006400f82df006a0a8c001806700f20fa42eb802d0006004c3e480d70e9a0084106851f02ed00d603c80348083007c00180670fea00ac036804100a601341464053805a007c037823f0006019c3fa802b00f2003c27181ed0546026c0d981b900b2080c100805307d2175c9ac87a503be16d42378473021204ec051c36101ad014e03c8059001e004c029806926b2078caf2857f0f91026e00f802b0fea138c00c4071802601c45748369179902662ae956d08924c2a037c01f008a000c03387f5005a00ac03c800f001a004c036825500820134086801900b21d9c1a496d701921eac3e481690e56572cab6405982e60f8c029d0f1064e43fa026c3df036e0eec14281b907223a8c05a404780da01041428fcd064e3f6a020d0f5064e447a01cc20507c601bc0a49560803f000c09c8047001a00ac01682570072093c02c80130f8a175c3e4804100f2000c007820301320a4c00c968b0366014c0b48025003e1b743b987a50f46493423c8c31013a21cc39f925f0136083c16a804d0ada021a04dc005041e08ec4b5815b20663ebc240902c80a7006c0af814b05fe1d340294099800a06dc13e40478082006404c8041000a00ac13e81bb05d200b402381230006003403d8adb0e6e1f6c3a64071807e01c469d40998526026403d81372a9a07a2020c02b0082004c3e283df005606dc30f839102061a540dc81a90006175c17e96810cd90266091807b0127053c59d408b8cbe046a03bd3032d820024a62406d979243b2020c07b024655a40bf402b802600ac01682870f9100ae015802d800603da015c1270e3a000c01683df03520104402839107120c24091809d00561b74aa695130cd901060db819d01a20cbc831402d824e0c0c10987270e221c74374807707be01e4001800d00d600f40fb823d036a00b40dc81b72bea1a64045402d80260f7c0d48099033a009c59d8389069200b4020809b0126088c10f835500d9026e00984770225024e26c83690255010602080932a16026c26c8130805b3e0c1bc9103221a0354016409b96e22ccc5788b7702aa2d1204cd11d21fa207c86396dd05922cca03bc3df070601dc0db809b01320674b6d409986ea067404c409b80ee1c744df853e80ef004c03b871d0f9101de00987c901360f7c1c2838301160c0c12e835300ed026e36583de81271ab40494083823a045c7de4079821a000c12140719a4e2ea469f404781b207ac0f84021800a003400982e505ed000e041800d00261f243e2800327ca05d403c93850f560f7cb8e802106d6011c1aa8d80808f16f400293e5074a011c1aa87251b09011e166872b096a0b3408f80dd001e06ac6b382db1142075c0e4821d0abe39c41198e4b0bca11a410b402180260dac1aa8dbc8007020c0018013007e0dac613400381060224048809b02f2003c0b2874d0216004c3e486e9001a446403880050032011c1828297223e3f6c001841d051a442401090da800743b47ed90bd005e0ad440a87e9018a000c052848105fe105c884407180261f143e483df118e4944094821500e21c0c0bf409b8122022400987c50f9200fc04d801924a204a410c82150e06041418b817f06d65b0453681c1039640fa04dc08906d616f401f8a6d17e64d0c473934b119a305a048c03f01d102361ef800481131cfcb558244810702b400987c50f9202349d8874d195a020c00c812924a2231c10c82150e060e24acb807112d6041481d903f04f2412a038c07127a6050ca4d86b88107004c04693b1195a02b43e483df0122026c0518089052e020c02388432a8606ac70684cb1c31028e00980b28113170400987c50ac202246e98aa30bc24bf444c85950ee641d40838dcb1a4e0b9406f81350389026e0098e2b1b9a2ea4713409197d6300c0098ba917fd023605680130f8a1f24006808d0a221d1c3a680a307be024404d87ab02e643fa051c0a30dfa300a051c013014602ce71880af82420a7a051c0a3003209ec3568e188147006413d835b0d5a361a046c5d7001e023400c81a90efe02bc5fe80a31c5502be0b1857903fe0b62051c08306b6059c6c5408d8026028c2de807f2d561cfc057808d06b62f746c3808309a604aa057cdd318060c346c8408d8b7a15ac2ef889b262a4d0c04640ad80261f143e4800d27ca4c749e187ab07be5c7404d807f0123004c04880a39c1238c204dc005096a1cac14380d2812306ac6e9808d86b635da03fc44d1c5501ce03980fa80ef05645ef827f013101ce07a80fd064e0a141cf40718122147202ac38903e5013610788108093490439540438086447a019c38905820232010c68b00fd005600a800d0309005600a8019001a0efa00ac00d10ee4b443f8800d8026003400a8021003200140388049008e1f243908143027e092c13e803301ce5b84937403380e200840028049008e005400987c90e42050c125813f015a01543e2804d0066)))) (q (q (ReplayFast.packedGroup 6 0x5400d800d0516000c009827517de2f5416e83a9236900c60488027806e00c40138015001a013c00185bd006a374c6bb856b0e8600e43c588e7269655dc6e440398ee64de46ea4035806e00d42e485090062009c00d800d000a013c00180391b2200f40208e190ea61fb47ad855f0ad215b47068b6d2d563e44137817908920762020c753242100f62688e1880732ea4018403780360034027801304e500d6018801b001a0a3400282930516013c001874d195a48940108e3317523742010d1730c4e40848e586f50dda1bdc9109227242e574c8278037014e008410996f7045500c6006804f002600c45b483711c6100c6006804f002600549f28e31015e2ffa013c00d009e004c013835b1c61009e1ac8339001a013c018802706b62db2013c015001a0a3402793e500fe17240b1864d004d00c619c8015001a013c001851100624f943a68cad23ee0d6c02d40318b72144419c801b001a0a2c027800f037e2d4c1e08747061a12d426e84c5075604ac09e8b64802b00e42e4850900360034146804f2d16577c00a83e507d2068c0a086dd007a00c200ac00d009e577cb4585c90a12000c1c980150346076c10d80b7023e00340278138802b1724b45850907260054006804f003600141458003002601040b180350087010c90f921b0dda4702020c01b0026003402785090b92577c001968b072619ac2d9803d0ef60054146800505161f640208035837e0da41394015801a0a3400a4031954201d2017c03108224a6c0624021805e0f1a00dc0390a12003414680050516013c00180150e5200840c985d90bae154c0e8801b2baa00d41f54021801a0a2c0028003051a005439486e5017600e42e485090b4e00f4006828d004100e63a6800d051a000c01c8045037221da022c0450006003414683c3034e00f2022c0bb03a500f6b45808b043616d43bd82668073000c006828d0e9a107a019c00d051a04da011c1a30bb206e4a89821a803717542a985d7001a0a34002828b000600540d381ad0e525744019400d8036062c00d869507be079c006401b8036008c0c0830900360e441c7800300721b74aa682c504c500e600d8389007206dc0cf403980060aea00dc03905820f7c1f980f1007a268c134830b003617f430680bb003a0c041be89a917d2019201ec03d0037268c134860d0036313a01ec0f1013900e601c803d0d2a079a01ec03900c200f424940398072011201ec039007a011600683de807b06dc0308039007a0f7a01cc18b007100f61c4812280730a041ce836d0925008e1ce800d871200e4023828d044206dc011800d07120e1495283490271008e0078385008e0114114828d05720e440018089009a00f468192a5058e0824b3b81ef1ec6008a026c1b7008e0a341108003010a472a024c0030319011e0018389083d0106001804100864774194916880875c5c8e286eb0dea4722020d0a3214a1bac84f403587d20d24019c73702fa4f7a016c299034900ae0019120804f000c1f181731d7d008e05e86f28043000c0c2401fa4021bd48ff400d80c20eec02a80468007000c1ce800d00060fe402781b7003e01843fa83730572268c039401f803e00340db81b30006013c11882c100060fe4027801d02661eec050888f0201007e00681b70372000c1fc804f2de6197c39d8231019e00ca006c00307f2013c006801d0e361c0c374801f00c20a9c17389850072084c01d805510c20ccc82b8fb320aa419405880832bed007e03d95690245003600183f9009e003403d849302461d7479d8737189e143c011400d80c200e402a80270085000e015801f00060034030803900aa009c01082a7008500861dd802100762612006c003003e00b4109802b001a0014151828d006a01040248be10666446488f86f500990126830905720c6416c7d990550dea0122026d0ed223e436c7ed90ff00930abc05483ef29de57c2020c0410666000c01a8039003e0a34151802b001a418482b8fb320aa02a402487930f56038c8324049870601e41f44041800600d401c8383003e0a34151802b00f20034876911921b63f6c05483e90f261eac0719122807300e4833832521ed00e6193833320b100d600c8035000600b400f81ed054600940f58079001e0e541f18183007100d6001802d003e07b41518025006a07ac03c800f103605cc3b392b50073078459d874c806b007c151802d03da000c03c801907d201a482d832521e20096049967880430eec4c182650c71000e010801f00561fd402a84e300324d24009800d0f8a1f2401a80031a1200e43d5872a8007000c0108035003e01140a58be5002600b401587f500aa138c00c93490f8a1f240db81b9001e08fc100833f004a051c938870f06c2013201ac003003e00840a5806717ca004c01680452a0200ac3fa805509c600649a488bd07721f142eb86f303da06dc0078035047e08041a18025013202e455480a2806b0084015801f0fea0154271800302960064022806717ca004c006802d07721f142eb86f30f9206dc007803904aa26bc01280b9027e044406b402180261f1401a81b90366007c02082df0032175c01082a3056e18fc00180670fea00ac00680130f92336c01c8049009b04fc06b4035803e010431f8cdb003e1fd40018067008218fc16f82a30042175c01a801902160adc01580790026) (ReplayFast.packedGroup 6 0x2043cf91790fee478a012c02705320014006800320fe1e5c016401f846a0014009800d00060094192907f003e408a012c00d0006464c820801f8d1600c401f89b280170054004800b0c6a0092005c299000a00040068003214e46947d691cb204248940c480a9006a08d43f387e30fba20842fc80810f3e413c8c087f7244d002614c8005000e000400680030012429c7b091a51f5a3d748e590212442489419280a9006a1bd48f287e3003e20848c095f10c920abc8fb4009ad8e0a64002800d0006065c0048013006e08dc37a8027022e002c40d83ef05ea20b43f280350385002e0138009000a004c14c80370dea08dc0068003007a0c9483f8ed70fe6002c811403d804e00240028013053200dc37a8237001a000c8c98f390fe6002c82040278002000c0138f748017002414c8037046e0014009861d022e002a01bc00321160c948d640138006036a005c009053200340018013064a41fc005908a8027002414c800d0006464c8d6800b8d16002c01b40098006002484f400b815200a406287e70fba00cc14c80050006004c240848308fe002c02f8077008207ac33a80430e52084413a8345068e4d0c01e88e703124d2c495807c80170a640028001000600b412a881d00150106001807728a207ac1a28347007a0624005807d086a4fd201ed09721364fd43be92b0802b001c1ef80148077000c437803b211609dc13c884b188900ee003800d00060ccc198832720fe44e41b99192802b003400190dd0076000400180151f1900ee00182a3036e21ba016d08b214600ec83c40158e7e000c00a802d000a000c8908fdd21de433401dc68b006a4aaca074015800a000c00a8299007a00ec7ee403d800e000c1998327214647849a4814b07720cfc5f2973323e61ec403440158e7e005201dc0a9000600ecaf888270fd200d4877403b800643bc0038003055e00ec32491008077000c0c34037806a1bd4a4f40358152066a010c00707bd006600680030041001e0068003003200d400381b701f1001e001800720d100d601a800700320004006800300d60c5401b907f1eea425c84f862100763f0c15380bf214500ee13f80a92146046484d871f130500de00c800d00061fd402b4035803200d401b81b70fea012201bc035000e0064006800320fe21348454035800e00640068003001e06dc83f80ef2115001e01b874d000d009e0008003064a3e92005c003064a4742004c003064a4772003c00702a600d41ce8138800f4ca401d8019001a000c0b680270076054c00c81a9000606f42ce898310ee1c64383871f001a000c4c282e70012002c18180ff000d00ee0a98003004e0a9c43b4039817e489201bc1530032000c2e480370a5201ac43b403780320034001833b00ad009e0138018806b00040c84033815200a43d382ca806302ac02540278006003402b401d86020072011c04f001a000c02b82a72b6100861538056800300040db80032b62000415182a71a060dd400d8333004600840008d0300a1008e00082a3054e340c1ba801b0666000c0db90a28043000415182a71a060dd400d8333001a000c13c81b720fd007e30e868b046e0ab432380232e46073caf8825f112211b40d082250b86165a00dc00d0006469491282792395005e0068003002d0006000801180063f72007c00d0006031c00740018002000c0c2801b0e6e00440008063000656c200dc001002b000c0d2401180060304000800d01f1003e002827c800300440018d030496030401d800f000a000440e92c30c3643bc890911b22161a2c37a92a08023003400190dc8003003400190dd1a06000c00090ee801f261402440019a06084c125800304ee001400a800f0086000400886f5000a00aa008c6e9055a09dc00280a90006004c90d868b01021bdc1778821241a042c0879047094a13fc9468455003d00061568277000a02a4001835505da004490d8081104a209c3e687e903f2000406240118dea4482007c015055a09dc00280a90182084c12580030026003c90d89990c8e413401182610f3e17d4911801b002219ec09784a509f210d433488ad1122206441880208047209441087cd105600860fd835505e1006e323801b05e20afc417835b1162089200dc36b06aa032c1124011800a013c1258d030006004c95495cb012a025c3979211037e0da4168400f802a0ab413b8d03047e084c1258003001e0204412882910421f343e9882b05e20d540fd85f3002217da00ac23f00064332008c68b04fe11fc95495cb086a48348be81cd2375003e125827f0006084c11f800f237247fc8bd861d01020ab44128821116220ac112836b05e1003e13f868b0c4a4a82006c00d0032005400d93e5001e48d42a4854f0ab605ec1fe80330022008a00dc035004e00fc00d802117e22ea461440218062009c01f801b001a013c010874306d2022457e4021801a0a3400282930516000c0109224806300d42de8031004e00fc00a801b00061cfc3a685c9006e1d9c3d887730ef61e2c13788e7269652540df8aed15fa0fdc57940378036009c01880350e7e1d34288803f007200dc0668c2a806f009c01f80350e7e00e400a80310e9a172401b81630ed900e62b69551010e1dd45fa40378b7a00fc00680050516000c5768aff26860eb498388e7236a47cc296934b0dee177a01ac027007e)) (q (ReplayFast.packedGroup 3 0x6dc0068013003e027c00d86250902000404780a921b900060018005036e0034009801f013e001c45e80010052006c0a9843b00420bcc89c402189024a5c3f387e3109e20842089185059500060018005003e005400380011f5a3e5c45e83231f49007e00080031f1a000c0108299270e008414c801b000a054c00a8007001a000c89390dd21de22f492f80a9006643e48858227005e10ec1bd8412803700ac009c0070119001600383df0009002e13b91ca8013000c1ba82a70072006a002c003000a0a8cad84005800656c40028015001a000c14c80090016065c0098037004e007c0128325232602a401a87e31042) (q (ReplayFast.packedGroup 2 0xbe4004800b23490026000804f066600ea002c001009e001400c8010800b0014001800920420cc47f54005800a002600081b7004500160028001001a001e02e800e800b1cfc000804f000e000c00482df057a065a000c005036e000c7ee8005002a000c000925f224d00060018015224e000c8858003000a) (ReplayFast.packedGroup 1 0x1a000400280c1000e000402780030626007403040038006002400b800080130004027801d05cd000e00280c10002013c00680030092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33277 : (runProg 6 (evenMask 217) (s33277,get4 s33277 0) p33277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z6980,(R u1 Z3 1)⟩,⟨Z970,Z4574,(R Z7829 u64 64),Z970⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5273,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5751 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3712,Z7227,Z172⟩,⟨Z1107,Z4806,Z1107,Z1107⟩,⟨Z1962,(R Z5391 u102 102),Z1962,Z1962⟩,⟨(R Z2676 u124 124),(R Z5857 u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z348,(R Z3996 u87 87),(R (R (R Z7376 u16 16) u64 64) u80 80),Z348⟩,⟨Z1245,Z4937,Z1245,Z1245⟩,⟨(R Z2101 u102 102),Z5494,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2867,Z6302,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z557 107),Z4332,(R Z7566 u64 64),(R u107 Z557 107)⟩,⟨(R Z1491 u30 30),(R Z5030 u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R Z2294 u124 124),(R Z5660 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3150 109),(R (R Z6772 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7036 u64 64),(R u65 Z31 65)⟩,⟨Z996,(R Z4632 u102 102),(R Z7848 u64 64),Z996⟩,⟨Z1784,(R Z5300 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z5770,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3762,Z7288,Z192⟩,⟨(R u94 Z1136 94),Z4848,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2028,(R Z5421 u87 87),Z2028,Z2028⟩,⟨Z2731,(R (R Z6038 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z376,Z4074,(R (R (R Z7394 u16 16) u64 64) u80 80),Z376⟩,⟨Z1306,Z4959,Z1306,Z1306⟩,⟨Z2201,(R Z5527 u87 87),Z2201,Z2201⟩,⟨Z2883,Z6476,Z2883,Z2883⟩⟩,⟨⟨(R u45 Z638 45),(R Z4388 u87 87),(R Z7629 u64 64),(R u45 Z638 45)⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5050,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u109 Z2317 109),(R Z5680 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3238,Z6827,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z7127 u64 64),(R u65 Z67 65)⟩,⟨Z1019,(R Z4700 u124 124),Z1019,Z1019⟩,⟨Z1858,(R Z5335 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z5793 u102 102) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3825,(R (R Z7307 u16 16) u80 80),Z247⟩,⟨Z1161,Z4871,Z1161,Z1161⟩,⟨Z2055,(R Z5451 u124 124),Z2055,Z2055⟩,⟨Z2787,(R (R Z6172 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),(R Z4200 u87 87),Z7429,(R Z404 u80 80)⟩,⟨Z1398,(R Z4978 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2226 107),(R Z5550 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2958 62),(R Z6625 u64 64),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4482 u102 102),(R Z7681 u64 64),(R Z746 u16 16)⟩,⟨Z1586,Z5217,Z1586,Z1586⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5702 u124 124),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6915,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R (R Z7183 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1065,Z4750,Z1065,Z1065⟩,⟨Z1887,(R Z5370 u124 124),Z1887,Z1887⟩,⟨Z2647,(R (R Z5825 u102 102) u124 124),Z2647,Z2647⟩⟩,⟨⟨Z309,Z3875,(R (R Z7335 u16 16) u80 80),Z309⟩,⟨Z1215,(R Z4895 u124 124),Z1215,Z1215⟩,⟨Z2072,Z5472,Z2072,Z2072⟩,⟨(R Z2836 u87 87),(R (R Z6238 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4252,Z7477,(R u78 Z496 78)⟩,⟨(R u28 Z1421 28),Z5012,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2243 43),(R (R Z5569 u87 87) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R Z6711 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4532,(R Z7729 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R Z5250 u102 102),Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5725 u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,Z6934,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6990,(R u65 Z19 65)⟩,⟨(R Z983 u87 87),Z4588,Z7833,(R Z983 u87 87)⟩,⟨Z1731,Z5278,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z5756,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3718,Z7236,Z178⟩,⟨Z1122,(R Z4814 u87 87),Z1122,Z1122⟩,⟨Z1966,Z5399,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z5867 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4012,(R (R Z7381 u16 16) u80 80),(R Z352 u87 87)⟩,⟨(R Z1249 u87 87),(R Z4944 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5499,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,Z6318,Z2871,Z2871⟩⟩,⟨⟨(R u28 Z579 28),Z4342,Z7576,(R u28 Z579 28)⟩,⟨(R u94 Z1497 94),(R Z5035 u102 102),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2305 45),Z5665,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R Z6776 u16 16) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R (R Z7055 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u28 Z1000 28),Z4652,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u107 Z1818 107),(R Z5307 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z5775,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R Z7293 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u94 Z1141 94),Z4854,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2038,(R Z5425 u87 87),Z2038,Z2038⟩,⟨Z2750,Z6058,Z2750,Z2750⟩⟩,⟨⟨Z382,Z4084,Z7399,Z382⟩,⟨(R u26 Z1315 26),(R Z4963 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2206,(R Z5535 u87 87),Z2206,Z2206⟩,⟨Z2888,Z6504,Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4400 u87 87),Z7639,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,Z5193,Z1574,Z1574⟩,⟨(R u109 Z2322 109),(R (R Z5684 u102 102) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3244,(R Z6873 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7167,(R u65 Z71 65)⟩,⟨Z1028,(R Z4726 u124 124),Z1028,Z1028⟩,⟨Z1864,Z5353,Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z5803,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3829,(R (R Z7317 u16 16) u80 80),(R Z271 u14 14)⟩,⟨Z1166,(R Z4876 u102 102),Z1166,Z1166⟩,⟨Z2059,Z5458,Z2059,Z2059⟩,⟨Z2796,Z6186,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R Z7433 u64 64),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z4996,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2230 107),(R Z5554 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6646,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z750,Z4496,(R Z7686 u64 64),Z750⟩,⟨Z1590,(R Z5223 u87 87),Z1590,Z1590⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5709 u102 102),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z6919 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R (R (R Z7187 u16 16) u64 64) u80 80),Z141⟩,⟨(R Z1089 u87 87),Z4779,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1892 45),Z5375,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R Z5834 u102 102),Z2651,Z2651⟩⟩,⟨⟨Z320,Z3879,(R (R Z7339 u16 16) u80 80),Z320⟩,⟨Z1219,(R Z4923 u87 87),Z1219,Z1219⟩,⟨Z2083,Z5477,Z2083,Z2083⟩,⟨Z2840,(R (R Z6248 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u90 90),Z4272,(R Z7482 u64 64),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5016,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2247 43),(R Z5576 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),Z6716,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,(R Z4544 u124 124),Z7804,Z906⟩,⟨(R Z1622 u87 87),Z5257,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2482,(R (R Z5729 u102 102) u124 124),Z2482,Z2482⟩,⟨Z3378,Z6944,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7018,(R u65 Z23 65)⟩,⟨(R Z988 u87 87),Z4600,(R Z7839 u64 64),(R Z988 u87 87)⟩,⟨Z1756,Z5284,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z5761 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3733,(R Z7247 u64 64),Z184⟩,⟨Z1128,(R (R Z4823 u87 87) u124 124),Z1128,Z1128⟩,⟨Z1996,Z5408,Z1996,Z1996⟩,⟨(R u113 Z2712 113),(R (R Z5965 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,Z4036,(R (R Z7386 u16 16) u80 80),Z357⟩,⟨Z1254,(R Z4949 u124 124),Z1254,Z1254⟩,⟨Z2155,Z5505,Z2155,Z2155⟩,⟨Z2875,Z6336,Z2875,Z2875⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4356,Z7586,(R (R Z612 u80 80) u92 92)⟩,⟨(R u94 Z1501 94),(R Z5039 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2309 45),(R Z5669 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z6781,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R (R Z7063 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u28 Z1004 28),Z4678,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u107 Z1830 107),Z5315,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R Z5780 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R (R Z7299 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1151,(R Z4860 u102 102),Z1151,Z1151⟩,⟨Z2047,(R Z5430 u87 87),Z2047,Z2047⟩,⟨Z2764,Z6078,Z2764,Z2764⟩⟩,⟨⟨Z389,Z4100,Z7415,Z389⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z4969 u87 87),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2216 43),(R (R Z5539 u87 87) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4410 u87 87) u124 124),Z7663,(R u109 Z664 109)⟩,⟨Z1578,(R Z5208 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R Z5690 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z6899,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R (R Z7173 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1038,(R Z4737 u87 87),Z1038,Z1038⟩,⟨Z1873,(R Z5360 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z5811 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3858,(R (R Z7321 u16 16) u80 80),Z276⟩,⟨Z1203,(R (R Z4880 u102 102) u124 124),Z1203,Z1203⟩,⟨Z2063,Z5463,Z2063,Z2063⟩,⟨Z2809,Z6220,Z2809,Z2809⟩⟩,⟨⟨Z455,(R Z4224 u102 102),Z7442,Z455⟩,⟨(R Z1411 u92 92),Z5001,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2235 107),(R (R Z5560 u87 87) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6673,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4504 u124 124),(R Z7717 u64 64),(R Z774 u80 80)⟩,⟨Z1601,(R (R Z5227 u87 87) u102 102),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5713,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,(R (R Z6925 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3684,Z7196,Z159⟩,⟨(R Z1094 u87 87),(R Z4791 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5379 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z5840 u124 124),Z2660,Z2660⟩⟩,⟨⟨Z328,Z3883,(R (R Z7345 u16 16) u80 80),Z328⟩,⟨Z1223,Z4928,Z1223,Z1223⟩,⟨Z2093,(R Z5482 u102 102),Z2093,Z2093⟩,⟨Z2847,(R (R Z6266 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),(R Z4304 u124 124),(R Z7487 u64 64),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5021 u102 102),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2251 43),(R (R Z5581 u87 87) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),(R (R Z6748 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4556,Z7813,(R Z931 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5264,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u80 80),Z5739,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3392,Z6963,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7029,(R u65 Z27 65)⟩,⟨Z992,Z4620,Z7844,Z992⟩,⟨(R Z1779 u102 102),(R Z5291 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2521 113),(R (R Z5765 u102 102) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3758,Z7281,Z188⟩,⟨(R u94 Z1132 94),Z4843,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2020,Z5414,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z5986,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z4056,(R (R Z7390 u16 16) u80 80),Z366⟩,⟨(R Z1301 u90 90),Z4955,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,(R Z5523 u87 87),Z2177,Z2177⟩,⟨Z2879,(R Z6348 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4376 u87 87),(R Z7617 u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z1518,(R Z5044 u124 124),Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z5675,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),Z6794,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R (R Z7067 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z1008,Z4690,Z1008,Z1008⟩,⟨Z1850,Z5322,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z5789 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R (R Z7303 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1157,Z4864,Z1157,Z1157⟩,⟨Z2051,(R Z5446 u102 102),Z2051,Z2051⟩,⟨(R Z2783 u102 102),(R Z6098 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z398,(R Z4112 u124 124),(R Z7422 u64 64),Z398⟩,⟨Z1360,(R Z4973 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z5545 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z6532 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4470,(R Z7672 u64 64),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1582,Z5213,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z5697,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3298,Z6905,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R (R Z7177 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1042,Z4742,Z1042,Z1042⟩,⟨Z1882,(R Z5365 u102 102),Z1882,Z1882⟩,⟨Z2626,(R Z5819 u102 102),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R (R Z7329 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1207,(R Z4886 u124 124),Z1207,Z1207⟩,⟨Z2067,Z5467,Z2067,Z2067⟩,⟨Z2821,(R (R Z6233 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u26 Z475 26),Z4240,(R Z7467 u64 64),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5006,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2239 107),(R (R Z5565 u87 87) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R Z6698 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4520,Z7724,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,(R Z5234 u87 87),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5718,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R (R Z6929 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3691,(R Z7214 u64 64),Z164⟩,⟨Z1099,Z4801,Z1099,Z1099⟩,⟨Z1949,Z5385,Z1949,Z1949⟩,⟨Z2667,(R Z5847 u124 124),Z2667,Z2667⟩⟩,⟨⟨Z335,(R Z3962 u124 124),(R (R (R Z7352 u16 16) u64 64) u80 80),Z335⟩,⟨Z1240,Z4932,Z1240,Z1240⟩,⟨(R Z2097 u102 102),(R Z5487 u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2861 u64 64),(R (R Z6280 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4322,(R Z7521 u64 64),(R u107 Z548 107)⟩,⟨Z1477,Z5025,Z1477,Z1477⟩,⟨(R u107 Z2272 107),(R Z5655 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),(R (R Z6765 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z957,Z4566,Z7819,Z957⟩,⟨(R u94 Z1666 94),(R Z5269 u102 102),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u49 Z2505 49),(R Z5744 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3401,(R Z6970 u64 64),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z6981 u64 64),(R u1 Z4 1)⟩,⟨Z971,Z4576,Z7830,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5274 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5753 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3713,Z7233,Z173⟩,⟨Z1108,Z4809,Z1108,Z1108⟩,⟨Z1963,(R Z5392 u102 102),Z1963,Z1963⟩,⟨(R Z2678 u124 124),Z5859,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z349 u87 87),Z4002,(R (R Z7377 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1246,(R Z4938 u87 87),Z1246,Z1246⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5495,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2868,Z6304,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z558 107),Z4334,Z7567,(R u107 Z558 107)⟩,⟨(R u94 Z1493 94),(R Z5031 u102 102),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2299 45),Z5662,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R (R Z6773 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7052 u64 64),(R u65 Z32 65)⟩,⟨(R u28 Z997 28),(R Z4636 u102 102),(R Z7850 u64 64),(R u28 Z997 28)⟩,⟨(R u43 Z1789 43),Z5302,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z5771 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3763,(R Z7289 u64 64),Z193⟩,⟨(R u94 Z1138 94),Z4849,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2029,(R Z5422 u87 87),Z2029,Z2029⟩,⟨Z2734,(R (R Z6040 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),Z4076,(R (R Z7395 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z4960,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2202,(R (R Z5529 u87 87) u124 124),Z2202,Z2202⟩,⟨Z2884,Z6477,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4392 u87 87) u102 102),Z7630,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(R Z5051 u124 124),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u109 Z2318 109),(R Z5681 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3239,(R Z6828 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7150,(R u65 Z68 65)⟩,⟨Z1021,Z4708,Z1021,Z1021⟩,⟨Z1859,(R Z5336 u87 87),Z1859,Z1859⟩,⟨Z2575,(R Z5795 u102 102),Z2575,Z2575⟩⟩,⟨⟨Z263,Z3826,(R (R Z7308 u16 16) u80 80),Z263⟩,⟨Z1162,Z4872,Z1162,Z1162⟩,⟨Z2056,Z5453,Z2056,Z2056⟩,⟨Z2790,Z6174,Z2790,Z2790⟩⟩,⟨⟨(R Z405 u80 80),Z4206,Z7430,(R Z405 u80 80)⟩,⟨Z1400,Z4992,Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R (R Z5551 u87 87) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z6630,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4484 u102 102),Z7683,(R Z747 u16 16)⟩,⟨Z1587,Z5218,Z1587,Z1587⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5704,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z6916 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R (R Z7184 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1067,Z4769,Z1067,Z1067⟩,⟨Z1888,Z5372,Z1888,Z1888⟩,⟨Z2648,(R Z5827 u102 102),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3876,(R (R Z7336 u16 16) u80 80),Z310⟩,⟨Z1216,(R Z4898 u124 124),Z1216,Z1216⟩,⟨Z2080,(R Z5473 u102 102),Z2080,Z2080⟩,⟨(R Z2837 u87 87),(R (R Z6242 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4258 u87 87),(R Z7478 u64 64),(R u78 Z498 78)⟩,⟨(R u28 Z1422 28),(R Z5013 u102 102),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2244 43),(R Z5572 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),(R Z6712 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4536,(R Z7731 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),Z5252,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5726 u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z6991 u64 64),(R u65 Z20 65)⟩,⟨(R Z984 u87 87),(R Z4590 u102 102),Z7835,(R Z984 u87 87)⟩,⟨Z1742,Z5279,Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z5757,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3719,(R Z7237 u64 64),Z179⟩,⟨(R u94 Z1123 94),(R Z4815 u87 87),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1967,(R Z5400 u124 124),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z5870 u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z4016,(R (R (R Z7382 u16 16) u64 64) u80 80),Z353⟩,⟨(R Z1250 u87 87),Z4945,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5500 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,Z6320,Z2872,Z2872⟩⟩,⟨⟨(R Z587 u16 16),Z4346,(R Z7577 u64 64),(R Z587 u16 16)⟩,⟨(R u94 Z1498 94),Z5036,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2306 45),Z5666,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z6777 u16 16) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R (R Z7056 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5309,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z5776 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R (R Z7294 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1144,(R Z4856 u124 124),Z1144,Z1144⟩,⟨Z2043,(R Z5426 u87 87),Z2043,Z2043⟩,⟨(R u62 Z2751 62),Z6070,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z383,Z4088,Z7406,Z383⟩,⟨(R u26 Z1316 26),Z4965,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),(R Z5536 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,Z6506,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z657 109),(R Z4402 u87 87),Z7641,(R u109 Z657 109)⟩,⟨Z1575,(R Z5194 u87 87),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z5686 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,Z6876,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7168,(R u1 Z89 1)⟩,⟨Z1031,(R Z4728 u124 124),Z1031,Z1031⟩,⟨Z1867,(R Z5355 u102 102),Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z5804 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3830,(R (R Z7318 u16 16) u80 80),(R Z272 u14 14)⟩,⟨Z1167,(R Z4877 u102 102),Z1167,Z1167⟩,⟨Z2060,Z5459,Z2060,Z2060⟩,⟨Z2797,Z6206,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),Z4214,Z7438,(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z4997,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2232 107),(R Z5555 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6650 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4498,(R Z7687 u64 64),Z764⟩,⟨Z1591,(R Z5224 u87 87),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5710,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,(R (R Z6920 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3680,Z7189,Z146⟩,⟨(R Z1090 u87 87),Z4780,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1898 45),Z5376,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,(R (R Z5836 u102 102) u124 124),Z2652,Z2652⟩⟩,⟨⟨Z321,Z3880,(R (R Z7340 u16 16) u80 80),Z321⟩,⟨Z1220,Z4925,Z1220,Z1220⟩,⟨Z2084,(R Z5478 u124 124),Z2084,Z2084⟩,⟨Z2841,(R (R Z6252 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4276,Z7484,Z512⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5017,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2248 43),(R Z5577 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3047 u124 124),Z6727,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z921,Z4550,Z7808,Z921⟩,⟨(R Z1623 u87 87),Z5258,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2483 u80 80),(R Z5731 u102 102),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3380,(R Z6945 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7021 u64 64),(R u65 Z24 65)⟩,⟨Z989,Z4604,Z7840,Z989⟩,⟨Z1771,(R Z5286 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z5762 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3735,Z7270,Z185⟩,⟨(R u94 Z1129 94),(R Z4825 u87 87),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2006,(R Z5409 u124 124),Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R (R Z5966 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,(R Z4040 u124 124),(R (R (R Z7387 u16 16) u64 64) u80 80),Z359⟩,⟨(R u26 Z1255 26),Z4951,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2170,(R Z5507 u124 124),Z2170,Z2170⟩,⟨Z2876,Z6342,Z2876,Z2876⟩⟩,⟨⟨(R Z613 u80 80),(R Z4358 u124 124),(R Z7587 u64 64),(R Z613 u80 80)⟩,⟨Z1506,Z5041,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z5672 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3211,Z6788,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R (R Z7064 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1005,Z4680,Z1005,Z1005⟩,⟨Z1833,Z5316,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z5783 u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R (R Z7300 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1152,Z4861,Z1152,Z1152⟩,⟨Z2048,Z5443,Z2048,Z2048⟩,⟨Z2773,Z6082,Z2773,Z2773⟩⟩,⟨⟨Z391,Z4104,Z7416,Z391⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z4970 u87 87),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2217 43),(R Z5541 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2921 113),Z6526,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z4412 u87 87) u124 124),Z7665,(R u94 (R u78 Z703 78) 94)⟩,⟨Z1579,Z5210,Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z5693,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3261,(R (R Z6901 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R Z7174 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4739,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1875,Z5362,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z5815 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3859,(R (R Z7325 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1204,(R Z4882 u102 102),Z1204,Z1204⟩,⟨Z2064,Z5464,Z2064,Z2064⟩,⟨Z2810,Z6228,Z2810,Z2810⟩⟩,⟨⟨Z459,Z4232,(R Z7443 u64 64),Z459⟩,⟨Z1412,Z5002,Z1412,Z1412⟩,⟨(R u107 Z2236 107),(R (R Z5561 u87 87) u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6674,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4510,Z7718,(R Z775 u80 80)⟩,⟨Z1602,(R Z5229 u87 87),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5714 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,(R (R Z6926 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3686,Z7198,Z160⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨(R u109 Z1936 109),(R Z5382 u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2661,Z5842,Z2661,Z2661⟩⟩,⟨⟨Z330,Z3884,(R (R Z7346 u16 16) u80 80),Z330⟩,⟨Z1224,(R Z4929 u102 102),Z1224,Z1224⟩,⟨Z2094,(R Z5483 u102 102),Z2094,Z2094⟩,⟨Z2852,(R (R Z6270 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),Z4310,(R Z7488 u64 64),(R u107 Z542 107)⟩,⟨(R u28 Z1432 28),Z5022,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2252 43),(R Z5583 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3105,Z6751,Z3105,Z3105⟩⟩,⟨⟨Z932,(R Z4558 u102 102),(R Z7814 u64 64),Z932⟩,⟨(R u94 Z1653 94),(R Z5265 u124 124),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u49 Z2490 49),(R Z5740 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3393,Z6966,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7030 u64 64),(R u65 Z28 65)⟩,⟨Z993,(R Z4624 u102 102),(R Z7845 u64 64),Z993⟩,⟨(R Z1780 u102 102),Z5292,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2522,(R Z5767 u102 102),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3759,(R Z7282 u64 64),Z189⟩,⟨Z1133,Z4844,Z1133,Z1133⟩,⟨Z2021,(R Z5416 u124 124),Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6014,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4062,(R (R (R Z7391 u16 16) u64 64) u80 80),Z369⟩,⟨(R Z1302 u90 90),Z4956,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,(R (R Z5524 u87 87) u102 102),Z2178,Z2178⟩,⟨Z2880,Z6356,Z2880,Z2880⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4380 u87 87),(R Z7622 u64 64),(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1547 94),Z5046,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2314 109),Z5676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),Z6801,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7105,(R u65 Z64 65)⟩,⟨(R u28 Z1009 28),Z4692,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1852,Z5323,Z1852,Z1852⟩,⟨(R u113 Z2555 113),(R Z5790 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R (R Z7304 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1158,(R Z4865 u124 124),Z1158,Z1158⟩,⟨Z2052,Z5447,Z2052,Z2052⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6100 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4118,Z7423,(R Z400 u80 80)⟩,⟨(R u28 Z1361 28),(R Z4974 u87 87),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2223 43),(R Z5546 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z6616,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4472,(R Z7677 u64 64),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1583,(R Z5214 u102 102),Z1583,Z1583⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3299,Z6906,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R (R Z7180 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1044,(R Z4743 u102 102),Z1044,Z1044⟩,⟨Z1884,Z5367,Z1884,Z1884⟩,⟨Z2628,(R (R Z5820 u102 102) u124 124),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R (R Z7330 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1209,Z4890,Z1209,Z1209⟩,⟨Z2068,Z5468,Z2068,Z2068⟩,⟨Z2830,(R (R Z6234 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z486 78),(R Z4242 u124 124),Z7471,(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5007,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2240 107),(R Z5566 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R Z6700 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4522 u102 102),Z7725,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,Z5247,Z1610,Z1610⟩,⟨Z2435,Z5719,Z2435,Z2435⟩,⟨Z3352,(R (R Z6930 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3707,Z7215,Z165⟩,⟨Z1101,Z4803,Z1101,Z1101⟩,⟨Z1955,Z5386,Z1955,Z1955⟩,⟨Z2670,(R Z5851 u124 124),Z2670,Z2670⟩⟩,⟨⟨Z341,Z3976,(R (R Z7370 u16 16) u80 80),Z341⟩,⟨Z1241,Z4933,Z1241,Z1241⟩,⟨(R Z2098 u102 102),Z5489,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2864 u64 64),(R (R (R Z6289 u16 16) u64 64) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4324,(R Z7551 u64 64),(R u107 Z551 107)⟩,⟨Z1484,(R Z5026 u124 124),Z1484,Z1484⟩,⟨(R u107 Z2273 107),Z5657,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),(R (R Z6766 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z958,Z4568,Z7821,Z958⟩,⟨(R (R Z1676 u80 80) u92 92),Z5270,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2506 113),Z5746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z6971,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6987,(R u1 Z8 1)⟩,⟨Z972,(R Z4578 u124 124),(R Z7831 u64 64),Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5276,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z5754,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3715,Z7234,Z175⟩,⟨Z1111,(R Z4810 u124 124),Z1111,Z1111⟩,⟨Z1964,(R Z5393 u102 102),Z1964,Z1964⟩,⟨(R Z2679 u124 124),(R Z5861 u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4004,(R (R Z7378 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1247,Z4941,Z1247,Z1247⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5496 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2869,Z6306,Z2869,Z2869⟩⟩,⟨⟨Z559,(R Z4338 u102 102),Z7570,Z559⟩,⟨(R u94 Z1494 94),(R Z5032 u102 102),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2300 45),Z5663,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R (R Z6774 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R (R Z7053 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u28 Z998 28),(R (R Z4640 u102 102) u124 124),(R Z7851 u64 64),(R u28 Z998 28)⟩,⟨Z1807,Z5303,Z1807,Z1807⟩,⟨(R u49 Z2528 49),Z5773,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3764,(R Z7291 u64 64),Z194⟩,⟨(R u94 Z1139 94),Z4850,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2032,(R (R Z5423 u87 87) u102 102),Z2032,Z2032⟩,⟨(R u62 Z2748 62),Z6042,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4080,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z4961,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2203,(R Z5531 u87 87),Z2203,Z2203⟩,⟨Z2885,Z6486,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4396 u87 87),(R Z7632 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,Z5053,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z5682 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3241,(R Z6838 u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7165,(R u65 Z69 65)⟩,⟨Z1025,(R Z4712 u124 124),Z1025,Z1025⟩,⟨Z1862,(R (R Z5337 u87 87) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z5799 u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3827,(R (R Z7313 u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1163,(R Z4873 u124 124),Z1163,Z1163⟩,⟨Z2057,Z5455,Z2057,Z2057⟩,⟨Z2793,Z6176,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z414 1),Z4208,Z7431,(R u1 Z414 1)⟩,⟨Z1403,Z4993,Z1403,Z1403⟩,⟨(R u107 Z2228 107),(R Z5552 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u26 Z2962 26),Z6637,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4486,(R Z7684 u64 64),(R Z748 u16 16)⟩,⟨Z1588,(R Z5219 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2356 109),(R Z5706 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6917 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R (R Z7185 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1068,Z4774,Z1068,Z1068⟩,⟨Z1889,Z5373,Z1889,Z1889⟩,⟨Z2649,(R Z5828 u102 102),Z2649,Z2649⟩⟩,⟨⟨Z315,Z3877,(R (R Z7337 u16 16) u80 80),Z315⟩,⟨Z1217,(R Z4902 u124 124),Z1217,Z1217⟩,⟨Z2081,Z5474,Z2081,Z2081⟩,⟨(R Z2838 u87 87),(R (R Z6244 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z500,(R Z4260 u87 87),Z7479,Z500⟩,⟨(R u28 Z1423 28),Z5014,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2245 43),(R Z5573 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),Z6714,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z883,Z4540,(R Z7732 u64 64),Z883⟩,⟨(R Z1620 u87 87),Z5254,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5727 u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,Z6942,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7011,(R u65 Z21 65)⟩,⟨(R Z985 u87 87),(R Z4592 u102 102),(R Z7836 u64 64),(R Z985 u87 87)⟩,⟨Z1754,Z5281,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z5758 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3721,Z7244,Z181⟩,⟨(R u94 Z1126 94),(R Z4816 u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1968,(R Z5405 u124 124),Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z5954,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,(R Z4020 u102 102),(R (R Z7383 u16 16) u80 80),Z354⟩,⟨(R Z1251 u87 87),Z4947,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5502,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,Z6332,Z2873,Z2873⟩⟩,⟨⟨Z593,Z4348,Z7583,Z593⟩,⟨(R u94 Z1499 94),Z5037,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2307 45),Z5667,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R (R Z7061 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1002,(R Z4664 u124 124),Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R Z5311 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z5778,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R (R Z7295 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1149,Z4858,Z1149,Z1149⟩,⟨Z2044,(R Z5427 u87 87),Z2044,Z2044⟩,⟨(R u62 Z2754 62),Z6072,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z385,(R Z4090 u102 102),Z7411,Z385⟩,⟨(R u26 Z1317 26),(R Z4967 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),(R Z5537 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,Z6514,Z2891,Z2891⟩⟩,⟨⟨(R u109 Z659 109),(R Z4404 u87 87),(R Z7642 u64 64),(R u109 Z659 109)⟩,⟨Z1576,Z5204,Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z5688,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3252,(R Z6883 u64 64),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z7169 u64 64),(R u1 Z90 1)⟩,⟨(R Z1036 u92 92),Z4734,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1869,Z5356,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z5806,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3831,(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z273 u14 14)⟩,⟨Z1201,(R Z4878 u102 102),Z1201,Z1201⟩,⟨Z2061,Z5460,Z2061,Z2061⟩,⟨Z2807,Z6214,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),Z4216,Z7440,(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),Z4998,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z5556 u87 87) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6658,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4500,(R Z7711 u64 64),(R Z772 u80 80)⟩,⟨Z1592,(R Z5225 u87 87),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5711,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,(R (R Z6921 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z148,Z3682,Z7190,Z148⟩,⟨(R Z1091 u87 87),(R Z4781 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1899 45),Z5377,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2653,Z5838,Z2653,Z2653⟩⟩,⟨⟨Z322,Z3881,(R (R Z7341 u16 16) u80 80),Z322⟩,⟨Z1221,Z4926,Z1221,Z1221⟩,⟨Z2085,Z5480,Z2085,Z2085⟩,⟨Z2844,(R (R Z6262 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z519 43),(R Z4284 u102 102),(R Z7485 u64 64),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5018 u124 124),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2249 43),(R (R Z5578 u87 87) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u28 Z3061 28),(R (R Z6732 u16 16) u80 80),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z922,Z4552,Z7810,Z922⟩,⟨Z1625,(R Z5260 u102 102),Z1625,Z1625⟩,⟨(R Z2484 u80 80),(R Z5735 u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,Z6959,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7026 u64 64),(R u65 Z25 65)⟩,⟨Z990,Z4608,(R Z7841 u64 64),Z990⟩,⟨Z1772,(R Z5287 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R Z5763 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3739,(R Z7271 u64 64),Z186⟩,⟨(R u94 Z1130 94),Z4838,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2017,Z5411,Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z5972,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,Z4048,(R (R Z7388 u16 16) u80 80),Z363⟩,⟨Z1270,(R Z4952 u87 87),Z1270,Z1270⟩,⟨Z2175,(R Z5521 u87 87),Z2175,Z2175⟩,⟨Z2877,Z6344,Z2877,Z2877⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4360 u124 124),Z7610,(R (R Z614 u80 80) u92 92)⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z5673,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3229,Z6789,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R Z7065 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u28 Z1006 28),(R Z4682 u124 124),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1837,Z5317,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5785,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R (R Z7301 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1154,Z4862,Z1154,Z1154⟩,⟨Z2049,Z5444,Z2049,Z2049⟩,⟨(R (R Z2781 u102 102) u126 126),Z6086,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z392,Z4108,Z7419,Z392⟩,⟨(R u26 Z1327 26),(R (R Z4971 u87 87) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2218 43),(R (R Z5543 u87 87) u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),Z6528,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4418 u87 87),(R Z7666 u64 64),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1580,Z5211,Z1580,Z1580⟩,⟨(R u109 Z2328 109),Z5694,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3262,Z6902,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R (R Z7175 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1040 u92 92),Z4740,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1876,Z5363,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z5817 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3860,(R (R Z7327 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1205,Z4884,Z1205,Z1205⟩,⟨Z2065,(R Z5465 u102 102),Z2065,Z2065⟩,⟨Z2815,(R Z6230 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z462 26),Z4236,Z7463,(R u26 Z462 26)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5003,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2237 107),(R (R Z5562 u87 87) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,Z6693,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4512,Z7720,Z776⟩,⟨Z1604,(R Z5230 u87 87),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5716,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R (R Z6927 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3688,Z7200,Z161⟩,⟨Z1096,(R Z4796 u124 124),Z1096,Z1096⟩,⟨(R Z1939 u102 102),Z5383,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2664,Z5843,Z2664,Z2664⟩⟩,⟨⟨Z331,Z3885,(R (R Z7349 u16 16) u80 80),Z331⟩,⟨Z1227,Z4930,Z1227,Z1227⟩,⟨Z2095,(R Z5484 u102 102),Z2095,Z2095⟩,⟨Z2853,(R (R Z6274 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),(R Z4314 u87 87),Z7507,(R u107 Z545 107)⟩,⟨(R u28 Z1433 28),Z5023,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2269 107),(R (R Z5585 u87 87) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6763 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4560 u102 102),Z7815,(R Z933 u90 90)⟩,⟨(R u94 Z1655 94),Z5267,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u49 Z2491 49),Z5742,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,Z6967,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,Z7032,(R u65 Z29 65)⟩,⟨(R u28 Z994 28),(R Z4626 u102 102),Z7846,(R u28 Z994 28)⟩,⟨Z1781,(R Z5295 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z5768,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3760,Z7285,Z190⟩,⟨Z1134,Z4845,Z1134,Z1134⟩,⟨Z2022,(R Z5419 u87 87),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z6026 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,Z4064,(R (R Z7392 u16 16) u80 80),Z372⟩,⟨(R Z1304 u90 90),Z4957,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2196,(R Z5525 u87 87),Z2196,Z2196⟩,⟨Z2881,Z6450,Z2881,Z2881⟩⟩,⟨⟨Z618,(R Z4384 u87 87),Z7625,Z618⟩,⟨(R u94 (R u78 Z1548 78) 94),Z5047,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u109 Z2315 109),(R Z5677 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3236 u64 64),Z6824,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7110,(R u65 Z65 65)⟩,⟨Z1016,Z4696,Z1016,Z1016⟩,⟨Z1853,(R Z5324 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z5791 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R (R Z7305 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1159,Z4867,Z1159,Z1159⟩,⟨Z2053,Z5448,Z2053,Z2053⟩,⟨(R (R Z2785 u102 102) u126 126),Z6161,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4120,Z7427,(R Z401 u80 80)⟩,⟨(R u28 Z1362 28),(R Z4975 u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2224 43),(R Z5547 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z6622,Z2942,Z2942⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4476,Z7678,(R (R u78 Z719 78) u80 80)⟩,⟨Z1584,Z5215,Z1584,Z1584⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5699 u124 124),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3300,Z6911,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R (R Z7181 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1045,Z4746,Z1045,Z1045⟩,⟨Z1885,Z5368,Z1885,Z1885⟩,⟨Z2645,(R Z5823 u102 102),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3873,(R (R (R Z7331 u16 16) u64 64) u80 80),Z300⟩,⟨Z1210,(R Z4891 u124 124),Z1210,Z1210⟩,⟨Z2069,Z5469,Z2069,Z2069⟩,⟨Z2834,(R (R Z6235 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z489,(R Z4244 u124 124),(R Z7473 u64 64),Z489⟩,⟨(R u28 Z1419 28),Z5008,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2241 107),(R Z5567 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3015 43),(R Z6709 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4524 u102 102),(R Z7726 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z5248,Z1611,Z1611⟩,⟨(R Z2456 u64 64),Z5721,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3353,(R (R (R Z6931 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z166,Z3708,Z7223,Z166⟩,⟨Z1102,Z4804,Z1102,Z1102⟩,⟨Z1956,Z5389,Z1956,Z1956⟩,⟨Z2673,Z5853,Z2673,Z2673⟩⟩,⟨⟨Z344,Z3984,(R (R Z7373 u16 16) u80 80),Z344⟩,⟨Z1243,(R Z4934 u124 124),Z1243,Z1243⟩,⟨(R Z2099 u102 102),Z5490,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2865 u64 64),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4328,(R Z7556 u64 64),(R u107 Z554 107)⟩,⟨(R Z1489 u30 30),Z5028,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2275 107),Z5658,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),(R (R Z6767 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z959,Z4570,(R Z7822 u64 64),Z959⟩,⟨Z1678,Z5271,Z1678,Z1678⟩,⟨(R u113 Z2507 113),(R Z5747 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z6988,(R u1 Z18 1)⟩,⟨Z982,(R Z4580 u124 124),(R Z7832 u64 64),Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z5755,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3716,Z7235,Z176⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z1965,(R Z5396 u102 102),Z1965,Z1965⟩,⟨(R Z2680 u124 124),(R Z5863 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z351 u87 87),Z4008,(R (R Z7379 u16 16) u80 80),(R Z351 u87 87)⟩,⟨(R Z1248 u87 87),Z4942,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5498,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2870,Z6308,Z2870,Z2870⟩⟩,⟨⟨Z565,(R Z4340 u102 102),Z7574,Z565⟩,⟨(R u94 Z1496 94),(R (R Z5033 u102 102) u124 124),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2301 45),(R Z5664 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z6775 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R (R Z7054 u16 16) u80 80),Z35⟩,⟨Z999,(R Z4648 u102 102),(R Z7852 u64 64),Z999⟩,⟨(R u107 Z1815 107),(R Z5304 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z5774,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R Z7292 u64 64),(R u1 Z195 1)⟩,⟨Z1140,Z4853,Z1140,Z1140⟩,⟨Z2035,(R Z5424 u87 87),Z2035,Z2035⟩,⟨(R u62 Z2749 62),Z6044,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z380,Z4082,(R (R (R Z7397 u16 16) u64 64) u80 80),Z380⟩,⟨(R u28 (R u26 Z1311 26) 28),Z4962,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2204,(R Z5532 u87 87),Z2204,Z2204⟩,⟨Z2886,(R Z6490 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4398 u87 87),Z7638,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R Z5055 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z5683 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z6864,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7166 u64 64),(R u65 Z70 65)⟩,⟨Z1027,Z4720,Z1027,Z1027⟩,⟨Z1863,(R Z5339 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z5802,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3828,(R (R Z7316 u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1164,Z4875,Z1164,Z1164⟩,⟨Z2058,(R Z5456 u102 102),Z2058,Z2058⟩,⟨Z2795,Z6178,Z2795,Z2795⟩⟩,⟨⟨Z429,Z4210,Z7432,Z429⟩,⟨Z1404,(R Z4994 u102 102),Z1404,Z1404⟩,⟨(R u107 Z2229 107),(R Z5553 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z6638,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4492,Z7685,(R Z749 u16 16)⟩,⟨Z1589,Z5221,Z1589,Z1589⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5708,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3314 u126 126),(R (R Z6918 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3675,(R (R Z7186 u16 16) u80 80),Z139⟩,⟨Z1076,Z4778,Z1076,Z1076⟩,⟨Z1890,(R Z5374 u102 102),Z1890,Z1890⟩,⟨Z2650,(R (R Z5832 u102 102) u124 124),Z2650,Z2650⟩⟩,⟨⟨Z318,Z3878,(R (R Z7338 u16 16) u80 80),Z318⟩,⟨Z1218,Z4922,Z1218,Z1218⟩,⟨Z2082,Z5476,Z2082,Z2082⟩,⟨(R Z2839 u87 87),(R (R Z6246 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4266,Z7480,(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5015,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2246 43),(R (R Z5574 u87 87) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),(R (R Z6715 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4542 u124 124),Z7798,(R u26 Z894 26)⟩,⟨Z1621,(R Z5255 u124 124),Z1621,Z1621⟩,⟨Z2478,(R Z5728 u102 102),Z2478,Z2478⟩,⟨Z3375,Z6943,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7017,(R u65 Z22 65)⟩,⟨Z986,Z4596,Z7838,Z986⟩,⟨Z1755,(R Z5282 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z5760,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3722,Z7246,Z182⟩,⟨Z1127,(R Z4821 u87 87),Z1127,Z1127⟩,⟨Z1969,Z5407,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z5962,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4032,(R (R Z7384 u16 16) u80 80),Z356⟩,⟨(R Z1252 u87 87),Z4948,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5503 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,Z6334,Z2874,Z2874⟩⟩,⟨⟨Z606,Z4354,Z7584,Z606⟩,⟨(R u94 Z1500 94),Z5038,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2308 45),Z5668,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z6779,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R (R Z7062 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u28 Z1003 28),Z4676,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1828 107),(R Z5313 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z5779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R (R Z7296 u16 16) u80 80),(R u65 Z225 65)⟩,⟨Z1150,Z4859,Z1150,Z1150⟩,⟨Z2046,(R (R Z5428 u87 87) u124 124),Z2046,Z2046⟩,⟨Z2757,Z6074,Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4092 u102 102),Z7412,Z386⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z4968 u87 87),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2214 43),(R Z5538 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2892,Z6518,Z2892,Z2892⟩⟩,⟨⟨(R u109 Z660 109),(R Z4408 u87 87),Z7660,(R u109 Z660 109)⟩,⟨Z1577,(R Z5205 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2325 109),Z5689,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z6885 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7172 u64 64),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),Z4736,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1870,Z5359,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z5807,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3854,(R (R Z7320 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1202,(R Z4879 u102 102),Z1202,Z1202⟩,⟨Z2062,(R Z5461 u124 124),Z2062,Z2062⟩,⟨Z2808,Z6218,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z449 65),Z4220,Z7441,(R u65 Z449 65)⟩,⟨(R Z1410 u92 92),(R Z4999 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),(R Z5558 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6670 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4502 u124 124),Z7713,(R Z773 u80 80)⟩,⟨Z1599,(R Z5226 u87 87),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5712,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R (R Z6924 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3683,Z7191,Z158⟩,⟨Z1093,Z4783,Z1093,Z1093⟩,⟨(R u109 Z1930 109),Z5378,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2654,Z5839,Z2654,Z2654⟩⟩,⟨⟨Z323,Z3882,(R (R (R Z7342 u16 16) u64 64) u80 80),Z323⟩,⟨Z1222,Z4927,Z1222,Z1222⟩,⟨Z2092,(R Z5481 u102 102),Z2092,Z2092⟩,⟨Z2846,(R (R Z6264 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z522 43),(R Z4302 u124 124),Z7486,(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5020,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2250 43),(R Z5580 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u28 Z3067 28),Z6746,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z930 u90 90),Z4554,Z7812,(R Z930 u90 90)⟩,⟨(R u28 Z1630 28),Z5263,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R Z2485 u80 80),Z5738,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,Z6960,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7028,(R u65 Z26 65)⟩,⟨(R u28 Z991 28),(R Z4612 u124 124),(R Z7842 u64 64),(R u28 Z991 28)⟩,⟨(R Z1778 u102 102),(R (R Z5289 u102 102) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2520 113),(R Z5764 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3756,(R Z7277 u64 64),Z187⟩,⟨Z1131,Z4839,Z1131,Z1131⟩,⟨Z2018,(R Z5412 u124 124),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z5984,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z4054,(R (R Z7389 u16 16) u80 80),Z365⟩,⟨Z1293,Z4954,Z1293,Z1293⟩,⟨Z2176,(R Z5522 u87 87),Z2176,Z2176⟩,⟨Z2878,(R Z6346 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z615 u92 92),(R Z4374 u87 87),Z7613,(R Z615 u92 92)⟩,⟨Z1510,Z5043,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z5674,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R Z6792 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7066 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u28 Z1007 28),(R Z4684 u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1849,Z5321,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z5787 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R (R Z7302 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1155,Z4863,Z1155,Z1155⟩,⟨Z2050,Z5445,Z2050,Z2050⟩,⟨(R Z2782 u126 126),Z6094,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z395,(R Z4110 u124 124),Z7421,Z395⟩,⟨(R (R u26 Z1332 26) u30 30),(R Z4972 u87 87),(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨(R u43 Z2221 43),(R Z5544 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R Z6530 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4420 u87 87),Z7671,(R u94 (R u78 Z714 78) 94)⟩,⟨Z1581,Z5212,Z1581,Z1581⟩,⟨Z2329,(R Z5695 u124 124),Z2329,Z2329⟩,⟨Z3263,Z6904,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R (R Z7176 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1041 u92 92),Z4741,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1880,Z5364,Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z5818 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3861,(R (R Z7328 u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1206,Z4885,Z1206,Z1206⟩,⟨Z2066,Z5466,Z2066,Z2066⟩,⟨Z2818,(R Z6232 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z463,Z4238,Z7466,Z463⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5004 u102 102),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2238 107),(R (R (R Z5563 u87 87) u102 102) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z6694,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4516,(R Z7722 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,(R (R Z5232 u87 87) u124 124),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5717 u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,(R (R Z6928 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,Z3690,(R Z7201 u64 64),Z162⟩,⟨Z1098,(R Z4799 u87 87),Z1098,Z1098⟩,⟨Z1944,Z5384,Z1944,Z1944⟩,⟨Z2666,(R Z5844 u124 124),Z2666,Z2666⟩⟩,⟨⟨Z333,Z3886,(R (R Z7351 u16 16) u80 80),Z333⟩,⟨Z1239,Z4931,Z1239,Z1239⟩,⟨(R Z2096 u102 102),(R (R Z5485 u102 102) u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2856,(R (R Z6278 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),(R Z4316 u87 87),Z7517,(R u107 Z547 107)⟩,⟨Z1466,Z5024,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z5653,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6764 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z934 u90 90),Z4564,(R Z7817 u64 64),(R Z934 u90 90)⟩,⟨Z1660,Z5268,Z1660,Z1660⟩,⟨(R u49 Z2495 49),Z5743,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3399,Z6969,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7033 u64 64),(R u65 Z30 65)⟩,⟨Z995,(R Z4628 u102 102),(R Z7847 u64 64),Z995⟩,⟨(R Z1782 u102 102),Z5299,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2524 49),Z5769,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3761,(R Z7286 u64 64),Z191⟩,⟨(R u94 Z1135 94),(R Z4846 u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2026,(R Z5420 u87 87),Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z6034,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4068 u87 87),(R (R Z7393 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R Z1305 u90 90),(R Z4958 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2197,(R Z5526 u87 87),Z2197,Z2197⟩,⟨Z2882,Z6452,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z634 45),(R Z4386 u87 87),Z7628,(R u45 Z634 45)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5048 u124 124),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u109 Z2316 109),Z5679,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z6825,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z7116,(R u65 Z66 65)⟩,⟨Z1018,(R Z4698 u124 124),Z1018,Z1018⟩,⟨Z1856,Z5326,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z5792 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3818,(R (R (R Z7306 u16 16) u64 64) u80 80),Z244⟩,⟨Z1160,(R Z4868 u102 102),Z1160,Z1160⟩,⟨Z2054,Z5449,Z2054,Z2054⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6165 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4198 u87 87),Z7428,(R Z403 u80 80)⟩,⟨Z1397,(R (R Z4976 u87 87) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R (R Z5548 u87 87) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z6624,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4480,Z7680,Z724⟩,⟨Z1585,Z5216,Z1585,Z1585⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,Z6913,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R (R Z7182 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1064,(R Z4748 u124 124),Z1064,Z1064⟩,⟨Z1886,Z5369,Z1886,Z1886⟩,⟨Z2646,(R Z5824 u102 102),Z2646,Z2646⟩⟩,⟨⟨Z308,Z3874,(R (R Z7332 u16 16) u80 80),Z308⟩,⟨Z1211,Z4894,Z1211,Z1211⟩,⟨Z2070,(R Z5470 u124 124),Z2070,Z2070⟩,⟨(R Z2835 u87 87),(R (R Z6236 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4250,Z7476,(R u78 Z492 78)⟩,⟨(R u28 Z1420 28),(R Z5009 u124 124),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2242,(R Z5568 u87 87),Z2242,Z2242⟩,⟨(R u43 Z3018 43),(R Z6710 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4528,Z7728,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z5249,Z1614,Z1614⟩,⟨(R Z2457 u16 16),(R Z5722 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,Z6933,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z167,Z3710,(R Z7226 u64 64),Z167⟩,⟨Z1105,(R Z4805 u102 102),Z1105,Z1105⟩,⟨Z1959,(R Z5390 u102 102),Z1959,Z1959⟩,⟨(R Z2675 u124 124),(R Z5854 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z347 u87 87),(R Z3994 u87 87),(R (R Z7375 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1244,Z4936,Z1244,Z1244⟩,⟨Z2100,(R Z5491 u124 124),Z2100,Z2100⟩,⟨(R Z2866 u64 64),Z6296,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4330,(R Z7563 u64 64),(R u107 Z556 107)⟩,⟨(R Z1490 u30 30),(R Z5029 u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2277 107),Z5659,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),(R (R Z6771 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z960,Z4572,(R Z7826 u64 64),Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5272,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z5749,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z6978,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33277 ok33277)
