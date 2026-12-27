import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s39625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880243) (lf 8560136018197622521894) (lf 57349)) (node (lf 10551960965571011592206) (lf 11275624488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7986405415) (lf 7822230222052832739358) (lf 7986405415) (lf 7986405415)) (node (lf 5436448785) (lf 8560081958509419560968) (lf 5436448785) (lf 5436448785))) (node (node (lf 79791760605869320014209028) (lf 3293443) (lf 8707800054874742849596) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 5829855753602429288464) (lf 57727649128485) (lf 57727649128485)) (node (lf 9224227823600260169882) (lf 8265096200508301541416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 7674701295563557027852) (lf 1777753) (lf 1777753))) (node (node (lf 2080497675) (lf 3277117) (lf 2080497675) (lf 2080497675)) (node (lf 103915460059277) (lf 139647641436176) (lf 103915460059277) (lf 103915460059277)) (node (lf 1614019) (lf 8265069186607118663734) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 8560081965106489327636) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 29139004465157) (lf 3506553) (lf 29139004465157) (lf 29139004465157)) (node (lf 105564995944616) (lf 10603446300) (lf 105564995944616) (lf 105564995944616)) (node (lf 13893197963) (lf 950356288330924052) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 127556100358206) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1597587) (lf 134705476960436) (lf 7674692304856976687146) (lf 1597587)) (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 450613) (lf 105563719991326) (lf 450613) (lf 450613)) (node (lf 941365585509941392) (lf 96766418878476) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 110512261243017) (lf 3391763) (lf 8707908145663846449220) (lf 110512261243017)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557138605) (lf 109962706092076) (lf 106115557138605) (lf 106115557138605)) (node (lf 14564270233) (lf 114358739402766) (lf 14564270233) (lf 14564270233))) (node (node (lf 927828394321764486) (lf 3375433) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488486540) (lf 6715371531134182948888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887))) (node (node (lf 954862087250813060) (lf 13087408144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816619585683) (lf 918833285130780700) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724033677) (lf 15973736558) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 130857722298476) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13221568645) (lf 8255332411) (lf 9003074050948594499626) (lf 13221568645)) (node (lf 125906229502117) (lf 900827140340645946) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638710399019) (lf 7822230227550390878248) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771093) (lf 8560027917512914272268) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13624270987) (lf 3473695) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 6862963493724590800912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 69823216705591) (lf 100067638165556) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 8781415869095107444750) (lf 1810587) (lf 1810587))) (node (node (lf 10035389090457605734408) (lf 3424597) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449600043) (lf 9371756720948718764056) (lf 7449600043) (lf 7449600043)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 103365502009386) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159239) (lf 107212987154460) (lf 12282159239) (lf 12282159239)) (node (lf 29140480991253) (lf 954868679756480540) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 1098994320172548156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 6567833613938326896676) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 10134610055) (lf 17114816703) (lf 8707746005082144538672) (lf 10134610055)) (node (lf 1035920284480454790) (lf 954875284275494988) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 103916399648939) (lf 102265856147496) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038938879508502) (lf 7231916387398939181068) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 95117487743109) (lf 3359023) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 102264245534736) (lf 59926672416805) (lf 59926672416805)) (node (lf 140200551866527) (lf 9371900851529957670964) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 127553281785876) (lf 6241755165) (lf 6241755165))) (node (node (lf 936845489248239752) (lf 3539297) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288670225) (lf 112160387203096) (lf 3288670225) (lf 3288670225)) (node (lf 128107668906181) (lf 123159530176596) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 134152230699056) (lf 16040927463) (lf 16040927463))) (node (node (lf 3959660571) (lf 878301993499017246) (lf 3959660571) (lf 3959660571)) (node (lf 99517816152213) (lf 7084306415907579953182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 107761266884616) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 9002857874867945439268) (lf 7449944145) (lf 7449944145))))) (node (node (node (node (lf 1138821) (lf 7852679253) (lf 8781695105466144456742) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 11544059948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510223377) (lf 78074720927756) (lf 6510223377) (lf 6510223377))) (node (node (lf 92919001325703) (lf 3547567) (lf 8781695117560772362300) (lf 92919001325703)) (node (lf 3288670217) (lf 6862873421732043227152) (lf 3288670217) (lf 3288670217)) (node (lf 33539064504365) (lf 9371954888128416448552) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973385241) (lf 8707800028486463782924) (lf 5973385241) (lf 5973385241))) (node (node (lf 5301854223) (lf 3408193) (lf 5301854223) (lf 5301854223)) (node (lf 97318390243469) (lf 819738698689249304) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 9002812830075578630164) (lf 15101272273) (lf 15101272273))) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446778294416) (lf 864783491727163420) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 59928820162635) (lf 14161362986) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108541313192) (lf 114362363281476) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1409359877) (lf 8523800631) (lf 9002857878166480322602) (lf 1409359877)) (node (lf 1351717) (lf 878304194132918326) (lf 1351717) (lf 1351717)) (node (lf 450601) (lf 7822347315643144585246) (lf 450601) (lf 450601)) (node (lf 696403) (lf 107761535320076) (lf 696403) (lf 696403))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 7084261372214724771856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 105565801316524) (lf 7822347323339725979692) (lf 105565801316524) (lf 105565801316524)) (node (lf 761883) (lf 6272631653468280750094) (lf 761883) (lf 761883))) (node (node (lf 26939175854093) (lf 3375437) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228259883) (lf 7527028270378879615000) (lf 4228259883) (lf 4228259883)) (node (lf 8412634141899923931268) (lf 139650460008506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 134151425392676) (lf 1925315) (lf 1925315))) (node (node (lf 3691192343) (lf 878300893584719896) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273753084066) (lf 12080021532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306960629957) (lf 1004399484933111844) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 6936723459416915230756) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 11074183301) (lf 17114816699) (lf 9002812845468741419056) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 12483584058) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 67624059232307) (lf 6863008542915004121128) (lf 67624059232307) (lf 67624059232307)) (node (lf 8117540287063797563540) (lf 8560036924712169029644) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1155085) (lf 3195173) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7379508356586416799760) (lf 26941055131685) (lf 26941055131685)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 8781496933888400261134) (lf 2056403) (lf 2056403))) (node (node (lf 97316511015049) (lf 3408215) (lf 97316511015049) (lf 97316511015049)) (node (lf 7449403407) (lf 7527091320773662916632) (lf 7449403407) (lf 7449403407)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 127554758180906) (lf 16443580645) (lf 16443580645))) (node (node (lf 1677893641) (lf 107214597963804) (lf 1677893641) (lf 1677893641)) (node (lf 4094074901) (lf 13690830876) (lf 4094074901) (lf 4094074901)) (node (lf 131405666967751) (lf 76974940848136) (lf 131405666967751) (lf 131405666967751)) (node (lf 909391) (lf 8560081973902582349860) (lf 909391) (lf 909391)))) (node (node (node (lf 13356032135) (lf 9408965512754617893054) (lf 9003056039848619868208) (lf 13356032135)) (node (lf 26940786663461) (lf 13826023502) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911276715) (lf 7527172394363048755240) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 8781442889593360089100) (lf 2023641) (lf 2023641))) (node (node (lf 774698310208405636) (lf 3309875) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124849165) (lf 7527172381168909221904) (lf 33538124849165) (lf 33538124849165)) (node (lf 1144019321196298398) (lf 7600896327959819272246) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123160135106764) (lf 6272631656766815633428) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (node (lf 401425) (lf 116558433779736) (lf 401425) (lf 401425)) (node (lf 8560262142083443769540) (lf 950363984107126792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 127555295051826) (lf 16040911047) (lf 16040911047))) (node (node (lf 12550660251) (lf 10940039198) (lf 12550660251) (lf 12550660251)) (node (lf 134702859460773) (lf 7822176178857304195102) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523155985) (lf 130851011411976) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315529777) (lf 8560172045895129923620) (lf 7315529777) (lf 7315529777))))) (node (node (node (node (lf 1138823) (lf 13724904574675183108148) (lf 7231916403891613597738) (lf 1138823)) (node (lf 999903581552459926) (lf 864790095440904244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855784546461073558) (lf 8264961087021922041886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709085573321) (lf 6493920523659648335884) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 92918464454789) (lf 3326217) (lf 8707746012778725933118) (lf 92918464454789)) (node (lf 97318121824421) (lf 711647907975233552) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738221977629) (lf 7822239236948668891180) (lf 35738221977629) (lf 35738221977629)) (node (lf 729161) (lf 8781713105571002810380) (lf 729161) (lf 729161))) (node (node (lf 113809185431687) (lf 3522881) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577741) (lf 10200776728) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 9003074038853966594068) (lf 942147) (lf 942147))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031319406406334308386) (lf 11274616860) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344827939109294114947140) (lf 12617146428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 134153572876356) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483134469) (lf 17114783927) (lf 9002866885365735079978) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 434217) (lf 9371900839435329765406) (lf 434217) (lf 434217)) (node (lf 1728707) (lf 130851279847436) (lf 1728707) (lf 1728707))) (node (node (lf 2885787659) (lf 3375389) (lf 2885787659) (lf 2885787659)) (node (lf 3959791659) (lf 6715371526736136437776) (lf 3959791659) (lf 3959791659)) (node (lf 69823350956091) (lf 123156845821996) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 8707601871202370748430) (lf 1007691) (lf 1007691))) (node (node (lf 44533509398543) (lf 3359055) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449485351) (lf 9371702677753190219800) (lf 7449485351) (lf 7449485351)) (node (lf 5302198343) (lf 116561118134336) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 104464745218086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 927841584031383580) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 1004399485335765034) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233580) (lf 6567806592340562624548) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1105927) (lf 2089087) (lf 8707709976285125509168) (lf 1105927)) (node (lf 3691323431) (lf 1008913531800387648) (lf 3691323431) (lf 3691323431)) (node (lf 94905178124558541550665770) (lf 7822239234749645635624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 729159) (lf 7010528436916257636364) (lf 729159) (lf 729159))) (node (node (lf 24740957921293) (lf 3162407) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 6863008529720864587792) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691405495) (lf 109963242962996) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 9002947934765865107470) (lf 2056347) (lf 2056347))) (node (node (lf 114908697043081) (lf 3391835) (lf 114908697043081) (lf 114908697043081)) (node (lf 11142328850567661961230) (lf 100065759117336) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 99135754527523827993837576) (lf 113263388508236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 97868346441776) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122707067016) (lf 116559171977244) (lf 84122707067016) (lf 84122707067016)) (node (lf 7852171285) (lf 1008922871206674460) (lf 7852171285) (lf 7852171285)) (node (lf 113813078204559) (lf 78074452492296) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 8707664933691781955620) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 40133852274697) (lf 17047486656) (lf 7010609522600271380530) (lf 40133852274697)) (node (lf 3288670247) (lf 14228676692) (lf 3288670247) (lf 3288670247)) (node (lf 138001528610987) (lf 109962437656616) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 8707664920497642422284) (lf 1728663) (lf 1728663))) (node (node (lf 918828891447050372) (lf 3178809) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238059478307651596) (lf 109960827043856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4362575921) (lf 7822284278442500816950) (lf 4362575921) (lf 4362575921)) (node (lf 778271) (lf 8707601874500905631764) (lf 778271) (lf 778271))) (node (node (lf 12013756563) (lf 3506545) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 139648178307096) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443769480) (lf 1004396184787566604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 107764756545596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 33537050976269) (lf 810740302842593320) (lf 33537050976269) (lf 33537050976269)) (node (lf 1098981675319574692) (lf 6715389548831227346974) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510223439) (lf 6936714436824497684488) (lf 6510223439) (lf 6510223439)) (node (lf 13577299093589848621104) (lf 8781695104366632828964) (lf 13577299093589848621104) (lf 13577299093589848621104))))) (node (node (node (node (lf 1204363) (lf 134706416615604) (lf 8781442906086034505770) (lf 1204363)) (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 1107989974220062870) (lf 8264979101420431556638) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 114912724066449) (lf 9002677717688710758412) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 110512261111941) (lf 3440913) (lf 9003074061943710777406) (lf 110512261111941)) (node (lf 128104984289447) (lf 819734300642738192) (lf 128104984289447) (lf 128104984289447)) (node (lf 11658630518499585720364) (lf 7600896322462261133356) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 14564368585) (lf 93468018163726) (lf 14564368585) (lf 14564368585))) (node (node (lf 711647915559436422) (lf 3227973) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812884109) (lf 7822131139562495524888) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713432342661) (lf 109963645616186) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 97867541135396) (lf 1990885) (lf 1990885))) (node (node (lf 810731505810817156) (lf 878300893047848976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617462112403) (lf 819754091852234780) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886871749) (lf 14161674320) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 134154378182736) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 4630814725) (lf 958569) (lf 8560226092389193351210) (lf 4630814725)) (node (lf 125905692598437) (lf 13087719478) (lf 125905692598437) (lf 125905692598437)) (node (lf 335897) (lf 94569274638376) (lf 335897) (lf 335897)) (node (lf 64327135043605) (lf 6493992581253686394892) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11476770955) (lf 3522845) (lf 11476770955) (lf 11476770955)) (node (lf 129204227498123) (lf 7822176171160722800656) (lf 129204227498123) (lf 129204227498123)) (node (lf 8523358271) (lf 7379517383576880857140) (lf 8523358271) (lf 8523358271)) (node (lf 1827037) (lf 8781397854696597929998) (lf 1827037) (lf 1827037))) (node (node (lf 10035244958226898321416) (lf 3490127) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228210727) (lf 7379508360984463310872) (lf 4228210727) (lf 4228210727)) (node (lf 13490512007) (lf 7600977402648716738632) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 130853024677926) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671546515) (lf 10939990040) (lf 10671546515) (lf 10671546515)) (node (lf 7852171315) (lf 1144014369366392860) (lf 7852171315) (lf 7852171315)) (node (lf 8707854107422429315212) (lf 950367285326413872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 8560054952304818077732) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 9597689991) (lf 14093884494345342271550) (lf 8560145030894435418160) (lf 9597689991)) (node (lf 127004935774343) (lf 13087801408) (lf 127004935774343) (lf 127004935774343)) (node (lf 105016045559987) (lf 7379535391378320605224) (lf 105016045559987) (lf 105016045559987)) (node (lf 679959) (lf 8707628891700623392780) (lf 679959) (lf 679959))) (node (node (lf 81000834017446539126980612) (lf 3162411) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 8264961079325340647440) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200686117047) (lf 113261777895476) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 97866467393556) (lf 6510321741) (lf 6510321741))) (node (node (lf 936828446616682632) (lf 3440993) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477613) (lf 105563317338136) (lf 4362477613) (lf 4362477613)) (node (lf 114912455614601) (lf 116562057658446) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 114361021104176) (lf 15369543845) (lf 15369543845))) (node (node (lf 118757524684936) (lf 756694358199435294) (lf 118757524684936) (lf 118757524684936)) (node (lf 93091568025196665124454420) (lf 17046683676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191291231262545068174) (lf 93467615510536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017630414) (lf 7674692301558441803812) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 8707718990081450033212) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 1144037463741677664) (lf 7046766631) (lf 7046766631)) (node (lf 9224227824150620029098) (lf 9371864816135868874792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023623) (lf 7674692288364302270476) (lf 2023623) (lf 2023623))) (node (node (lf 1140973575) (lf 3359035) (lf 1140973575) (lf 1140973575)) (node (lf 130304007577771) (lf 113259361976336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12953575601) (lf 9371846809433940754486) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 8707628896098669903892) (lf 1826975) (lf 1826975))) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318390276241) (lf 864777994168942620) (lf 97318390276241) (lf 97318390276241)) (node (lf 13893214411) (lf 1004406080392364044) (lf 13893214411) (lf 13893214411)) (node (lf 860201) (lf 130854501072956) (lf 860201) (lf 860201))) (node (node (lf 10478164998020038606860) (lf 900812295390167080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 6494001586253917896712) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 8560054953404329705510) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 155655) (lf 16846315699) (lf 8560145025396877279270) (lf 155655)) (node (lf 10551960982613777399830) (lf 13087604776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 93696104730988573316399126) (lf 8264952079822667284510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510223433) (lf 8560136001704948105224) (lf 6510223433) (lf 6510223433))) (node (node (lf 84122371432583) (lf 3318163) (lf 8781587031169715273788) (lf 84122371432583)) (node (lf 2751766537) (lf 6198790635077291409424) (lf 2751766537) (lf 2751766537)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (node (lf 6510288981) (lf 8707718963693170966540) (lf 6510288981) (lf 6510288981))) (node (node (lf 43432789794827) (lf 3326269) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884139) (lf 711652306021744664) (lf 130304812884139) (lf 130304812884139)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 8707655917696434176020) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 46731190509573) (lf 3187075) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318323159184) (lf 810740295393411100) (lf 97318323159184) (lf 97318323159184)) (node (lf 8634004080183119200394) (lf 14161313828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 129755123646526) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 7158066364012550996100) (lf 2023543) (lf 8560136020396645777450) (lf 7158066364012550996100)) (node (lf 1368227) (lf 13087703092) (lf 1368227) (lf 1368227)) (node (lf 4362526745) (lf 7822320294045380313118) (lf 4362526745) (lf 4362526745)) (node (lf 1008921229322190992) (lf 97865930522636) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 6198790635083801870468) (lf 3178773) (lf 8707908152260916215888) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 6198817656675055681552) (lf 128104984289417) (lf 128104984289417)) (node (lf 105565801365684) (lf 9371846803936382615596) (lf 105565801365684) (lf 105565801365684)) (node (lf 1008925627771322520) (lf 127552879132686) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 927828394254614662) (lf 3408201) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707709974640019669132) (lf 6862945483724127797272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 125908377182341) (lf 9371900854828492554298) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 127554355527716) (lf 1892547) (lf 1892547))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 927840484519739420) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306960662733) (lf 16376291444) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 134156257230956) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 10000375941) (lf 8255266875) (lf 9003083058147849257002) (lf 10000375941)) (node (lf 125906229436549) (lf 954865386523361338) (lf 125906229436549) (lf 125906229436549)) (node (lf 67624193466427) (lf 8264952085320225423400) (lf 67624193466427) (lf 67624193466427)) (node (lf 134705007206549) (lf 8707601870102859120652) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 11476885643) (lf 3490079) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 94567664025616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4228341791) (lf 9371765743541136310324) (lf 4228341791) (lf 4228341791)) (node (lf 2056415) (lf 7010555459613533536270) (lf 2056415) (lf 2056415))) (node (node (lf 79724190736521) (lf 3473749) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449436175) (lf 6863008534118911098904) (lf 7449436175) (lf 7449436175)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 104465013653546) (lf 7852564517) (lf 7852564517))) (node (node (lf 6715326495144419672198) (lf 92369915805724) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987412517) (lf 12885426204) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 950373883335802942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909415) (lf 6936768495413189017636) (lf 909415) (lf 909415)))) (node (node (node (lf 11208351879) (lf 17114783983) (lf 8560226095687728234544) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103916399648923) (lf 9371783751342576058408) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777875) (lf 7674638245168773726220) (lf 1777875) (lf 1777875))) (node (node (lf 112709673787525) (lf 3457327) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538393350157) (lf 9371783738148436525072) (lf 33538393350157) (lf 33538393350157)) (node (lf 140200551833759) (lf 123157382692916) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 129752305074196) (lf 15101305045) (lf 15101305045))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 401449) (lf 7822347312344609701912) (lf 401449) (lf 401449)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 103366038880306) (lf 16577798375) (lf 16577798375))) (node (node (lf 3959676955) (lf 864780749256523806) (lf 3959676955) (lf 3959676955)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523156041) (lf 114358336749576) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944113) (lf 8560145024297365651492) (lf 7449944113) (lf 7449944113))))) (node (node (node (node (lf 1204357) (lf 7852564565) (lf 6567833617236861780010) (lf 1204357)) (node (lf 87421577519247) (lf 13087637548) (lf 87421577519247) (lf 87421577519247)) (node (lf 100617327796375) (lf 7379517371482252951582) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912858317001) (lf 8781289767206029213708) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 110511187370119) (lf 3178761) (lf 8781713131959281877052) (lf 110511187370119)) (node (lf 7046832169) (lf 7526956208386795044880) (lf 7046832169) (lf 7046832169)) (node (lf 33539064504349) (lf 139649252048936) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288969) (lf 8781587004781436207116) (lf 6510288969) (lf 6510288969))) (node (node (lf 87420906365067) (lf 3440961) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 864774695634042904) (lf 130304007577765) (lf 130304007577765)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764496) (lf 8707709960891962720276) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 900812289282998300) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 14966669354) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108407095464) (lf 127556503011396) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 2483101701) (lf 17114783987) (lf 7674701312056231444522) (lf 2483101701)) (node (lf 29140078370853) (lf 878307492667850806) (lf 29140078370853) (lf 29140078370853)) (node (lf 450585) (lf 113260301500446) (lf 450585) (lf 450585)) (node (lf 942163) (lf 114358605185036) (lf 942163) (lf 942163))) (node (node (lf 7379454317793767399558) (lf 3408153) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044931881915957384) (lf 86871082516496) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1564735) (lf 113261241024556) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 6936714440123032567822) (lf 680011) (lf 680011))) (node (node (lf 44531361898509) (lf 3391821) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288686607) (lf 7822176175558769311768) (lf 3288686607) (lf 3288686607)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 93469628776486) (lf 1925283) (lf 1925283))) (node (node (lf 2080563219) (lf 878301993096364056) (lf 2080563219) (lf 2080563219)) (node (lf 8929043885775664726162) (lf 837769590141796380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 950362886474530852) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 8560036937906308562980) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221666949) (lf 16846315707) (lf 7231970450385677025328) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 12482797626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 67624059232299) (lf 7084369471799921393704) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002018649834406036) (lf 6494019602851450667020) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 15944059559947) (lf 3260709) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538393350187) (lf 7527082309176361648144) (lf 33538393350187) (lf 33538393350187)) (node (lf 8523341879) (lf 105565196386356) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 8781505941087655018510) (lf 1728667) (lf 1728667))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449600015) (lf 7600878297068635340824) (lf 7449600015) (lf 7449600015)) (node (lf 57729796874249) (lf 9371954905720602493000) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 129753781469226) (lf 15638241477) (lf 15638241477))) (node (node (lf 10330573011789929414664) (lf 107214866432028) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852236853) (lf 954876376337989660) (lf 7852236853) (lf 7852236853)) (node (lf 114912858267791) (lf 6051162634893771505672) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 8707655926492527198244) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 7305658333200028598407) (lf 17114603713) (lf 8781713125362212110384) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 1008922875703066708) (lf 2751782949) (lf 2751782949)) (node (lf 105015911276699) (lf 7600959370658021179432) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777815) (lf 9002803818478277361676) (lf 1777815) (lf 1777815))) (node (node (lf 918813498284261508) (lf 3522869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59927477723173) (lf 7600959357463881646096) (lf 59927477723173) (lf 59927477723173)) (node (lf 1581121) (lf 7822257256844736544822) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 6493992585651732906004) (lf 794719) (lf 794719))) (node (node (lf 10403094675) (lf 3408241) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 9371900836136794882072) (lf 3288703017) (lf 3288703017)) (node (lf 7969930299079227113608) (lf 14161117196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 129754318340146) (lf 16040911015) (lf 16040911015))) (node (node (lf 12550627475) (lf 10603749406) (lf 12550627475) (lf 12550627475)) (node (lf 134702859460757) (lf 8264898036627138740254) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412361) (lf 134149546344456) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 8707800041680603316260) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 1204359) (lf 134706483601589) (lf 7674638261661448142890) (lf 1204359)) (node (lf 999903581552459918) (lf 954862082686615587) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1107989974220161190) (lf 100066161770526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912858284177) (lf 6567707499954620760076) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 110510650499205) (lf 3244301) (lf 8560226103384309628990) (lf 110510650499205)) (node (lf 92919941079177) (lf 756683904920027152) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221912093) (lf 100067101294636) (lf 35738221912093) (lf 35738221912093)) (node (lf 5973286937) (lf 9003074034455920082956) (lf 5973286937) (lf 5973286937))) (node (node (lf 113810124972175) (lf 3547567) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 6198817661073102192664) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681115943859833552900) (lf 7822284280641524072506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 1144006672784883740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 14966816828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 127557308317776) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 4630618117) (lf 16577781943) (lf 7674728333653995716650) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 1008913531129298998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 434201) (lf 123155906297886) (lf 434201) (lf 434201)) (node (lf 1990867) (lf 134149814779916) (lf 1990867) (lf 1990867))) (node (node (lf 2885804043) (lf 3391773) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 7379454313390888255504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362592311) (lf 139649520484396) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 8781388847497343172622) (lf 614427) (lf 614427))) (node (node (lf 26939175837705) (lf 3408207) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228259855) (lf 6715389545532692463640) (lf 4228259855) (lf 4228259855)) (node (lf 6912860231) (lf 123158187999296) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 114360350015526) (lf 1876069) (lf 1876069))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 4094074931) (lf 954863182198259740) (lf 4094074931) (lf 4094074931)) (node (lf 8117504253868195217548) (lf 1004406082405629994) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 6936741473815424745508) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1006706695) (lf 14093884496544902529118) (lf 8781496952580097933360) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 12885426211) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 94905178124558541550665754) (lf 8264961092519480180776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974937) (lf 7231889365801174908940) (lf 974937) (lf 974937))) (node (node (lf 42333143965709) (lf 3211559) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 7379517363785671557136) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691405471) (lf 9371846808334429126708) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 90169885884436) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 114910844559501) (lf 3318163) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142328850567661928462) (lf 9371765728147973521432) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 99135754527527676485877768) (lf 116561923440716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 103365904662576) (lf 15906676901) (lf 15906676901))) (node (node (lf 972861642219094152) (lf 116561319460892) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538661720085) (lf 14227767324) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532717199) (lf 8781289765007005958152) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017663206) (lf 8781451909986754379812) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 40134926016521) (lf 17047486656) (lf 8781496953679609561138) (lf 40134926016521)) (node (lf 26940786663433) (lf 15033720928) (lf 26940786663433) (lf 26940786663433)) (node (lf 102816351084699) (lf 9371846801737359360040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 9002812825677532119052) (lf 1827015) (lf 1827015))) (node (node (lf 918828891648401540) (lf 3211577) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 7600977371862391160848) (lf 97318390292645) (lf 97318390292645)) (node (lf 1441187619047702576) (lf 105565330604086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 9002749779680795328532) (lf 1843423) (lf 1843423))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 756691601501437980) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443753096) (lf 950356287794053132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 114361826410556) (lf 1908841) (lf 1908841))) (node (node (lf 10478020865789331144716) (lf 819747502097350696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1098981675319574676) (lf 6862963501421172195358) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53331750412305) (lf 7010501413119470108680) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657385143260282928) (lf 9003056033251550101540) (lf 1657385143260282928) (lf 1657385143260282928))))) (node (node (node (node (lf 1335435) (lf 134706416484532) (lf 9002803834970951778346) (lf 1335435)) (node (lf 319523) (lf 1008913530995081268) (lf 319523) (lf 319523)) (node (lf 9076653868811560468630) (lf 102265185058846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556881) (lf 90169349013516) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 92919001391241) (lf 3457297) (lf 9003083069142965534782) (lf 92919001391241)) (node (lf 128104447402121) (lf 837748699420655632) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557187765) (lf 102266124582956) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368537) (lf 96766553096206) (lf 14564368537) (lf 14564368537))) (node (node (lf 7600770206283894702214) (lf 3260741) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 86871619387416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 125908377215173) (lf 112162668904506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 103365099356196) (lf 1876163) (lf 1876163))) (node (node (lf 954846693886673028) (lf 819744752043212816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133602945179827) (lf 837768490630152220) (lf 133602945179827) (lf 133602945179827)) (node (lf 130305886871693) (lf 15570985064) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 129757942218856) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 9463472261) (lf 1693418338862825560) (lf 8707908131370195288106) (lf 9463472261)) (node (lf 99517145063557) (lf 1144014369366392867) (lf 99517145063557) (lf 99517145063557)) (node (lf 11511056562061215858712) (lf 6715425583125804515368) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 102762974726248130400632900) (lf 6567779557548658819084) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13624254603) (lf 3359007) (lf 13624254603) (lf 13624254603)) (node (lf 129205167022219) (lf 8264898028930557345808) (lf 129205167022219) (lf 129205167022219)) (node (lf 69823350956063) (lf 7600878312461798129716) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 6494019603950962294798) (lf 1810643) (lf 1810643))) (node (node (lf 82209907429028706310520840) (lf 3539279) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 2886000655) (lf 7822230218754297856024) (lf 2886000655) (lf 2886000655)) (node (lf 15503843527) (lf 8265060189303468556360) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 134151559610406) (lf 7852630117) (lf 7852630117))) (node (node (lf 12282159251) (lf 10201096216) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 918836583665713180) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707854109071898083468) (lf 950373882396278832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10134560903) (lf 115457101795695841518534718) (lf 8707718983484380266544) (lf 10134560903)) (node (lf 127005875298439) (lf 1008916280780783688) (lf 127005875298439) (lf 127005875298439)) (node (lf 105016045559979) (lf 7527109343968265453608) (lf 105016045559979) (lf 105016045559979)) (node (lf 974919) (lf 9002776796880513089548) (lf 974919) (lf 974919))) (node (node (lf 95117487743115) (lf 3244331) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 100065222246416) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200686117023) (lf 9371873829932193398836) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 103364025614356) (lf 6510321693) (lf 6510321693))) (node (node (lf 7674638247921714299016) (lf 3473761) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 7822320290746845429784) (lf 3288702993) (lf 3288702993)) (node (lf 128106595147913) (lf 9371900865823608832078) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 127555160834096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118757524668552) (lf 878294296917508126) (lf 118757524668552) (lf 118757524668552)) (node (lf 103915996995749) (lf 6641584558137745408030) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297806) (lf 96766150443016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976937) (lf 8560136017098110894116) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 7674728343549600366652) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 17046986878) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224227824150620029082) (lf 8265069178910537269288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1630359) (lf 8560136003903971360780) (lf 1630359) (lf 1630359))) (node (node (lf 2080514063) (lf 3391803) (lf 2080514063) (lf 2080514063)) (node (lf 103915460059301) (lf 116557896908816) (lf 103915460059301) (lf 103915460059301)) (node (lf 12953559217) (lf 8265060179407863906358) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 9002776801278559600660) (lf 1843297) (lf 1843297))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 900806791724777500) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772262603) (lf 14161133582) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 134153036005436) (lf 7047028777) (lf 7047028777))) (node (node (lf 85837127663780156267462668) (lf 900827139132686376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309043) (lf 7084360459103108497438) (lf 4228309043) (lf 4228309043)) (node (lf 44535388905489) (lf 6936723444023752441864) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 6936768496512700645414) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9224480056519836713138) (lf 8781505954281794551846) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 1144021519011135528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015642841255) (lf 98966650126366) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750363153) (lf 8560145008904202862600) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 92918464454791) (lf 3350935) (lf 9002947960054632546364) (lf 92918464454791)) (node (lf 7046766629) (lf 6346364587667236257808) (lf 7046766629) (lf 7046766629)) (node (lf 35738222026805) (lf 9371900844932887904296) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385289) (lf 7674728317161321299980) (lf 5973385289) (lf 5973385289))) (node (node (lf 2080497671) (lf 3350935) (lf 2080497671) (lf 2080497671)) (node (lf 130303739125901) (lf 756688302966538264) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663171) (lf 9371873831031705026614) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 9002803822876323872788) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995944592) (lf 819747494782369820) (lf 105564995944592) (lf 105564995944592)) (node (lf 1679437) (lf 14966620196) (lf 1679437) (lf 1679437)) (node (lf 128108541542568) (lf 130854635290686) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1089541) (lf 1040503) (lf 8707709972986590625834) (lf 1089541)) (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 532535) (lf 109961766567966) (lf 532535) (lf 532535)) (node (lf 1008921229322158224) (lf 103363488743436) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 8781713142954398154832) (lf 7379382255801213173892)) (node (lf 792726454291169416) (lf 6641539514444890226704) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 105565801365676) (lf 112161729380396) (lf 105565801365676) (lf 105565801365676)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931))) (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 7084306412609045069848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412670172896167502018) (lf 123157785346106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 129753378816036) (lf 1892515) (lf 1892515))) (node (node (lf 2080579607) (lf 756694357796782104) (lf 2080579607) (lf 2080579607)) (node (lf 133602945163411) (lf 954862082686615580) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510062301325) (lf 1004396186398179364) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 134156391448686) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11074117765) (lf 17114816755) (lf 7674647272159237783600) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 954870335869190202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064487979) (lf 98967321215016) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 9002749775282748817420) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13624500363) (lf 3522847) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 9371720687753653223440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 1826971) (lf 8781442890692871716878) (lf 1826971) (lf 1826971))) (node (node (lf 97316511015053) (lf 3539285) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228177935) (lf 7084369463003828371480) (lf 4228177935) (lf 4228177935)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 107763548586026) (lf 6778560549) (lf 6778560549))) (node (node (lf 1253401) (lf 107213658325020) (lf 1253401) (lf 1253401)) (node (lf 64324987412501) (lf 954873077803057180) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929432590) (lf 1071972722542493758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 7010555471708161441828) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13355835527) (lf 17114783935) (lf 9002947953457562779696) (lf 13355835527)) (node (lf 1035927981061849222) (lf 13691805772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103916399583387) (lf 7379562412976084877352) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827033) (lf 8560081960708442816524) (lf 1827033) (lf 1827033))) (node (node (lf 112711552868493) (lf 3162419) (lf 112711552868493) (lf 112711552868493)) (node (lf 59927477755949) (lf 7527136352371890192400) (lf 59927477755949) (lf 59927477755949)) (node (lf 864796144299327646) (lf 9371954894725486215220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305037) (lf 130851816718356) (lf 15101305037) (lf 15101305037))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 4362477585) (lf 113259898847256) (lf 4362477585) (lf 4362477585)) (node (lf 128107132035209) (lf 139652204838996) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 104465550524466) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671579283) (lf 878307491057238046) (lf 10671579283) (lf 10671579283)) (node (lf 134702322573461) (lf 7527028273677414498334) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 127552476479496) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 8707718976887310499876) (lf 7315726417) (lf 7315726417))))) (node (node (node (node (lf 1335429) (lf 7852564533) (lf 6936768498711723900970) (lf 1335429)) (node (lf 105014032031887) (lf 878301994975412276) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015642742935) (lf 7600878300367170224158) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573325) (lf 81373255860236) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 110512261111943) (lf 3211529) (lf 9003074060844199149628) (lf 110512261111943)) (node (lf 57727649128457) (lf 7822104113566684741648) (lf 57727649128457) (lf 57727649128457)) (node (lf 33539064438813) (lf 7822230229749414133804) (lf 33539064438813) (lf 33539064438813)) (node (lf 794713) (lf 8707908114877520871436) (lf 794713) (lf 794713))) (node (node (lf 113809185431691) (lf 3473729) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915728511117) (lf 918817891967795224) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336097181701) (lf 123157516910646) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 9002857866071852417044) (lf 843877) (lf 843877))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439284441139) (lf 918826688060915740) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928820162629) (lf 14966718512) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 129755526299716) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 4630585349) (lf 16577880247) (lf 8560145027595900534826) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 954863182198259747) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532533) (lf 8265096195010743402526) (lf 532533) (lf 532533)) (node (lf 679955) (lf 127552744914956) (lf 679955) (lf 679955))) (node (node (lf 7379454317793767399556) (lf 3424537) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915941000) (lf 9371657637358869921808) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592315) (lf 116559775957036) (lf 4362592315) (lf 4362592315)) (node (lf 1007699) (lf 7010501416418004992014) (lf 1007699) (lf 1007699))) (node (node (lf 26939175854089) (lf 3457357) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485355) (lf 8264898033328603856920) (lf 7449485355) (lf 7449485355)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 96768163708966) (lf 1990851) (lf 1990851))) (node (node (lf 2080563207) (lf 878304192119652376) (lf 2080563207) (lf 2080563207)) (node (lf 8929061900174174208146) (lf 864791188308672540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130305886822541) (lf 1004406082002976804) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 13221798021) (lf 16846250171) (lf 7674692308155511570480) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 13087752250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576115755) (lf 7379517376979811090472) (lf 34638576115755) (lf 34638576115755)) (node (lf 9002984002601856041108) (lf 6567806579146423091212) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 42333143932939) (lf 3309861) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131661) (lf 98965710602256) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823216672799) (lf 9371810779537410097204) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 8560226076996030562318) (lf 2056395) (lf 2056395))) (node (node (lf 114910844559503) (lf 3473751) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567661961254) (lf 7822239225953552613400) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 99135754527527676485877828) (lf 139651399532616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 130853293113386) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122774184073) (lf 112163272884252) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 13825064988) (lf 3557072917) (lf 3557072917)) (node (lf 131405666967695) (lf 6124949611188743929864) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 8781442902787499622436) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1122313) (lf 2080992) (lf 9003074054247129382960) (lf 1122313)) (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 138001528610995) (lf 7822320299542938452008) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 6936777489418304241676) (lf 1728711) (lf 1728711))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 7822320286348798918672) (lf 59926403915789) (lf 59926403915789)) (node (lf 4362592317) (lf 8264979114614571089974) (lf 4362592317) (lf 4362592317)) (node (lf 778319) (lf 6567779561946705330196) (lf 778319) (lf 778319))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 123155503644696) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560226109437932765320) (lf 950349690724188172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927))) (node (node (lf 12550627467) (lf 13087522846) (lf 12550627467) (lf 12550627467)) (node (lf 134702322458773) (lf 92369580261406) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465225) (lf 6125057697579801018376) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 9002947946860493013028) (lf 1657385143260479568) (lf 1657385143260479568))))) (node (node (node (node (lf 1335431) (lf 134705544077493) (lf 8560081977201117233194) (lf 1335431)) (node (lf 999903581552427150) (lf 954862087988478004) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1107989974220161174) (lf 9371765731446508404766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709085573265) (lf 6936642381429482881036) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 92919001325701) (lf 3375377) (lf 8707800055974254477374) (lf 92919001325701)) (node (lf 128104447402149) (lf 774698303697944592) (lf 128104447402149) (lf 128104447402149)) (node (lf 33538661785629) (lf 7379535393577343860780) (lf 33538661785629) (lf 33538661785629)) (node (lf 729113) (lf 90169483231246) (lf 729113) (lf 729113))) (node (node (lf 113810124955787) (lf 3178821) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884133) (lf 6346391613663047041048) (lf 130304812884133) (lf 130304812884133)) (node (lf 117111747322053) (lf 105565599039546) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 837764092583575580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344827939109294114947084) (lf 14161526846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 129756331606096) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 2483200005) (lf 1144050111280365750) (lf 8560172049193664806954) (lf 2483200005)) (node (lf 99517413531813) (lf 12214255651) (lf 99517413531813) (lf 99517413531813)) (node (lf 532521) (lf 9371954882630858309662) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 6125057699778824273932) (lf 1728659) (lf 1728659))) (node (node (lf 9597722763) (lf 3440925) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 7527028265980833103888) (lf 102815948431499) (lf 102815948431499)) (node (lf 35738356211743) (lf 6863008549512073887796) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 6494001589552452780046) (lf 1007643) (lf 1007643))) (node (node (lf 44531361882121) (lf 3440975) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600049) (lf 94568200896536) (lf 7449600049) (lf 7449600049)) (node (lf 13893181639) (lf 9371954901322555981888) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 3557187621) (lf 1008906378532012060) (lf 3557187621) (lf 3557187621)) (node (lf 8707800064226900869260) (lf 950362887279837232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833036972) (lf 7010528450110397169700) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2617319431) (lf 14093884496544902398014) (lf 9002857881465015205936) (lf 2617319431)) (node (lf 100616656707719) (lf 12886237248) (lf 100616656707719) (lf 100616656707719)) (node (lf 94905178124558541550600218) (lf 100066832859176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729111) (lf 7674611223571009454092) (lf 729111) (lf 729111))) (node (node (lf 42334217707533) (lf 3260711) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 7527091316375616405520) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200686117051) (lf 112162266251316) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 93468420816916) (lf 1810525) (lf 1810525))) (node (node (lf 114910844559497) (lf 3375457) (lf 114910844559497) (lf 114910844559497)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (node (lf 99135754527527676485861384) (lf 123158993305676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 104465416306736) (lf 16443547845) (lf 16443547845))) (node (node (lf 118757524684948) (lf 1335324) (lf 118757524684948) (lf 118757524684948)) (node (lf 64325524299813) (lf 1144030862041055260) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532684431) (lf 90169080578056) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407344877774) (lf 9002812838871671652388) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 40134926082057) (lf 1835200) (lf 8781505960878864318514) (lf 40134926082057)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 138001260109995) (lf 7600977385056530694184) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 7010609501709550452748) (lf 2023647) (lf 2023647))) (node (node (lf 1171471) (lf 3277113) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 8265060158517142978576) (lf 103915728511147) (lf 103915728511147)) (node (lf 106115691421873) (lf 7822320307239519846454) (lf 106115691421873) (lf 106115691421873)) (node (lf 1827023) (lf 6494019607249497178132) (lf 1827023) (lf 1827023))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 4362477585) (lf 810734797835190300) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 1004399483322499084) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 127555966140476) (lf 860261) (lf 860261))) (node (node (lf 10478164980977407000588) (lf 878301994170105896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1098977826827436180) (lf 94568603549726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5436465169) (lf 8560027915313891016712) (lf 5436465169) (lf 5436465169)) (node (lf 1657385142991847472) (lf 9003074047650059616292) (lf 1657385142991847472) (lf 1657385142991847472))))) (node (node (node (node (lf 1597579) (lf 1103514964915290292) (lf 8707664936990316838954) (lf 1597579)) (node (lf 352291) (lf 12080021539) (lf 352291) (lf 352291)) (node (lf 4362526773) (lf 7527136360068471586846) (lf 4362526773) (lf 4362526773)) (node (lf 123709085524113) (lf 91268860657676) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110511187435657) (lf 3490065) (lf 8560226106682844512324) (lf 110511187435657)) (node (lf 97318121808009) (lf 927820693310242832) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557187757) (lf 9371783753541599313964) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272265) (lf 103363622961166) (lf 15101272265) (lf 15101272265))) (node (node (lf 927820697673220230) (lf 3293509) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707709976289488486564) (lf 9371657641756916432920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 104464611000356) (lf 1876131) (lf 1876131))) (node (node (lf 954862087250813074) (lf 878301992559493136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816485367955) (lf 864790088797028380) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510062301381) (lf 15839420524) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 130857453863016) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 10000343173) (lf 2056315) (lf 8781695107665167712298) (lf 10000343173)) (node (lf 125906229469349) (lf 1144014369366499382) (lf 125906229469349) (lf 125906229469349)) (node (lf 1531963) (lf 6862999535715749363752) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 6936714439023520940044) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10403045515) (lf 3408159) (lf 10403045515) (lf 10403045515)) (node (lf 837764100167843978) (lf 92368640737296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 4228341815) (lf 7822239241346715402292) (lf 4228341815) (lf 4228341815)) (node (lf 1810635) (lf 6936741461720796839950) (lf 1810635) (lf 1810635))) (node (node (lf 10035389090457605750796) (lf 3375445) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449436199) (lf 8264952076524132401176) (lf 7449436199) (lf 7449436199)) (node (lf 13893165191) (lf 112163608428616) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 96768432144426) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671546503) (lf 13087473688) (lf 10671546503) (lf 10671546503)) (node (lf 33538661834773) (lf 12482723868) (lf 33538661834773) (lf 33538661834773)) (node (lf 1695823) (lf 1098994319367241776) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 8781415881189735350308) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 11208302727) (lf 17114816759) (lf 8781505959779352690736) (lf 11208302727)) (node (lf 819747502366670982) (lf 13423370312) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105016045559963) (lf 7822257249148155150376) (lf 105016045559963) (lf 105016045559963)) (node (lf 581655) (lf 6567833600744187363340) (lf 581655) (lf 581655))) (node (node (lf 112709673787531) (lf 3375405) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350181) (lf 9371765723749927010320) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309471) (lf 8265096207105371308084) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 104463537258516) (lf 6241820749) (lf 6241820749))) (node (node (lf 936845489248256140) (lf 3490145) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 401453) (lf 109961363914776) (lf 401453) (lf 401453)) (node (lf 128107132035269) (lf 123159127523406) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 129754184122416) (lf 1892455) (lf 1892455))) (node (node (lf 1269787) (lf 878300893987373086) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 6715371534432717832222) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092566125265038) (lf 103363220307976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976913) (lf 8707709969688055742500) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 79791760605869319544422404) (lf 3260675) (lf 8707746011679214305340) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 17047249022) (lf 3288670245) (lf 3288670245)) (node (lf 9224227824150619963546) (lf 113260972589096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023575) (lf 8707709956493916209164) (lf 2023575) (lf 2023575))) (node (node (lf 43432789811215) (lf 3506491) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 9371900831738748370960) (lf 95119232770189) (lf 95119232770189)) (node (lf 106115624304816) (lf 112162400469046) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 6567833605142233874452) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751733905) (lf 927828389891653660) (lf 106114751733905) (lf 106114751733905)) (node (lf 13758980235) (lf 1071972719321268238) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 107764890763326) (lf 7047028777) (lf 7047028777))) (node (node (lf 10478164998020038557708) (lf 1008898686447255592) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 3691405351) (lf 7527082316872943042590) (lf 3691405351) (lf 3691405351)) (node (lf 6510223437) (lf 8560036922513145774088) (lf 6510223437) (lf 6510223437)) (node (lf 16846332147) (lf 7010555472807673069606) (lf 16846332147) (lf 16846332147)))))) (node (node (node (node (node (lf 1106053) (lf 2007157) (lf 8707908129171172032550) (lf 1106053)) (node (lf 10551960982613777367054) (lf 918841537910636588) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015642841239) (lf 9371756724247253647390) (lf 105015642841239) (lf 105015642841239)) (node (lf 5436416017) (lf 8707908112678497615880) (lf 5436416017) (lf 5436416017))) (node (node (lf 110510650499207) (lf 3514795) (lf 8707908141265799938108) (lf 110510650499207)) (node (lf 57727112224777) (lf 6715299469142098378768) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222026781) (lf 123156577386536) (lf 35738222026781) (lf 35738222026781)) (node (lf 729173) (lf 8707745985290935238668) (lf 729173) (lf 729173))) (node (node (lf 43432789794823) (lf 3375425) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915728511141) (lf 810731499300290584) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 8707664924895688933396) (lf 15101305041) (lf 15101305041))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105564995911824) (lf 837761893560287260) (lf 105564995911824) (lf 105564995911824)) (node (lf 44535388921925) (lf 14161330214) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 134153170223166) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 872488965) (lf 974903) (lf 8781496949281563050026) (lf 872488965)) (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 3691323417) (lf 112160789856286) (lf 3691323417) (lf 3691323417)) (node (lf 1008921229187940496) (lf 104463000387596) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 7379454313395251101828) (lf 3293461) (lf 8781713156148537688168) (lf 7379454313395251101828)) (node (lf 1044931881915957412) (lf 6715326490739862650896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 103916332548268) (lf 9371864818334892130348) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007709) (lf 130851414065166) (lf 1007709) (lf 1007709))) (node (node (lf 9346855575561) (lf 3457353) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288686631) (lf 7379454317788934766616) (lf 3288686631) (lf 3288686631)) (node (lf 7822338331541218279556) (lf 9371954898024021098554) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 130852890460196) (lf 1990891) (lf 1990891))) (node (node (lf 1677910023) (lf 878294296514854936) (lf 1677910023) (lf 1677910023)) (node (lf 6863008549520194945170) (lf 1008905279020367900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323533) (lf 950356289404665892) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 6494001601647080685604) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 13221601413) (lf 17114816747) (lf 8707664940288851722288) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 12482723875) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 33539064487963) (lf 9371756729744811786280) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002018649834406084) (lf 7674593209172499939340) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 6715425569931664982032) (lf 1417261) (lf 1417261)) (node (lf 69823216705567) (lf 102266661453876) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 8707709957593427836942) (lf 1728715) (lf 1728715))) (node (node (lf 114908697059469) (lf 3359063) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449600039) (lf 7379517368183718068248) (lf 7449600039) (lf 7449600039)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 114360618450986) (lf 15906709733) (lf 15906709733))) (node (node (lf 1677910025) (lf 98966985670684) (lf 1677910025) (lf 1677910025)) (node (lf 4094074917) (lf 13422362652) (lf 4094074917) (lf 4094074917)) (node (lf 100949364644899552838074382) (lf 1044951125986181200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1040495) (lf 7674638258362913259556) (lf 1040495) (lf 1040495)))) (node (node (node (lf 11208417415) (lf 17114718399) (lf 8707908134668730171440) (lf 11208417415)) (node (lf 1384489) (lf 1008919579315667022) (lf 1384489) (lf 1384489)) (node (lf 138001394393259) (lf 105564391079976) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777863) (lf 8707655913298387664908) (lf 1777863) (lf 1777863))) (node (node (lf 112711552835717) (lf 3195187) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 105562780467216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1144019871287689398) (lf 139650057355316) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832804045) (lf 134150351650836) (lf 14832804045) (lf 14832804045))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532529) (lf 8265096191712208519192) (lf 532529) (lf 532529)) (node (lf 128107668906121) (lf 139653010145376) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 114361155321906) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671579275) (lf 10603487262) (lf 10671579275) (lf 10671579275)) (node (lf 103915996881045) (lf 7600815249972386922526) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465229) (lf 129751499767816) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 7674728330355460833316) (lf 7315726385) (lf 7315726385))))) (node (node (node (node (lf 1597573) (lf 7852433461) (lf 7010555475006696325162) (lf 1597573)) (node (lf 999886538786652302) (lf 837768497676632116) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 135802505322663) (lf 7822239229252087496734) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858316945) (lf 6272559594774731063308) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 84122371432581) (lf 3293449) (lf 7674728344649111994430) (lf 84122371432581)) (node (lf 7046766601) (lf 83572547584016) (lf 7046766601) (lf 7046766601)) (node (lf 35738221977645) (lf 98967589650476) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510288921) (lf 9003056020057410568204) (lf 6510288921) (lf 6510288921))) (node (node (lf 87420906365063) (lf 3506497) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 954846689523630104) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 9002947938064399990804) (lf 942183) (lf 942183))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 92484965266054652776169490) (lf 1008898681950502940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928551661581) (lf 14966734898) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 130855037943876) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1409392645) (lf 17114783975) (lf 8707718980185845383210) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 954863182198366262) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 3557105689) (lf 116558836432926) (lf 3557105689) (lf 3557105689)) (node (lf 1745107) (lf 129751768203276) (lf 1745107) (lf 1745107))) (node (node (lf 1006739467) (lf 3522841) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 6641584550441164013584) (lf 1400875) (lf 1400875)) (node (lf 35738356244511) (lf 9371900847131911159852) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 8560027918612425900046) (lf 679963) (lf 679963))) (node (node (lf 44531361898505) (lf 3490125) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288653839) (lf 92369177608216) (lf 3288653839) (lf 3288653839)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 103365233573926) (lf 1990819) (lf 1990819))) (node (node (lf 3691241495) (lf 878307490654584856) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 918834384642424860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306960629901) (lf 1071972720931880998) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 6494019616045590200356) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 7231862348606289805445) (lf 1144052310303654074) (lf 8560136023695180660784) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 94902964506261946789871642) (lf 7527091329569755938856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9003002017000365523092) (lf 6936741460621285212172) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 15944059559941) (lf 3326245) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416811) (lf 9371756716550672252944) (lf 59926672416811) (lf 59926672416811)) (node (lf 8523341855) (lf 7822320306140008218676) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 8781587005880947834894) (lf 1663131) (lf 1663131))) (node (node (lf 97316510998665) (lf 3359067) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142328842870677880846) (lf 8264961083723387158552) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 99135164195684672269221896) (lf 8265069198701746569292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 134151828045866) (lf 16443613413) (lf 16443613413))) (node (node (lf 119307280490633) (lf 113262784528412) (lf 119307280490633) (lf 119307280490633)) (node (lf 7852171301) (lf 1144027563506122780) (lf 7852171301) (lf 7852171301)) (node (lf 131405532717255) (lf 8559919828922833928200) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 9002803831672416895012) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 22541666230281) (lf 2080960) (lf 9003083061446384140336) (lf 22541666230281)) (node (lf 57727112241189) (lf 14228414548) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911211163) (lf 8265042157312772997160) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 7674647252368028483596) (lf 2023635) (lf 2023635))) (node (node (lf 918828891648401546) (lf 3506487) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59927477723149) (lf 8265042144118633463824) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362592305) (lf 102266795671606) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 6936714443421567451156) (lf 1040479) (lf 1040479))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 3288702993) (lf 9371954879332323426328) (lf 3288702993) (lf 3288702993)) (node (lf 8560262138234951729288) (lf 1004392886252634124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 104466221613116) (lf 15503777959) (lf 15503777959))) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 846776247694688404) (lf 9371702681051725103134) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 44535523123217) (lf 6493992579054663139336) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260479536) (lf 8707908128071660404772) (lf 1657385143260479536) (lf 1657385143260479536))))) (node (node (node (node (lf 1597575) (lf 134706416615636) (lf 8707655929791062081578) (lf 1597575)) (node (lf 8191210140077751713934) (lf 954862082686738484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1107986125593821334) (lf 7822257243650597011486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709085556937) (lf 8707529812508821061644) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110511187370117) (lf 3408145) (lf 8707908142365311565886) (lf 110511187370117)) (node (lf 97318121824393) (lf 810727101253779472) (lf 97318121824393) (lf 97318121824393)) (node (lf 95507501207548606221221916) (lf 7527109346167288709164) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101272277) (lf 91268994875406) (lf 15101272277) (lf 15101272277))) (node (node (lf 113810124955783) (lf 3195205) (lf 113810124955783) (lf 113810124955783)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 125907840344261) (lf 7822320309438543102010) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 96768029491236) (lf 1925349) (lf 1925349))) (node (node (lf 117110136283269) (lf 878294295977984016) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816619602099) (lf 11543085084) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306155323595) (lf 14161576004) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 130855843250256) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630683653) (lf 974965) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 95119098552453) (lf 12214362166) (lf 95119098552453) (lf 95119098552453)) (node (lf 532505) (lf 139648580960286) (lf 532505) (lf 532505)) (node (lf 1744981) (lf 6272631652368769122316) (lf 1744981) (lf 1744981))) (node (node (lf 10403029131) (lf 3473693) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 7600815242275805528080) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362592287) (lf 7084369478396991160372) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608356753915930) (lf 7010510423617259749390) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44533509398537) (lf 3457359) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449485327) (lf 7084360455804573614104) (lf 7449485327) (lf 7449485327)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 129753513033766) (lf 7047258181) (lf 7047258181))) (node (node (lf 12282175639) (lf 10200834072) (lf 12282175639) (lf 12282175639)) (node (lf 3557187605) (lf 12214255644) (lf 3557187605) (lf 3557187605)) (node (lf 8707854109071898132620) (lf 1004406082808283184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 7674611236765148987428) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2617368583) (lf 14093884496544365527102) (lf 7674701315354766327856) (lf 2617368583)) (node (lf 127005875314855) (lf 12885450816) (lf 127005875314855) (lf 127005875314855)) (node (lf 94905178115550791936065562) (lf 9371765736944066543656) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 680007) (lf 8560054939110678544396) (lf 680007) (lf 680007))) (node (node (lf 42334217805837) (lf 3309863) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 7822239221555506102288) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691372703) (lf 7822347327737772490804) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 96766955749396) (lf 6510321749) (lf 6510321749))) (node (node (lf 792713258540826760) (lf 3408225) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703017) (lf 7822284261949826400280) (lf 3288703017) (lf 3288703017)) (node (lf 110514274869385) (lf 139651667968076) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 107763951239216) (lf 16443547813) (lf 16443547813))) (node (node (lf 972861642219094152) (lf 1597468) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987297813) (lf 15033171996) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017663182) (lf 7010609514903689986084) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 79790579942186610048679940) (lf 3162371) (lf 9003074055346641010738) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 1144037461594194016) (lf 2751782921) (lf 2751782921)) (node (lf 7010609527555859234970) (lf 112161460944936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826967) (lf 7231970430594467725324) (lf 1826967) (lf 1826967))) (node (node (lf 1140973579) (lf 3309881) (lf 1140973579) (lf 1140973579)) (node (lf 97318390292621) (lf 112159850332176) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953575613) (lf 109963377180726) (lf 12953575613) (lf 12953575613)) (node (lf 2089183) (lf 8560054943508725055508) (lf 2089183) (lf 2089183))) (node (node (lf 29139004465171) (lf 3375481) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766697) (lf 837756396002066460) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302231115) (lf 950362884863918092) (lf 5302231115) (lf 5302231115)) (node (lf 860233) (lf 129754989428796) (lf 860233) (lf 860233))) (node (node (lf 10478164998020038606868) (lf 878304193193394216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1098981675319459988) (lf 9371720695450234617886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53331750395977) (lf 8707601867903835865096) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657384043480219696) (lf 6494019617145101828134) (lf 1657384043480219696) (lf 1657384043480219696))))) (node (node (node (node (lf 1335443) (lf 1103514964915290292) (lf 7010609518202224869418) (lf 1335443)) (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 3691421721) (lf 7822284265248361283614) (lf 3691421721) (lf 3691421721)) (node (lf 1008921229322191048) (lf 93467883945996) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 110512261177481) (lf 3522833) (lf 8707800059272789360708) (lf 110512261177481)) (node (lf 128104984289445) (lf 9663905808) (lf 128104984289445) (lf 128104984289445)) (node (lf 103916399665325) (lf 105564659515436) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272217) (lf 104463134605326) (lf 15101272217) (lf 15101272217))) (node (node (lf 927828394321764490) (lf 3342661) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707655931444491223180) (lf 6641584554839210524696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 107763145932836) (lf 1925351) (lf 1925351))) (node (node (lf 954862087049461892) (lf 900827137522073616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213615283) (lf 900818886352863260) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323589) (lf 15973638254) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 134155988795496) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 11074084997) (lf 8523833403) (lf 9003056036550084984874) (lf 11074084997)) (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638710399027) (lf 7379508369780556333096) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 7674584201973245181964) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 11476787339) (lf 3440927) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204834) (lf 9371702673355143708688) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 34638576148511) (lf 8264961099116549947444) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 8707628892800135020558) (lf 2056413) (lf 2056413))) (node (node (lf 10035389090457605750792) (lf 3391829) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228210703) (lf 98966247473176) (lf 4228210703) (lf 4228210703)) (node (lf 8486430125394151096454) (lf 8265069196502723313736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 97867943788586) (lf 7315693605) (lf 7315693605))) (node (node (lf 12282224791) (lf 1144021517937393688) (lf 12282224791) (lf 12282224791)) (node (lf 64325524299827) (lf 1144016568389681180) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465414) (lf 950373883201585212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909419) (lf 9002776810074652622884) (lf 909419) (lf 909419)))) (node (node (node (lf 13355786375) (lf 17114816751) (lf 9002866888664269963312) (lf 13355786375)) (node (lf 1035927981128999074) (lf 1144024269602144328) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 138001528627387) (lf 8264979106917989695528) (lf 138001528627387) (lf 138001528627387)) (node (lf 974871) (lf 6936768482219049484300) (lf 974871) (lf 974871))) (node (node (lf 112711552835723) (lf 3506477) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 7527109330774125920272) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551866551) (lf 116560312827956) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820701) (lf 107762072190996) (lf 6241820701) (lf 6241820701))) (node (node (lf 936845489248256136) (lf 3514795) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477609) (lf 7600977376260437671960) (lf 4362477609) (lf 4362477609)) (node (lf 114912455598217) (lf 139651802185806) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 130853695766576) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080612379) (lf 819744752982736926) (lf 2080612379) (lf 2080612379)) (node (lf 134702859460787) (lf 6862945487022662680606) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092016033906830) (lf 104462731952136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976881) (lf 8781496945983028166692) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 8560226102284798001212) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 684626310076760080) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224218816401005428890) (lf 9371873823335123632168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002143725928598) (lf 9002857861673805905932) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 5301739535) (lf 3178813) (lf 5301739535) (lf 5301739535)) (node (lf 130303739125925) (lf 123154966773776) (lf 130303739125925) (lf 130303739125925)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 6936768486617095995412) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446778294416) (lf 954849988058529820) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15772278987) (lf 14161182740) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 114361960628286) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1302559) (lf 1302559)) (node (lf 4228309031) (lf 7600869293167915466782) (lf 4228309031) (lf 4228309031)) (node (lf 53331750395921) (lf 8560054936911655288840) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515)))))))
set_option maxRecDepth 524288 in
private def p39625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486e37c84d72432016410a52198df2135c8ed919b03ca008a90bc68b0c0a1bfa90ac6750cfa484e26990baa38f1b6c8e352118f8e1fd28b5c62f22d5483e8e381a512c2080c462c913118948367bd83cf1e35482e372861b0e1523b64be88ec915b25f445651a5a34a26228eec6eb03c61bfc4aa898b034a130c8ee51dfa3be22ea904c5cd0fa9481e42388450e61481602181992407006407852018c66211440251d59186475427951ff8dee21242708868a3fb044c2ec51fb8c5e1b9c32551f98c5e192a323c5150c8d47de2bc85b2a3eb3d7c79e833d1e59243e48791ab040947ce3a387b089e313c47aa51f18c5e191a4aec95f12b947be0b683a6a3db078424381f6a3d707dc455c8b3115546860ef81a52342080a056c1bd0a7219fa055c0ab000e02b28f4c6f101f6081a8f3c7bb0fe947960be91b18c5246c28f1c39708ed47861cb847aa3671bbc8d951df931625528eec8bb0405476e37c84d723b306fc10851b38e0225544c588bb131246ca8ebc1e70216083a8eac95f121d474e4aa91d1931626228e7c3970829473609381f4a37706148dd51cb8dde20a42668854a39313740df90baa38f1a3c38051c58f8e215a8e1c6f1035e0e3425f845311f6261c45e8202a38314d42b851bf8de212bc0f18202a37b255c85b493f8aaa248e49f8987124525064be8940a3771b7c8dcc6290d0618fc87490b6a36f261c4c651b5927e261c45551b38406197c42a51b18c7e25044be88b503ed46be0db81d4a35b0e5c25451ab92be230a8d4d0df03ed22ce4c388b2a34f01b409f498192ba257c4c051a59316241a8d1c1b7106210528d0c1f7233f22ec4c588b0a33b06cc85d47b98de61ee28cdc1e7042108c601c8230a3331b9c28a8648a32f16048685195817244528c9c76f0eda19fa8c8c79d0fa5455e111876f22ad463e393872b02e20eb28c6c04301e1462e3aa8645104146263a38784a30f1d243c25185828a03a28a8c76722a1460e3b587d281e7030c36940ef81de0024079511f8ed61e7488f8264a3031e5c15f517f8e8e1d9c14c8784a2fb06cc20384e4a2df089c8b7517b8eaa20628bcc8390fe945de3c88322a2eb1d9c14c913ca2e70464030867ea2e3232c24c890192ce24028b7c16d07ca44728b6c8c9130a23ca8b5c6e30c9545a605f82c0a2cf13fc2c78512923b254c48e51658e8e25922cdc59b0b5e1b4a8b1c0430331458629c8022a2bf1c8438c8784a2bb13fc31c8510a2b71a6433f5159809619140cf515780d2098a3cdc04b0f3545563c887b0a2a707b40f58022a2a3018c132514f82da06628a6c7270fa521de43b8004a29707ac23d514984360ff41c851478ea61ec28a2c79f0da5450e27f87410c72144a472c22100920f9c12645998b52166436948af93062392444c889115d25ce4418972a283019433f452d8a0214b2891c0690cfd21fe891849890f305943fc821f122a246c43c887f11ca22941c9842b030d44fe11080450626091289ec06304c144ee12e825f00221c7c16248d19306234289cc221009a1d6412549658ec21e12442c713110a259289bc50300ca17543b4853ea26b1ebc899c7930f2a1b4a898c7910fa544be398802304b61cc40118833225b070420c512b84421d5c3ff824d00160eaa894c7ff1031448614882212252092438a8717224144a6003800904c21c7c16051278ece1e12892c7970581448e46c88fe91cf140402687590a51229e280804d0eb214aa441c883114d23664c188d891a7234c4c288e6a243098488fc011058116ee33584188b6b16ec35e85b4923325d448c511d8ffe0eb288dc221009a1d6412451198f4203141615117817e44563ce82c08f731b8c34b870a86330c643dac7b50e2e1ee2889c8952223262c45d510f8ec21e0a886c74b0f05048636785b2823f047c008812095e71ffc1f1881c95d72bac30385f915e52bae8868af30bce2baa886c6010bea34e2885c435084a10dc5905109885210e45a24af395e617b4574510785560a943a68782a20b031436951038ffe44063a48816a1ff02fc3cb82c497c71ddc3bc8be2924f25bc493478b8de61a7430e870a8f131e2c38a8788a1fb1bcc31786970cfd43ee13a82691be943e6379860d0af21762869c6f521a543de05c82f701d143d63ce87d4a1e71e7c160447f88fe43c6426884b0e6143be86182170ae7079c011456d8ae6199c2b6479b8a0219143aa852c8f331e6c3cc86d2a1db1a840eb50eb8d420762874c95721cf261c49f50e58dbe18f40fa90e3928225f445a50e18db607d437f90df9166261c4ab50dd8aee164a49cc6f70cfe21743694887910e24e286ac86721a9436e3b087d2a1b306540eb50d78dea14d42bc860b0bb14356379861121a714d42ee50d18a6a1bcc30885d8a19f212440183aca19b37e413c8e008fb31e7416247d78fb21c7c3eb50cb8de2078c41f820521932154863c8c312be264a862c1e10916114a0edc7a10da507460ed866b03a111e623280c3058511de23c86d108ed430e0dc81e5042d43063e6811ca17f1d243c150bd86ea1804069813c896b1bc40ef84b4a17707a410844b5896a42ca85cc7e10fba421a85bc6eb0d061b5c38050b5842207940cc50b3835e080a858c6eb0c121a3c38240bb816e02ec36950af8e561c5c024824ca15b05b41d550ab843208c2854c04301d5) (ReplayFast.packedGroup 6 0x4422139c27321f51c1634d90d8840b1bc410243938dd61c1210fc21f07250e4610f8390872b087c1ca438f843e0e3a159c21d0565143e27f850e8a2313fc288451389fe144a117c219045d170637685c08c7f18a431f463b8c5218ea381c6eb0e052156377885484131bc410442018de20802103c6f1040d215e377885690a71bbc429485b8dde216a2e3c6ed0b8d171637685c48b7f1bb42df45c38dda170a119c219046508b610c822c91d7244c475489d92be227243dc97510f5245e4c2891691932614464492d92de24b244dc96f113522864be88a0929325f44bd492b930e25220b3c98702cd247e4c3892a8d6f262c35b48f9931623e2470c98b11c12416482891e911f254c44748f592ce23d2452c967114921de4c188768e27258c38946b7929e1ada4a4c9510d6d19864a686609143252c330487d929219820b3c8a102cd001643e800490f721ec00252fd904a496e41f81e324b5094e3af821b8436094a37ec6eb0df94bee3a48818a5f306bc101c6f104051bfe37586fea5ef00641d646478d321b9c32352f58366084242cc6ef10b1482e379920aa3371be48cd51ef844e47ba8a1c037228545461119150a2d308948b4513d844644f28cac225232943fe11290fe95e71d5c579511d844e4472895c3e322554bce3b590f4a1e7089487950cf844e433a3ecc2250fb10936110824c8497088412545258a021492295c5010a552016319880488f3089423c41738c6a05ca123c221048d09261108248848b088412242638446098a132c22304c90af611282bc8e171bcc38542618446098212fc22304bd0976111825c8c9f18bc32746498c5e1922326c62f0c99160e28285828a4f140429352f1816e42a2294c5010a51176637a85d88a7f140c29f42c5844a0b1215fc225057d0b0e11282c28583089416045db8dea176a2ebc6f50bad177637a85dc8bbf1bd42ef48698dee21a21d6c22707590ebe11383ae8757089c1d543a7844e0e9a1d4c227075142b611390ac842b1be410a420f8df2083a85dc6f92175084637c821084271be410952cf8d3a4b3a934c4dd24d148064159200a2eb088c8ba5119844a4462890c2f32241430e37c90c2a5df06c40e952a98bf64aa2976c0410b65085e37c8216a5d714dc33f52e984021acc2e052e78a6a184c2b852e58af216da971d1d700454b8601d80a2a5bf138c35c52dd8dea14d433f52dba47e22f296cc1d503b2063492151d78df2475a96bc575019216da6dec6391b794b3e37992cea5ab0dcc3fa492f92be24ba491c9230a99471e37591c6a5a710e461c410b8216043c01152d18d3e21d2967c6e50c2e1c2a45dc98b117648ca380c6eb0e014b360ef9232a59715e4964c6e50c1a16c2963c19524ad4b1637881a504054b0e36f817d23d94b062f592a0a57f180c3fa521d8442487295ec4ad09e54aee0ba81d4a573183c2d8492592fa249295bc96123da22e648988b89313262c377898910a94ad64aa898b13124ace41f92b2a3631b7c34291b0a56713148e2c6ef238946de41f86ef098220a442a48fb90524ac493391b711f546ce36d883f03c2131c8d986550ca64322958c83f098248b2957c0d31c554ab60f28572a5571a3441f84c7236547f637c85350c2647f2954c77d00e614242aa5267907e1bbc93352a781c6008a31ec6290c794a9606981f8a54722cc48452a18a62154a94fc93111294a762188c38a53717843dc52618dc2498294cc6df23614a5e0c291b0a52b06140fb4881800a254c44052938db6077c907c6f1241d4a4623b928f83da44561129114a51b120c945c17503ed42ce37884cd21654a2631481750c7d48ce3789232a50f19ec0e952859166225a941c141113f244c44f528180ca0472498c98b126149fe01d80e8a4fb1bbc412927ca24b0894892527d8f8e1fd442c91d112d149ee35a86a703ed49e63148687030a203c36f863e8c8f18bc323527781a617a409e51998c5e46624b6c96f12d949d62148c38a22f20c488b91fea33b138437b919ca4e706cc37c820f03b207540859272a19b3ffc14790cca4e7062c92152718df24672471c96f11c549be0be81f68c9718bc325490f8de20d9407d890f09e5445e42484df03d2445c934526d907e496e26390c98dde4322461c6eb099e03ec92d82071316230c4aa895f0e02264c3538854a4d7065c0c78022a4d31be40df81e9042d499e2628854a4cb0784245817b03ed498e33d86790829498606981f4a4bf15e4369525d8d9e16e292dc8bb1312080c35a88548827061436f880f23611046208867d08254966910883aa19343241015257836e495634d81d4a4a71afc360847aa3931be48e452518b9a047a8d2d1a509e5493e1cb84df2345493604781d0a49706dc8ecc69f03a91ae636086b923b1492626f91cea48f02748755245a1ce25e2921c08f0106008a920c1d903aa00f490d523f930e23ea91ec531128f262c4a38660a47720ac4178730a3971ad48e549119226244291cc991126f25bc49b523583be1bc491a523783be1bc434692358db61c044aa898b117648ce26490b2a463034c717522f8d1a1b6c3805117a22e11f2916c38d218948ae37c84e12175192e0ca864aa4531bbc26791c48dfb1a2c30186fca44f18cc36952258ece1e1a911c0bb0045488632d8552a43f01c40e5521d8e9a091a909c6f92425)) (q (ReplayFast.packedGroup 6 0x51f6284863ca8f7203c5665479904a209c6855477904a209c5a9547588f643cc23b547380120b02a38c3bb1e5151be1ea8f1887873d8c1e18f1a860b0c14892546d8d521a9c864546b86ee0c92a34c80f16d1519e3358210826738246e881331d3551963048702a8c71a344c154618db6517e34693e0a8bb0284a2dc1b721d550cea198568a8b3134424d839724a547a60d791e8a4db20940d281df24d947ae8f581caa8af130c85a4989931225528ded0e924f1068645991bc833b0684005819ca8ab17fc0698982a8a71d9c1325451904a4c1e2679306a89f002405251cd81f6258a8dac1a503be1a240be86df236a18fc49e8945222222e48e68200a89b42cc8d58993099a20a4982544b8d0a24b2a24c04501d148461b49210a88f02641565445817e008aa21c08d0045510645d8954a51f0e5c4249411106211dc9478868a28f1e5c8a3543fa1be471aa1ec1df246644444aa91c6a8774dac2e25439915a072aa1bc0b9058150d69ae8954a5c301749705433808214b2a18c5050da550be3ab8816a85b0424100542b8a0e16caa14c6d70dfd509e8ef90b6a84b431c42c542386d203ec09f54218ee61fd28f4c4c923d1507e25f81e312aa444497c541d8f42031416051cf8cd619a426891cea397078c477c4c3040923b647788ed2356263c8e5541b8ea65066022824ca82f1dfc3c08730a82b1c4c48e850ea8271e0428b8568a8230e5ca07c84908f54e6607e93990b85503607e8200a817078c26192c4a813241446754078f9e1f3439854058046500e0f38115041d50063bb8691104a1bbc2bb85310f8a16fc49a893727ae26443568852a167077c85953ff8f6a3dda32cc6910a621bb40ef80fd0b8a24d449d93d7118a196410053fda27607429fdc1df04054fe629f867ea62306bc98853f78c764916922883aa7af2494450855303464f5a9fac1b303a94fce02c811ca7e3444449893efa74208029f6c0bb01d14fae07d8204a7d318e42aa53e78e9242fc9f2c72110314f8e9e593e1a1be1c029efc7fd10314f760da80a6a7b702d407453d9909221a29ebc06d03b14f5629a85d6a7a706dc0ec53d18dce47ec32488070a0e4a5a9e7c6b10b294f364a48925252d4f2e0ef81f6a79315dc35b53c7808e149a9e2c67d03a94f0e36785b6a78314c4917531f8dae1a0c2fb8509263d4efe0888022a6474c8c31f53bd8a561d442db53bb80c6099292cc0730efa49629dcc7a50fed4ede8ef86fea76b026c0e853b382ea01b40e853b1813607629d7c5c5025a1fd29d6c3a310094a1e3339286a3cf03d409691e70bbd4eae2bc85de904314c441053a98eb214b2881c3ef22060fda9d3c67d03b14e9649b895aa74706cc0ec53a18cba17029cfc5e5245d4e7625f81e325f14e6e3e285c50b8619749ccc6b304014e5e02e82a6a72b1f5c7185393916607d29c8c4e30421164e2838592a71f24dc4c88858927f142436e893f0c794e3607e8962a717201c31f5389808e14a29c3c80321594e162df923910a54e0e89d82aca703069407e81cb115a43ba9bfc53101fa4df487751b5a36a18fa9bec9250aa54dee0df883109c610529bcc693100e193c28388390aa94dde36685b8a6eb010405253739062138c434531183c64c429b8c05901494d9e4129366a6df02949b6c01303314dae49b88c0a513201c944536986d21fd29b3c7c510a54d962d880470a554d8e02180e8a6c320b41cd8804a6bf1ac4429535da22247448e5d1cb21654d6e23d8477109a45a29acc82510a54d5e07d84cf040e431c42a53558c5215c42b6852f0a0e21f4873863aa6a707a410b5351807a02929a7c019033122264448994a69b00ec2d9534b8e9242fc9a4c721102d4d1e05f9114a1df22fc49a90eea68b18e441d53438f4a1fca9a0c83f23894cfe3cc85d30b054cf629a85d8a67715f42d953398a6217023b8c771240d4cde0208526a66b1ddc92c533386d204fa998c74f0f614cbe2bd86d2a65b02d407850fb838243ea995c4cf25254ca60d281df04014c9e88889550e014c9636d870103be25548888200a647439c4ab8700925b142431e8591125a250a990c6d7101e4c3298fc63d21ce4c764ab86fe92471b7428489230c794c6e2df87ed110f221c4b853198372008a273c20f03d2139a98bc8a10a8618f298ac7550a514c4e2bc85d690431f242e2481b90421c6440d5311907e12fc864530f8d661702986c6ff21d218fa985c1b902e5112622486b6a61322043895307a58a46ac4c993058f8e2162981c74b0a514c063ed85bea5ff10f425251b5a36a072a896c25522594ba605c80f0a5b3498c2b55297a52e20ea955c7770aa94aa6026875904994a5e32d854ca45f15dc2df521b87c20a5420b5219872e104290bd1f123f2065c29451e5809614a28eec7c7099621628dcc5970da546863e285bea3031d2c29251678a6a15a289dc03d0082192288fc1c100be19fa884c0490c9943ee0dd8022a1df1bb497450e58d364b62870c6df252d43660df9218a19706fc90d50b58de246824c5c6df23c921e61dc8878930f1be487749858c5243924c1c6eb21c125f637c90b492f7078c95549758d0a4aa24b7c68f23b9259e36b91b892c7131c865495f8dd6485a118c7450461254e375922e815b1be40564951844a44ea4a7c2252301253639e91669297089488f4913886a) (q (ReplayFast.packedGroup 6 0xe6420a444990524c420c4c1f10c6e0622223c447089131fe3e38c7eab23098400b8730ab1f0a5c02e958d8ed60982ac5c0550435562637b86f310d950a63d5873090e31bdc3798870a137077c36d81f4a0df1a341c9505f8d0650a2821c58d18d140c637a86f70fad3f863b5913c91db00c41164403835e133447684029c0b0f241e68fe0866b0cd482f901b068241ba6f9cdf3050a0a0c7024fe3898a133c5f94df39fc60a3c6f94335866a426c1969030866b0ca419a9042a91b0734a4650ab805642aaac3c06900c61762ac2c79705f245a2904c7910ed64822ac1c0410559560603d8905112155fe34f920aaafb1f2c42b557b8ffe0eaaa7cc03b028653e2abcc3cd076e3f02abbc3cd076e3f4269cc5fd1a7155d62f385ed1a7534e62f886031a7155ce3c887aeaae3016c0e69540aadf147c2d8556d8ac61d2c020852aaad718fc8719260aad31a2c2f586feaacf05ac05e8022aacb1a2c1c9556380c651b2ab0c6510cba1bfc8ef8202aabf06fc26b8214aabb1a443bb93ccaab717c43e2955b10a6194c32d86ff274a16faaadc991132624dc4ae85bf0ca21bfa9c7c7c5234220a49c755598d36023c0c981d2aaaf397c7e182ed20a1555615f82c501720c928a4c7f92291554e3cb875305fe1ecaaa8c7790eee31baaa7cfa11ebe1f9c7ce554d85fa0114078554b886210842198b20aa9309447ff5547858a0c6aa74c68d1bde0e4a6fcc96d12b537bea74895a9bdb003400d80e8987f1de4636427b8ef22e2a13ac777187d09be137828104ea0a346f6426f84f60a1c1378df884f709ec6f75015a02a408c7ed82c9209d405680a82cb05ba3ee280acfc905a24052aa2cde51e6a09b479155438ef230e2aa0c03d015154fea9f8fd905a639e2a9fc2d705a238faa9ed0211caa0ba47db553b87ee54e60b683aeaa5754e4a958e4f05aa38f2a95c2db2a5554e673e8fdd05a64092a9bd53705ae0ba47dd55379cb20b447215535801200640cd4e75800e004c0cd4c97803a003c0784b9595822e540698c969ca339d4728902f05ae3a0a728c2d905de394273ad079203e0b6c73a55338eee296a91dc015002e48eaa98c7530491299e52d85ed14cd4c36341930caa5f227c4b050e189164382a96c0d302812b7e3ab824695372a6c06b80d115bd2eee70f82d11c352a6e54d80d517752b5606b80d115a954ae1768fb2aa5301141225527a76e0802a92c0bb26c5548e86f81f8a63b22cc98e5521a3521c02a8bc2b12a2d3efe7df8ff5059e3f3a722ce451fea0b9c7e7551f8f3a0afaa8ec0950112008aa8dc2d51dc509ee13d8fa6a87f50fc9325519897a0944798551786ae3ebaa8ac29d048922ee9e588bb11613ec67d89515208e0b247e85515859e0b547e055138032067a7d8d01d20160b847d84fd58176533c0744f09a3e2067a776cf091faa0f447764f09879e0f3478455118d0e104aa87c1130fa954363a98246aa17010c0cf53bb8dc2035c0fd41fd8ed64eea0f9c1f30d5207f2a84c7631069541e4289476a6b707a49ad55058d1a1c02a80c2b12a01540e2e186a50dfd54061ad8f3ca9ff136c08554fd8db217f437f4117822e045401154fb808e53e605a80eaa9ef02e407554f58092193aa79c6c128ce1932a78c049009a1922a77c7230e521f52a76c71d001a1cbc0cc881923f153ae3b087830e2e1f52a36c265105e1dac4345435835e209c34684cd28da50d438054e992da1fcaa73ccd50f52323aa72c8c1126e22fc37880fd0a62228435585c0a7274e4c45e46b18d6216faa6ec6970dc6536c3ff90ad29b94d6e9ad8212a9c71d3c40c54e18d2e1b8ca6cd1f129b247e2a6fc36f1c41537640c87550c91536e8fc91f102da53660258198a9af1afc360847ca84b1334a1290b2a9ab18948cc8622a9a7160401151998d324662197c32f1e71534638f8782a99f010c0238648821752f4085538788fa4e1c23b410b821615cea5e8215042606f42b954cd812202140115483808a520aa65c0b5023953263478700a98f20fc1e154c583d2084aa61d11125995306335867b0add509ea1392f8a97f14f408885d8903b027c2b543d385c23ed21e0c7550add0ef6393881c87770f4c1dd83c1077a3c6a1e9ced91ec60f4c78c54bd83ca06e410853238dae4c8aa5dd4090a1d4c2e0f2930aa973134c10954b7807603aaa5ac5e5296715dc2e154b1875611eaa57c0fb06d204f298cc1eb07554c060de9318a34317e42bb8531234124b62fc8577260224b2a56c6b503f5527629884c9293952ae343869116b552a63e48d5aa94f1a7430e8570a47b1bb491e54a59242154aa51c3691eb552860ef92c4a93f160c369549d821250eea1d820887773b6c1dd8ed2a70314c49c0549b8246185408c5499908e21a2a4bc31b21fe0c92a4ac827104a3442a47d48f292e525480682e91c95525e16482df05ba393aa4ac2d105a6397aa47d48f1f8638e416b8faea91f523c71b82e31f65524e16482e105ba4092a48c2d105aa4142a47c2cd059638f2a46c1690385522e82a8e6b05ae406aa44c049290f1d5c12654858eee49f2a38c68d28e14e060389380a8e31a1c34a8b668ecb1d943b1867ea8df1b5c31f49898bf224fa1dfc3bf28e10f0e4c486fe877f0f0c1df946ea9071d4c18b824ca9031be437b84e8a8e33deca388f6ca8ff342461784cd1ac9) (ReplayFast.packedGroup 6 0x136427e56ab856a5a52b54c75304994efe05c80ec821b04349df56a7856a11f2b52c75704955a8e26784c31a4d5a86219843918855a7e88891e8ad3b1d3c40b569b8a7a177ab4cc82524b55a5e37a853522b55a5612a8022a72f4e5c15645bb8cd216eab2ed5db046a4e5e9cb80a4a077597481d5693898e4d02b48c71504c95a3e0898212ad1b080407a85dead17017405356898eae2062b43c5db0bbe14d431356858e9e55cca4c87aea20b1bdc424910508f95a0e02e8264ad031df42aa567fa3a2499a1dec717077959f611083eeacf7203c31f567985621152b3bc23d07ed532636c94c8a98f131ca635675885a07640ea8cdf2ce701b40ba9646ace344ec0e9525b834a496ab37c7c9296559b600380090231470634e8611238159ae1b8836d18714f3e35393ceacd30eb420d5667906614ec87e5443a82e1a7430885350ad215c40209442accb471435a92c4acc744448e882050d6a4712b30c5770a6258e2763cfcb2922405a75fcccb101e34c2758cec71d620b4475f565f846a0a92b2ec8392081596e28186310cfd59663d487f2acaf036c0708022a5df1a6c0c692eeab5346243a395a8acab0e740b94fbf9f7e595417082c92081595683682d52035594e73586391c2140deb2982e7059a40dab29d06105b640420b9c1b102e55946331867103a94f1633493c4ac9f06d4035561b844e088c20b504b836e586c0ec4effa096415431c8efeabfb0274b0b95fcac9b15c42b5874b0a59592e02c803b014d592635081d48f4f263491f845284f718a436e892a81031ddc13d407f832a4ed2000c07f00020202285c5f90f4e142c2c856478bf21ddc49f5645904a1f14b21c859247252cab20c1b7276158fe1fb83ef0ffe0ebab1ec9e913da008ab1dc1b50116074a99ec613267958e6412883f0f8a4e12b1bc83110560eaab1ac69d0c221c2ab19c215042619ac360870aac63199c38555918c2a1c2c333866b0bb21b3c107547d8dba51f25cac2232b212a6e54d8b94a387078c8e152a58dc24a924c4c68513114c863469320927f1a1449f49238d0a248a487c4b7121d569e0aa95a6aaeb17c4aba562f8e9225928a4c3b92291477641491dca61b1b5c98641b98372083a702c3d11c0952461649490a823137ca0853cb8db64f2a0b3c62d02cd11463aa8450a5c30a5c970548d80b65232aa6c0b92a99545601f9514a9571a54a555391817e0af2118c1bf2721086610c8230929b00cc4a6562d90021c9c39087d5100621a2b15c1b32425575634b95d4a9130fb4a445629907e12c48e255fb8f8a1ac442b53e3830a4f8a47ec45311fa48fc8d5898d2bf5589e8ea8204a9a717742ed853d29a5589637e860312b625b43fb55d9872e08f411d95d8a2b718bc8ad56238bd614c42df45cf8b9e1f5299fc6d301824cfa924c83124911c160db80a10e09155e02f85570a7d36a66d483f6ac4307a4107533380e24ccab0fc1b303b2475c92153e38dae1a0c9f1561d8c2657b2278c4ed09e1583628085030e461c6c34c960c9feb3fd41e5908d079e3f72b0dc669082d586650587a914c93fd67fa83c721195856b0a8a22ac2f1c8c38d8784ac2b203c5384ed181fa3b42964c5010a0a4b22b09c6970dc647c2b01c5050e52140c39186152c05584628085050dca186c2d8560f8a02140c391871b0d3a1874b06c5690ad6582e04f8784ac131864af656078a021cb438d869b0c9247c40ca8818ac0b213c36956038fa6175ab00ceed076a3bcaaffc7d30bbd57a614e8248936301b40ab43c38eee26c2139c6d7078509be13795e904e63eac13f8dfcabfb140428186a10add54fea6090eaaa7b54fca9e55fb83c657e626388552bef197c10155f5845254ac175953688df11bc36955f3917207eaaf8d555063957be37b86310a06578e41895e2abdb140428195eb813a1a842b555e984de38047e4826d1ffd579e36b952320bd579614f95b8abc706dc33f55e1891607840fb55df837e1062aeec4d92345576e11a837705593f7e1c68f629fa73f4c1da83b31fbd3f4e7e983c720e55766208825504ae454c878847aabaf127c11a83f08b0304342c085d8925b14c437086930a1205f431e8923127a24c449655d58dc61922228c6450a55113e22886b5089d574e003819893171a244c555d18e06477c102520f8d4e1ad49074dad87ee1d3c6d4c3ef0ffe205a6d2cda91b5a36cc16e8da49b5b0b2c6d64da99b6e36a41688db095c72b8c25f8adcab9f01b40a04bf789862fdaae6c3e108f5572e15e82bf001256faae4ccb30f9632aaae3c0fb01fe30aa182c0b90609100e4148402a5c3053c97055c58e3e0b02ae1c22505861ca40114dad859236b2ae0c74d049154c60229530ab7f1c5c12455bbab763612adec0b9057956ee6c682c91b1556e63a695b7808a0922ad9c76704bd35bead98d751af20b746b755b3ab6636a41718dacab6b004416055b385be0ba46db55b19406280492155af8e9a0a84ad6c03f0491568e14d95a2ab57223c46655a98e3e1ecaad3c2a3071121c62758870ab4b2e045eb8bd9286a2edaad1c7672b430174131559f8ed6097a8f0c06304b91b0e36286c323c1567601e80a6ab370174130559980ba0972acbc05d0ece098263fc6f50dee1f2463f5595824e014c03b5593ab262fbc2648c56ab27133c2658bdc97cf03fc07d8be6a623)))) (q (q (ReplayFast.packedGroup 6 0x5f061029113027d5efe9278bbcae935d2410248fd83c623f2bdec71b00455eee40a97b98a3e193abdbc81310095ed62bc860f0b6d4ff634f86e3032a4ff4b7757b3832a1ee4371869f2baa47e43aa852903a15ec6428886eaf5f2144bc457ad8f925e025d9c42b17654c46905866b0cd2199c331861b0dca15e4b18858110ce217c369931103dd5eae06881f8af530dd407e84af2c4d5e9e0318118af4b533c075404f8a3a44eca6794f1009d47568ea8202a783178c9e057a3896e04241b39626af2b2554bca90c8af4319b436940878a2a1a648b080870ad531a63bc877718d116fe2df9774af2303940b045bf885a16fc66a92cf19a21b943bb8437167e1a7c385860d2f221f2466c57918bc2186c3068acd2f223362b18c6e50c1a58c4989579f8d365902bcec60d0e155e6e30e87b8af33147cb095797816a0582bcac6a90e015e4e2488bbcaf230dd429880fd2f031fd444385c4aee71ddc7ba56758faa4f622e4c6f7106206dc9ec85c90cfd16fe2df842d198e078cb3a8acd1752121c487567589d621d421685bf2cea13ac3dc86970c3a128c6638ba919a2121c212877719823dd421b87892c822cfa8bdc64922f647e29f8d6c70fa94c6e89b867e8b7f5e04275886f2cea10b467187b90bc22ea437081df0dc64fc466886910eee109466084df10625e449ec87bb2ee62b3430a8cd90aee14c498d85bf126624d4459892503f2163c2a6579199a21ddc26f8831086a10dc27684f1188a2cfc7c082992e354fc62f081df0f1618445668cd901a60dd42bb80fd027a4fc444a578989d621babc2c1df121d5dde2f38bccaceb5e04b3a577589d621d2b3ad6752f115dce37080d306ea07e4ba1896d116d59d6b3a97768c7717e431d5675aee65e34bc28ce319a21a7c2fc863b2eea06dcb3a57858d0e203cbc2578d885a2ea2bb9d7732f1a10b421b8b3aaf1f10dc5b4578daee65ddebbb978b886e2cfabbbc6870866203cbc28b10aee75dcc2168425197a5174bbb5789885a337abb9d789101e5dcca2e978aaf135e242169772af135174bc4978b886a3112bc4c6872f0a5e1e2188b90af0b077c0c2849125315e0e212842d19795e06275977f8df621d2bbec425086e2d42bbdc80f19b15de621a842d188930fe3bb8c3eaeef10d42168c4098cb1de43bb8c64aeeb203cbb9c425198118ee36e85090eee18eabb8cccb2edf108467957598aee5d62bb6c23506495d7ebaf86d2aec35d8467152eb90664baa9dfc2fd277d598e07d84cf2cc50f0635080a1046a4a1c6d483f722060f02bb5c83109be4f6231dc6910c755da60db81d6aecf14d4309964caecb06dcbb1c0a121d95d864078d60a7ef032418d52978d0e4fda229c82503c6131c41f91c5131a263c91f894910760f2c1dc8452a3031ea471749438c2a460231dc63b1286439c4938979252d5d7e424910508fa160e3d08582aebb0d9409e575b872e575abacc5e90b815d5e3d48ac2aeab1a5c8b557538d3a14d4308856aa2c3140c8b04cb7886610ac65b575182ea5752a19c697299e5bba8e0c6110a6a1a74a1991c0ae9f1d443a38568ae9b4444a05574b8ee60aa22cac60101aa1ea42ca5749a22604f28c0cf8923023e4a32bc65712555d1e3a38782810b08d41bc808484f715dc13d5745905e21a2b32d11123a25992869c61321a55d0e3bb85f90fe95d062f381092cdd5cfe2f3810904124dacb37573d8aee24c435b973b8cae48bab9cc71d0e5e2062b9bc1610b9a055ab9ac2c5063d4f9638a93e4ae671c6c3968818ae631cb440b572f84ca14ec3b585deae5b464c13156cd8e2a5b32b95c7230e5a20d4b2d56058e5a1ca42829604ae531c6c3918782ae4f1d943c15725854a454415657238e460982affc7230a061ca428295fe927f17e4284909c8bf701cc2fd877d127d5c8638e87250f095c7e38e8725044608843c182a6ae3b1a84053571b836e1062b8cc2f90f695c5e02c811896571064208882d07592a36595807315194ea602693a8ae2b131c84845258a4e149447380410e960ab2b89c4332e2310ac660570f8e2e1c7c3c2570d8092092ab85c5650f115c260e48deaae0f0124b545705846a0fdaa9dd53b07e15c0e05a8118ae03108468856ff8e2e1c6442756fd82da0eb2046d397011a0ab2b7dc7772db95be6a4496f791ce584ab7ac7fb10321c5441a56f384ba097c0339192ade332149f39612addf1a5c8b593152ba95bb61308067082914a62af913b0a515bae97e8ce6add30dbc06a8e66adcf031416256e58a72456a042c08504aa0a92687c4211a1d5b8e41291ccadc30ab41528767217d5b7e234831cadbb0da493e56db89fa135443656d9846a51aa981c4fd09b221b213ac77904e932162ae930295fb32141b98afcadaf05b423d56d58ea6092ab69c79310d15b463cb87aead9f1d1c3c196cd8e3e1ebab65c79705895b26334866b08295a563358669082e586cb4a56c78e2e1c9c40c56c581fa1702b61d6af29c52b8e57184c7099a2b42b60c05901455afe38b8727102d56de3ab83092b6d5af677181c91bcd5a8618587b4967b5a8459e843116595556aaa831cad070a9cb4182acaaab1c5caaa506786d6419ab4ed6af2d395aee0d2940cad730ed478356b78812101c33f56b586221ed2332c6650da55ace3ff9688ad631d3c3a8864ead5f1c6439387aead5b) (q (ReplayFast.packedGroup 6 0xefac08c4310842312ac07d0c70411603633d964d009615aac05d3a50dfd4e9e33493a6b01306c40c581d2b00f20ec1e583d103ed60160be863e92f303244bc580389864a4ac00c0bb01e15ffe3018554affb1234be251a18bf246843e285770a6224d49c286ad11415fee8fc864f0d32239abfcc35d1151115691f8454afef1d4429657f58c1e3e4abf9c2d51e815fc62158c4aafdf00ac39f8232afdb05b4024819eafd701b42a957e98e7e08ba228c04b08a15f9e1768f5ca52320c494857e58f921fd2bebc60307255e463ac852aaf03343c672521b8556486c15256738f764afe3bb92bea62b192498a91f8a8b7493c43953ff8a6255944aa8931273d4f060248244a61b14c42f697808b7f062c2df530982ae05843098122a52f05d44c1404f8d42064c027528ba51647e28b5c3a1033d295e0db8a538d3607624bfc2270446106a4bcc15702c203d42f085c0896b12d48ef8952924f37e43fa492389da13bc7a947c192b64c344b688390fed1ef64338f7e86e31de41b887f489e313c47b7462da80e21a2315c227044a11da285c6192f21040e9248872810b04c40428a5914aa2d640818d310a1634ac3bb88752afe1a7c696863b0bf23afc3158c6701364ed4bdf81d902ea062c33d81b51246008c2988d2f0c2a1602285c1310a1633cc0818d31010a2d6404e86a110ea55fc30e878b0daa4a5c75f862b27fe319a315c1310a1610a4679450b8262040c698808516b221d4abf869f1a5a4d5469593d32ce646ba081c08502622d645298a570de221d4abf87b91a5a178430e86151a5634bc5e186910eee14c42bb86e128b633cc0d7882722d6201c41d897712f225fc4988947123e249c9e085c10c5618b4285854d0f821ef40818107261145ae34d916b032a5dc2a2dc131010a2d6434d92c72c82332c2188c66a6ab0274a2d5317899e081294bc09d0c3a1a1c314869f0de206bc4139355262e1dcc94b54a7846a5f329ffd7bf2fae491a98bc09d10761dcc923867b294d153e29885e30a9d4a5e94b89770a0e251c297856aa6231d443a791f0a58b17b4454c53102125eb2042c1312efe34cc04288a9241619ac962842b086633cc9248ccaa58b2f0c0ef92cf1a561bcc0d281ff1a2a10ac2198cf319964c44a1d8d2e915304c469b882502625dfc699808524161a5c6988629259e34ac34a81a50de22f0c0ef86df02fa133cb3292c5115224f445f9317039502160988a5514b207146968bc303be5f9c698817d0866332c215843919e6319c04293ff2492514469b53ff872e07040dd93ff093e0de411a95d72cae5a7419253ff993e1ed406b87a91dc638bc292c04303350216098843918ce10ac6798d2d2efe34cc5e197e71a6210cc66581a503fe3454bf293ff06f2021469585250a1217e47c4408586f2021434e809f02be058405a80e12ece048abf3c1312efe34cc6968bc303be06943dc86151a5e5d04084893b9276231410057e58c2a34bc5e181df1a5a3454bf1c4c32e7d4ffe64f84a5091a4ffaa1dc5ed0a620424a1d57e189863e02948c4df28220e5c94893d8afbf1d443d857dd846a0de419253098a1a4c22ba6d74d12a9164e2bb8592afb71c7c3d857d9835e0822bebc67b2c995f564a4883a88f31e5c23c57d38e561ec2a1dc4c30f9250eabe8d1390b715f3e30c85150b654d864099360af970df427e45398a72048abe0c37b09f94a8e27992a303f159560d281af16a142f65e98bc70a122f222dfc1eb2ca90d3604e8bc6826313acbd88131069a5dd42df90bd0d3e0d9c21297c1090e2edabe0c4af03c613cc4838909222222cc8df81a303aa2edc0ba819503ee1b7c68453bd886a109462a52998ef2315285ec1312ef921c69de85b282630d3425781e32eea16fc21a843710e2322c5b8945d0d3e4b1c6a691af27a659046b28bd90d2205d40368b010dbe121c0fb9299116222d445988392222249448491bf040a13cc32e81310aa521c621a834d095e078cbba85bf10e21a7c96391af27a605d40368367217a517404d97cb090e2f1c54f80fb0c0e5f02be5c4af03c613cc48488b32f9607dc36f890f15f55f2e4878a9ea17b320c5c886df090e07dc95184f290e310dc21a834d095e078c21e97750b7e21c40ff8b2f06ce2c4424384f32c4e243cbd1890901ea2a3c5b288b30c2a4c443dc8b6116d21b74be281f9166a03241bc815c869b5dd42df8435084a0d34bbe8c550d3e2edc0ef8367096e5f2c64982352f9a2b6c07d82051182226c4b690bd19fa4b3c3728cf70e161ddc303860d0fea1f2468157cd81360de40ec82ad054a06d4a2957cb83be124c279890f12122b6c459957f2f8a33f2bdfc095271706440e8434d886e10d4bba85bf2f7e077c1a68d2919162dc41cb945d0d3e4b1c25b8d4d235e59046b2869102ea2c0436f80fb121e081424988bd1966439c9c595d6869b077c2df8831069a1a7c96381b7249e46bc9e995ef1a42586c63081750322062c036809b01121a1c36f802315c203ec25b8365040a22f446088b321ce226c0fa92610c7a04fc0648d1b0a0e1784372933a869b20c45aa839709be492420893d90346093c3dd84b706ce080c460911111c6241c1a684f3055e120c23b57bf96225efc5ec57c9a59e3532be3c61b0f715f1637080d703f14ffe3d493feaf874b3c5e455bf808a02e417e95bf0581) (ReplayFast.packedGroup 6 0x1dcc5d38c131762077cae88d012e7e33ea5d8cbb1175e2eac0f1973e974f2e9c34686ff12aa4444498842117fa5744c508b9a97fb2ff4b378bfe974f2e9c2108c02974f62ec2108ba6b177077c10488c112da1fb43e48d5caba3077cae858b9893a5b6ac5bc4d309f962d694f988daa5e04f2c45d88b31191c3e46888af2b161c3c10f58a7904a209c66155b18366136c10895b10cd2288c50f98b2ab6356c45d4582d8d1a1ddc37e8981930220eaad8d8a709b606cc10886d110d207f43dd886b0d9e466ca5e8ce31446287c66086db0d1a62d44ad896d08523114c5986a119a2180c3bb87f506aa0d741b48c8f159a56c4c16810ab16b1bfc37e86090be2334456691fd19b1612e43485cd309562ce0ec81d500b200f4ab357bd84425ef412558b1a76a026c47282a4b15b18d4317819e84e720fc13958a7a3b60794b1581b309ae079c10a8b2b00c6088cc5398ab004662b401e81d90d3e338cb1591db0366135c0f381e5042a2cac0318223314e62ac01198ad007a4e9c0ec869f0096010c0ba98710da21b3c360920919aa334498f8cdea41316cc2dc9209315f21a443658ada3b6079c0f281b309ae0854b158b2b00c6088cc5398ab00464f140e88415012a0eb4390913cb1571cb400783ad033e62a69e28414b14f06cc26b821523b60794b158b2b00c6088c36096712c0e4362b38c69b032659c2c52c8671ebd628e0718160b143078c0d784bf0411627e1f6970cb13b014c013812700f55b56a4b80492daa092c19087172aaf02fc1624e3daaae38f2c4dc6550cba154aae6c3e72b996266349865d038f071c2a9464b8d36192a15dc4d12c520e5c23b841107de0fc412b825524d6205440982bb0e6158a626895d8a3a741bc8e99628b12f24c48e8893ab12b1e5c3c9847cb127175c2ed853d023162463b5837b06fa623e88a801104c1036605780d8b11b3c5c1458f22aaaf6234aab82dd05be39f2aabd88d1cce0ba4aab588d85d60bb41708e5e9c7b623471e8e3905de555a71ec2e51c7962367e58e4305c63f72c45c27d050a3d6ac44cf291da618e478f5887a3264fe2c42c79f057d620e0d990eaa7df24c488893eea2cf182c8b3529f8db217fc38151a5ac52121c8d252778aee17a407f85c3253e49dac40c16b033161fe25c930489cf06cc273987ca667181c99958298c0a60a2c30c4eb010956464188868927717142e1865b26bd1ad608995910d7a1b042ec867b041d0e4e2f9893b12aa61841c945c7840e081432e865f0d661ad42e3923910b561f60d98214b0f7002c004846105f60b0c39383ac8e6b009c39a858f30f31524287587785fe5aa2870c1e121c149ce93981e52c3d61d63cb9168a85f50bc1f9587383b213f402e829704c161c60db90eb012e432ac37c6db0e0161b68a9925eb0d705d40e49378b0d34e14c33c6ab27ad48c60779230b0cb1f1475356ed88221c8441696ecb0c7070420a56e782fa42d2b46c1e3095e0812a81c1a30cf65a3249dc931222260ca328c8c12a0624dc32885c487271c0c1c986a512751aa62f9930f12aa1aa2b37c5e72cdd51be341946e82e707ac0b953ad905a4eb2a3ec68528f9592e0a1964aac771a84b1d41b983ca06e23d0c7a12dcd19662f78658a7af1a449eb53d18d224f42a00c5e728014ebe2fa93aea3cf04bc8f355d984425762ab5c6df2ad53f563178fd4a9db007ca7652598d224962ad8c09b2b6153962f794e4a79b1a449e6492d8bce24b2befd7df0b651e8e2bd87a2af2b598c4aa55f983c64744888883f2bf15b163b59190abef06bcbca46a981fa17ccafb83930d521a94328820526d65b1249dc655127561863548702927703f449d85c2a73303f42f995f70e0612ac4aa8869222224c43dd9398aacb1814ab255f78be61c0c987895490af44448e8885710b21ad4afb585f8eae207ac2ec77b2c49616e19096d5063538f61738e3cb0b347a4636d1df0e052ae655c807118d9615e3a6985580920932b3dc6452cf55ee6a4397b90499614e28285010b71614631a8633075557ee42c865b2bf55a6e2bc969aa41f133c907579590524322b3dd3310b714c3e498911101fa081c102865d261d32de1278418968b1a34b3d4b37996e2cdc2108b44accb4444477520fa41e069434688252cca5e52baec0fb2eb94aae28492aaa77f01149df5327a64e23bac27c57d018d61364778accb0971a8431254318c6250c2c24d11b0eb25d94295542fa85e0fbabbdd77b1ab1611e3048392ab9f0324ae758458eee1fb20b9c3a102e559f6113967cb08715e42ed5841a97e008ab3dc6d72cf55e862bc97a10bbd60fe2158cf2a4bf1bd492f583d8a421922c1dc10915f160e607e939ab06346648b78646a73360c42f99398b06703f4c195837a83e2b6ac1ac06d2bb54cd60389334a68715e4305982b0b6e1eec9a15833a73260c632e85c4b05f03ec999582d846e0a92477c1e311dd60ae2bc860b27a960a6038813ead3f5a7c4aa52278e6243c491358278aee4fbe07e93eeaa072304888893712aa540a477c0fb11dd60962158c4ea883510437f58238c064c82c10c2891eb55fe62f697f8b03f1ddcb12445588aa26329f0c6db27c2426a922d2450c7d60765ce84311711606e04e81d0b033203c31d52238ce206d4911581786c649f2c0ac53b0cfd4eee24a93baa37b46f485b58138906))) (q (ReplayFast.packedGroup 6 0x47245c247378e6e61e29a1c1e91092138423e53338ce6199c33d866d0eca0a8c2ad8786a5ab209442c4ca784be567cba24ca3899e48a486393fa993302848754c95872e134490c847707e22b0689084fc95371de496a4a95824e072a542c68d150a256c4b68961113e25541c1835523b647240df84d70d72079c10a80f5152a2b043049333027a32540648a9b2686047464c912d0f9220c4c4b8c9c952b1a3454a860915852a5626b81bf042a476c0f391c9057a0774a5e86db150a256c4b68961113e255c459895523a20e0c54a811d000e0164896825501d220c45958411194e328c0fb81c909f63772651c7d70df607c465184411e620cf47c24ca39daa3d1c73a83e5158b188c3238624952b135c0df821501ea476c0f391c9057a077435c8355152a328c064813d25662b12651c6db1946329e0fc8e270882387a651d2b3158a4ccc0698ca32686329a54ac4d7037e08548ed86d12b2213ec2e68f731efe11047a34a85952a611c5424a95a162471c54a58ff816e03aac7ec3b520ed006e00a801b023963b6c768c04b1f7089c1128480b1f31ddc67b58f78c660eb22c8c5910fb61532c7ac78905460742c79c1b7083207640ea805d2b395eb607f97acb1e304c455358ef81820472c76c80f185d63ae71081271bb563a6b79826e8c5b481c31658e7920a224403c55e38dee578aa3dd47b1e2d5f6e16d8faea9231c54bed547b9e7a0b4c7105223ad7e4cc285cd47b15f515662ac805f0a7d0c662d38318a11706c49115089993e1294a9b8f52a1071a7cb204fdd9fba42e483f87db21013f7684190890fca422a7d9cfb3292652448064fb39f863f741678fb2b1cb044caaf58e383620ebac70c0a13105637e0f3820eb1bb134c26b83aeb1b70a0c13b8fa8b1b30a7c90e58d782da42b426883aca8db0ddcaed82a700ba51b2c6ac08b012e5a9e01191532d4d4a5636f92948bab175408f4307860e5452c69c1b708295e76372979cb1a31a340ef86db0e02255c4ac88b31292601ac67c415319b20ccc3953498e2a4d22c65c03d033d4b6e261940b25b659e2c64c6693165631e3b09813b0261f4ac62c7ff2dd959e60f0848d2cf161fe412987ea65f4cbc39858c3a67e21a2c5fc69f250362fcc3e45cb8d3e06fc379883109c608c496f987d23361b2c385867f0b964a02c60c06904c162fec598210a57b0d9c95e48578f8e215aa0ac1b5011643aa9c4c6e322765bba5adc0df01ce008a491c4ff282913c649184f095db5ac432791f90b5a1a649c44ab990ce1f5a546ca8d1db60f447bd4a8d87920f2c7734075951a2ae403a806f15d92a365468b5ab17b1d2c29558bb8b1a151c28747b3858e1ecac13ce951e3a0cfc78a58138e2e1e12226c15301dd10fe2228f6f087e11347a0580b858e0e02222c43f088a3d0a3c6c78d05655fde3a69126afc7455c13180670cfd0cbebf18f5f065e3a9abf1d7e3066e0d2479657e39d360cc474b573f9c1a2044711564581d202dc107561f80220024053561d802200240515537890e326aa95d52b2a6e0bbc16c8e368e8705940c3421f8ff2087a1ebc74307ae00d411947398e7208caaf9c3fd0e1d57b61358232aba306fcac886d1042d559e35091610046022c2b5538f899a4e3aa93c059299553060d981d92c3e529e0a581e5041d4f76256848709e54c26498911103be609a35ac6150d694bbe0da810f041d013e04e86a10dce14548cc8619009e15ac0c6916101ba4cea4b9c1d527ba0742189c3132b7120460b286390ff2061c4b988109a03007400780ec99f70f94856457f8afe177a5ffc013003204725cdc84910d927662f39644938757cc4a249c1ad960c92296c16b03dd142e1bd809d21d606c429681b513b257f4b2b8157310607444e0850b2612002405f819f09420c6c19082412fee5b344e149d9813a074487581b70362270435094a717fe5f32070c9c1013a1a844ec964121d607440d88b9b01c2529c0cf4b9b93b202741bd89c117352ffe11b819e973743ac0da81b1310607443509641294e4c24004819e93b3027429695fd248e06d40d89657036e06cc0d189d913fb304c4eec42917d927661bd815701ea2ff44e6cb910e4b10a45db452d938202741bd850b0e3a1c9400689cf0a5a270e04e87852a7d270604e837b1382273cbcd89c31399273e11082230549273611082230e4a1c744fe878504dd270e04e9883138202741bd850b0442088c392871d044e1a8487581d1054a19ec0ba81950f0a53042b8826f0f3617844f889d91386604c60149c1af3602741bd850b0d422e6c00b8723003a1ca4af695fd2c3a178403f964121d60744c4193a7034605d4b0398b90d7e29d44e6886d26121f54064886909562ec44e581e3138127364ee842113c127064e089cd2e7e273a5cdc09d25de2e6cb2b81b5248d2ec636d909b174f22cc4ab87029743077c34686db2a4d2e6e04e837b02c2184c30e85e102ae03d4977862f0a1643ac0e89883034619dc0da81b702ea06540c995670046030405f98b9174e120c5d88bff19f62e842108b9a9743078c21084bd17425cfc5d14cfb83be300c2648d5d2e7e3552601c68d0db64c749e54bff9a062edc67e8cef03be5f8a5fec68d26492ec66158c331702309c34686db301659ba5d3d8b910da03d427e832109562184b6a87a52d9a1b4c13286d50556) (q (ReplayFast.packedGroup 6 0xb1c01f87a52a2a57a414e87570eb23d3c7a2821f3296387c1ed83e732bd087e0a787f8806b0b8416a8f3d05da387c10f8dd9029e00ec3d297f3058e09b41148039006a658c76a83eb01d26594cb682a30ac6587a114c26d07620b8416a8f3d05da387c10f8dd9029e00ec6c5873f0f4a3674bf982c704523b541ee80ef01d215f405b82871e920a8cb0f961d0ac6159c2b2855b0b1a073433f85b1123a1afc46695ed1e56568c207848109cb13ec25242878f4a5fcc13682d504523b541f5883932c908a613683b105aa087c6ec82ed1c3e0b8479e873f0f4a5fcc1638175050e231c46688d1123a08a4cb0828509ca150416a821f1bb21cfc3d287a90fca143c7a3855f32c513960a7803b244a1394052917d802203a2272c2971e56053c01d80e9016e02d474c805704a60fe41fe83ff1e7e3d0c22c84f522fa083c2725225829e00ec3fcd61f01d108a639f82d505c23cf41768e1f043e3764114826d07620a1c466891d029e1e9415187f931ea163616a821f1bb21cfc11487a50a82158c2b2995d1e8e163428747f980760b1c055961d0a82158c076995d0b0a143a143c14f007608ccaf68267050a3cac7a495a300ba4b840db80a70ace0752136c2e105aa3cf43d297f3058e656210fc2d505da387c1708f3d0e7e1e9411482c700da00ac136995d0506087ccb48ed500861fe47a398bb0a8e247414388cd01de03a411980190afa0f3c0cf85b10c863d3a3fcc04302a603bc07485850b4a00640cf81990c6e1a6c28981d923e224740db88cd2af608cc1da8f3e843f08a414187a504da657401582d505da387c1708f3d0e7e5fcc16383b12fde231c46588cd11ea2474c5d8f4702a61fe428787370a823d249128ed500860fac1ee99651e7e087c97f82991e56546e1fe843b09d60e1297fc4fb071148961d891431e9e1d241ef8f3f02ca57cc7959127853248923fcc2c70c8b16140774287824a05140a98e991e8e014cac098ba84db1e9416a826d32de0a1c0e4951a850f0b1c3d297f305c20b541768e1f04da65bc023802b00da3cf439f99750466231c10f8f4f07d6191210fc8af043e0f7479f87f908560e4427d92fe843f07140cc816302da3cfc215821e84db099c143826d1e923cac3a59126b2df0b541768e1f008e00ac03682e11e7a1cfc3d282c732e63b54cb8997504662334447996f00ed65d61d88645079e6592322c0470c8a11440cf819d036243aacb9c2d505da387c1708f3d0e7e65cc1d89968b2e7011c01582c704662334447996f00ee65c6092804701de4f6c2d08e99025e3d1acb7c0531d32461605a9184800301f40008053024a4f6c74c596d90726582cb4c1c9079a05d403681d1167d6576cb18f1eb2af0b1c56f94890eae521ca0c8267004a013401f9969326e6574c6c829132da3d2c7718f8d32ae3e6cb5e8f37043a02c427f875f00aa01f444588d110ee562c0b283f922563daacb6c2db1daa3d147a48f2b0a921cd40e4805532d72414448807cb2d3099c1638e0d326a38bc7148dc931b20a4439e8e2d1c3a152402a81c900fa223448b87a90a1d652eca58e251c3e0b6471759679e2a3c9416c8f1ab2cb3d3c16a8fa29b3b362416a8d9cb2c73e3416a8f44aa37546c76a59619e920b547cd57f3b2c20bacbf959619e960b447bb595f9daa3cfc31c803310f22532caecde705b63762af4c03f2bd1656e231918e9f173e2c78a82e91e813e2e16b82d31e352c3641c8f4e951720e47c54a7f9516035406b8a7e95172a2c0688b0cb2b313ec25459579f3615247c659559e920b5c7ba595391ca65463a69940b29f65047a7594d9f4620e47cd594bb2963d2c16b8f76b2970bbc16d8f40b2935b1c3db5947b28e387c1648e1ab28f0b7c1668f14b28b0b347a059439c4a0b2c70f594190723d22c9dd93b327f0b1c3da593d858e03bac9dc2c7326e03bcc9a593987d2521ac9bd93705ce0b6c79e59379e960b347ae59359c4238bc1678e1eb2675efc011540583665efc64c81d903aa1884044818b2809548e88d864ca8131b6c0f0848d01a2548c381493b918a2654460893701fa1f1449d5229a62e431c91445118e8a1444a048218a9eb0134a7a5931ac5a0eb2c97cf5509f63dbac96c2310da24dcac95c6df02fa12bc24390b4b2534c0433f42078c0e508c07d889511324444492989b040d649e4188418a1bb598c44a942292f314c42bb897921b964961be809b02ad5f3e29885ef0b89588e00b801d02390d6e1ad97cea6bf55a43e58955126247449af9622b24705f431e5921aa0a59fc4aa41a780a6069c0e558c3a4561384424867d3186084ac8fc1e90da5601636f9804b23b00ec052991b802203aac8cc6df02fa07d29bcd37902ea072c41c9898b22f05d406493e083af02540eb531781f64c5ac8ac03f03a1644e0ba9260b22320fc933990f898a263491f9678a94f06cc8eb94a724856436c468702b21703d40948217095613cabaed3eb22265d72c84d309116151b611a946caf9f03440a053eb896e4faa043c5190d9e1b0430c91992f9e013c0b5988101ba021c93545198d9e1b0430c851901c616caa7dc5a129f5641e2e687d697bf2f7c26184c517dd2f7e5ef84cf18c564163ab847707c644a2c81c1b3317d627e3ab989eb2030f848f758978cfe156c0ec5879844e088c2085745970e2e4c26784cb16e6) (ReplayFast.packedGroup 6 0x141ca9f904b1972151c7c9815301de03a42d28019043e067a183c16d215a5bf40cc8459274e5c6a146c2c7008a64e47cf802d1dc207241e8828d1ed20f6ccac428d8e7a2042136c037005a03b439e800105b60b3c3d282c70e9a239413699351c1a63640e483b107d20f6cb9f8e3284db0b1c3a688e5005a1cf402295b9283264e414f83b107b63b5c7b08f510392204201bc02501da000416d82cf058e09b401b8ddb1b9257946f24037858e56bc01f8f5b1c5a64e4183814f1f3e0f9c1ed8ee1006e3da2136c0351baa00d40128f23058e000407682cf1e2e0b6c70d82a3029e4bfa114c19f0332087e34d91f0804b00d4000821f004a03b42a2854905b6386c16382cf1e2e08a42b3421f804a15240768001059e1e9410f9957107209b2143c64f0dce03ba136cf61060e37aa10fc0250a921504076800105b60b3c16383e910723d846f58e33053a00fc10f40378c7200dc39e82c710f219142894229829e054c6f1402581da000416d82cf006a0b1c39a802501da000411482db058e09b489f95b707ce4bfc3b98507029e054c2b681d110723b9c6f581c9051e2c9a136c26d1c4e13d41c0426d86720d0419f8e1d1c623f847044229804a1dcc076850700020b6c01a82c71c3608a4136982709ea0dfc0a781531baa3c842b6828f208509b62c28001006a0b1c076802505b6386c1148e9504da04940a78dd5005a014c39b890511220a3c03d426d858e03b401292fe8453051497f402580020b6c01a82c7045200940168287051a09b470d8dd5029e4f6c19d8e9484db0a1c14682db059e0a7419d826c850f0b6c1678f171bb60a4c143833b1e5908a6076800105b60b3c01a82c70e6a08a43af8312889b16142268f20845303b400082db059e00d4163873504520c4e076800105b60b1c18980350b1a03b400082db058e386c74a81450acd1636076800105b60b3c01a833b0e7a0b1c3d4850f120a22442c687359e2e3884022993910723d822c6c267051a014c03d81250acf13ec1c243138522387441c804532723cea146c28d1bae0a446ea428d852e0a747894287858e3c5c7108e9b007e0a1a114c26701da000416d82cf006a0b1c19d833d067208a413687e5051a0a7470d8f1d029e13d41c2428d9d363d7c7aa8f59314a641a136c2c71baa376c6e48dd1008a4612114c0550f5209b2076c001059e0b6401a87a5058e659cca58f53008a08a4133829d053e0a446ee8f751e5e00b42a480550ebe0cec74e80b5028a03b42c2826d8e6e245448288d11122562c215807c84531e9401a99673296000416c82cf1ea656dc7bd82c72b7220e47ba400184523d1439e80010a8200d478a87a5058e0a341898f4f0ace09b41228247009200fc3a68ed51bb254fc7a483d1051e072458f45678f4a00d478a80010a8208a47a2873d051a0c4c7a782c7329656e4ca04313858e655c3ab826d04920114ca5428d84523d140008541006a3c543d282c704ce0a347a082e51e7a0a741488dd91e5600b402a831332ae52241f183b10b190c4e01a8f15051a3d041728f3d053e653a146c2291e8a1cf40008541006a3c543d282c704da0a34cab98d9329d0a3601a8f1504523d1439e80010a8209b43d282c7326e64d402299391e9e6544a0c426d851a0f9c01b8ed4845300d478a82c70eb208a46ec95af2bd23d243f38f3c845300d478a804d058e1d6412683b12236099c000854104523d3ca44993907c63b547a08f3f0052072417281651e7a0a4479580550acd08a601a8f15058e446c13680351e2a01341638759049a0ec488d82670002150402a83131daa00a40e4807d1116158c79f83db0451158e0b295f2862700d478a82c722361d6447282299e820b9479e829f3281000601a8f15058e08a46ec80010626099c14f82911e923cac2b18f450eb201341268b0d076201343ac852b0c6e11441f18ed51e7e00a40e481650e8657cc4514563800200d478a8313053e3d241488f2b0452376402a8267058e00b42a48563076220e47a7948907c6163676a8f3f039205942b3c07d2be6222a2b1c7a5006a3c540008313053e3d24cab8b0c851b0f9c1f48ed51e9e0a348ae4313800208a46ec80351e2a1e94163911b1e8a00b41898f490e9a6364adc82493296387c02483e90b1e3b547a7828d22850c4e01a8f15058e0c4ca448b0c862708a46ec80351e2a0b1c88d8f450a9200b400087a51daa0c4cca58e1f0e6a0a3456f85631e9d159637394f48ac73b546ec81d103920f4459c428d87d23d3c31c828c862756dc586428d87b621e479f40018452376401a8f150f4a0b1cc9b8f3d326a0b940228f4100020c4c88d82451e923d141f38549051a3b540e881c9164d000616380351e2a1e94c9b9935008a3cf41728f4132723d3cca98267058e00d478a87a5326e64d40228f3d05ca3d04c9c8f4f0452376476a802900023d1447397910b5618dcbdc83b107b63cfc0b281c9030e228caf9826d9e560a54ca040018052099c16380351e2a1e94c9b9935008a3cf41728f4132723d3c31c826d120a22440e4887900023cfc2a483db1e921d34a0c426d80520b1c01a8f150f4a64dcc9a80451e7a0b947a099391e9e1cec8ae85491e921d3412683b107b607244088f3e845300d478a82291e7a0b941368f40850f050c9ed426d858e00fcc9c8f4f2b5e6502114c0351e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4659868d172e5e54c374069972e37ec64784d510921a345058a090db661bc8de8955195a4444317869b10223b5464988311122578cc93925727323294034819319561b9cc364ed58d1a37826fdc68d192a324c5cb8de1835e33ea59ccc951926126c43596db06fa49d2461cb3517ea32c44618b3919662c7c6478cb1010a2e5c9498c950992324a64ac49b09aa4a3a59cd20f1669230e64a8cb3104a2b0c59a869517ea069459c88c319612ce664a8cb316722b0a64acd9d193e21ac6ce8c9f163e323c24d8ac317ea32c464a8cad216e2554888929123d2324a6cec4371669325659a888315862fd464a8cb1166a1a540d28b9719f703ec9924c95966a21ac2de87b9196601c45f8c5e121b92ce659a8bf50b7a01c430390dc963f10cc59a48878a62178c1b387c92e86221c9174b0d961a109465884351926420c61c4b0d92a625548e884eb010a2fd40d98b0d233a49c4b108cb30956044cae492d4961b254c4ab88b30db6326c8f68175086a4ed461c44bb8bea12ea545c0d32eb925f68e889310f8a17d4afd497990d6327a451d117268e46b42404891a53e258444f85ff172e21e606994ae902306dc0d98c9323d22fd22dec811194225e45cb887912762b0c967893b01de228c65285bd10a2034c44848a3a59e32ac30888a292f35ec44bc48a39586228c652497999422044545897d123625e2545cca110222b0c967897d194a03bc6598b97193e034c5fa919d094a54dc712497d8262327a25dc4bb0b8d25e604e8c9f0d3e4f4c2128bf092775e6c967869f0c3a02740ec980d03a1246e0d992468caf58e432b898c896312c48d245c78f8a24ec07e85c6920b03bc482481190222cd2482c0d306ea0e1471048119022220a474c0432406066a455cca501de2b0c451c601255d220e21b8c9e902332845cb881111062cd4451878b0d82476c2158c92914721ac65992cf01de2b0c0698601255e184465588918f8a4e52441d2cf194920465cb8b35102221e64358cb290231d0c5fa47f9918a26548ee475f893632523a1c1df28a11cf606980ef1c51153e2a7806d12f11abea7288a10d5e503239dc1df3212498239bc693243d1cd6146933703a11c462f7937e8e1f53c4a4346558d261916038937e8b571b7c93745a1a246621a2c6c12524610e060ef80fb070115b60ef898a8acf437c95241db83b612022b1c7ff19f5147679a82851e25144e1f48ade89eb22ac0e544e58e4220cc1d6841488bf00f49b7444d816a42a21cac6db03be51021c7c02d0e6d0e061b480d32e91070e00b80210386596a1bfc4d908310c4ec6d8dfa860f195437f42998c3216da146c04b0a4d0a1e1b18f5a84db097c8f0825d0e46001c2b9421d8d3247c48fc851d12f9059656f94f5048902ce36f96e680f332cc2718bf4806f1f2c93b40358f224cc2012c20d017a000ec49811e80030b1c3d2803500020b3c01299671e2e000ccac40298b423212001c03500020b6c0128e1b00063c7c02382cf1e2e1e94cb382c7006e04940a781451baa3a5427d82b100523ca419d8f1300f220e4791407985320e02014c05307620f7c1f58f191da605940e4802906860cec7938f13016623a4447888300ee01e40c3828f0a8218dcc5e8f228167014c1c7839507f21c44acf80b304ce222c03b4037806a000416d80251c36000c78f8047059e3c5c3d299671b0a360c163918501de03a42d580bb09ca117cc1340258006000416d82cf058e00dc0128f571c520114c9c8f912bca2a2a097c1c91bc1009601b8001059e0b1c3ac804d22362394126993904ce0ec41ed80251ec23b5c7a8816510723d6c15082951bb63cb40e480290ac6015444588a300fa061c2a086372f2103b641c8f5a804b0134163911b32720b6c14f80ed025e00947168163907238ca097cf9310723e62076c2c722360a4414f87592bd2013412683db0762099c47287e51dc23da46f28f35039200a42b18055111601dc303807c806f000c00082cf05b21e94163994b1ee23d4c88d829f1eea00943f28f72804b054c2d080ee800700dc036802501da000416d82cf006a0b1c0b18f171c363c8c1468ed303a207240018f13053245d474a812f1e42054c97f412f80a600b439e8547317604bcc73400380063b4c0e482db1c360b3c78b802d0e7a141c27f805504ee0874790854732d662ea10eced303920b1c0a9821d1e3209b47949889050e0f4459d426d8e9244a210ec277039205941db821d11e209b2001ced303920b6c70d82cf1e2e00b439e84ff058e0ec400183df0e923c640b2821d11e22454c5d8f2102a603bc2c2850f0a82449c789827704db0b1ca8d421d81663a548ba8f1304ee57ca001c2db1c360b3c78b8507058e622410e850731120ec476981c905b6386c1678f17005a0b1c48d8905114a22440c3800316d209b4143428d804a00d40b18f23000200dc07682c7059e3c5c16d8e1b0086461474a8053051a4bfc14c833b1e250a36016873d024a054c7908547317624144488079087201ea136c12502a601e42a38f20843b00b439e98bb089a144a059c21d0166014c43b4163806e00b4036802501da1cf400082db059e0b1c1368f5b1c5a0114c9c8f9f051a23941f38719227e099c1488f35060e3da41dc83fd0626067490281990c6e16140b185130e1e2452189cf351ed20ff47cf83b900da) (ReplayFast.packedGroup 6 0x2824c3884d723b6085435c8b9719421b3c36898b312be19a44ab89590832439c492806324f2436464781912f7e074461c964b008225d49048ca4872720b41d18414871301a439e8cb10b8a2b0c85b8955222217dc1c48c93172e01a439e8cb10b8a2b0c85b89552cc632cc92791bd191d0e26034873d196217145618079ad3e42da034c069194a1cf465885c5158601e494f8957116632b44aa8b9724c205d488885ea80f301e45fa81df172d01a603c8bf5195a01a46509199172e05d40ca8c8f07260e2464d439380f22fd4656806919422e5c0ef873d19621b6c8cc818d032605d437385150b8a2b0c5058a090ace1c0c5d889550192444449889050c1632ac1c980fd281a4e6c3dd81af19665dac64945678b8a2b0c39e860919610e2639e8cb10b8a2b0c24593cb2cca22c203cccad00d2328434d8a0b141206cc5cb80792c5661c464d8c93071232948cc819523de323c253848b1fbd0e260f0873d19621714561929f12ae22cc95d926080f31cf465885c5158632b45cb8c9f00f2326ca9b81e10712329420ec567253d0e2639e8cb10db601a4650919902ea4adc4544079993e1cf465885c5158632b45cb86db036601a4650869b0c5e282c50481e900f2323c248838902ea064c0c6877d194a145437388a912aa255c4b08931116624440f981f724f60324c8586b3120a17843058cab2ab6170420e8cb30a5e578c6494905a676559a454c73d12a632c23bec0d3253e437c0f943898b8a32b45cb8c9f00f2323c24884a9036601a46508ac3233243b465280ef01420dd406983891cbd01e639e8cb10b8a2b0c5cb81b300d232840ca919921da5d8c652806d2cd617fc94f952f2a5901a62e28ac30e7a32c4ab2895711662e5c0348bf500f2324c3be8425193d1df60d9873d19621b6c34d962b193607540f08175032a07dc2458c8e8aab0d949ee8c9a80f3155461c806917ea06cc39e8cb10b8a2b0c302869b0efa025404481d517ea06cc39e8cb1141628240c680232392432c8cd8c9b193e474c03c477d8366294a2aac73d196217145618959124a2524302868b0d3601cc3be85550a0e49642188807191e20460ca864c80d301a45cb45f791de326a034c955222201a42f5c5c515861a6c40881d480d31cf465885c51586255c4598175032a4f2c64784910916327c0348c9a8b8b22a464985c5195a1a6c9639641253a323a2e2c5c5100e1cf465885eb19421a2c2fb895712b2439c4a4892528de05d40e893b500da30e43be883b1157196c30185528bef1cf485b8cb08b8b1cf465885c5195a42dc6428c9f1152324c2fb875f191e255c87388ab02ea4ed494e48ab8b8a32b46428c9f1152324c2fb875f191e1cf45a28cb08b8b321464f88a9192617dc3af8c8f09a206dc39e8cb10bd6328434585c517ea1a6c92b95592c824f4c5cb8175048a61bc4ab88b32796120c27e81550c060f1c79045f79152324c39e8cb10bd6328434585c517ea326c0f185f7195a4b1c92b8b97191e05d436d986f091646a22fbc73d196217ac650868b115632942fb8509263e417c0ba895903a24ed4492806d2d0230e2455cc9b190a327c4548c930e7a32c42f58ca10d1617145fa8b9730de46cc4ac8cb3124a13648d191bd0eee180c64788ab00da026c95087892fea32aa455c5eb190a327c4548c930b8a2fd439e81d107ba0f84981837d18721e242618df291532e5c2e28bf5035e1cf465885eb19421a2c6428c9f264a03d42148c39276a645cc9245eb8b8a2fd46428c9f0e7a32c4350809d27a6324c2f58c8f30362e5c0ca81df195a509ca1a84bf19662ce464d45eb8b8a2fd46428c9f0d4202749e98c93035e1cf4658981b02ea2e5c346882731a22ff49f0877901ea0324c928c388b8b06cc45481b3190a327c4558cb309b608540898cab0e7a32c45cb86db14162824a7f9559195a03d497a86d10bd614c4ab4895512ae24c487385c524f21eec647886903224f12455cc85193e58ac64d81b323ae1cf46588a0b14122e5c36d88ab31ca044c649820f236e1b3c0f2898d132647f491f895d19424ac43458429191e1bfc61c97bf0bc26102455c73d19622e5c36d8c85193e58ac64d81b3098a20fc655957d13262574ab488a9a48e328239ecb0d15861cf464f88a9194a24145cb48a9972e22ac5fa8ac30e7a327c372869f0b7a1c2c2f0860d0eee0dd44548caa91572b0c39e8c9f0dca1a7c0d985bd0e1621bc3bb8375233a1294a9b90891eea569c0ec473d95861a7c5058a090b7a1a443bb86070e7a3294372870b10d618346598cab104a1f142988b970cb22fd40d998bf03b212ac036897d29491cf65cb85bd1156323c2a0858527fa32b428487350e7a2b0a586cd910b7a55fc6528b97161a327c2a088ab191e4ff465685090bf21ddc39a869f14162824435870719664274a00878919564ec41be97bf013606c4086815e9b232e5c5868c9f2afe329434f85bd1bf61c2a642cb0d172d22ae4358cb31e761a7c5cb8d911956321438586e5115532165cb85bd0eee2b0c1d885410e0e183465280ef01a660647168cad27ce47c4baa804b190936465cb88250dde3cec56185bd0c0e1ddc1d8869f0f8a14c432c8bf52c56326c253883f09164d646c893d7131d3ceeabf8ca50d3e16f4c0c8cad0f7237ee4358615196650046554891872e633c90c40699962)) (q (ReplayFast.packedGroup 6 0x27b4c708a0280d329a482188fd0db61a342f886ff12b22494772806901c21becb9486251f261ddc52e40e1ac125ca407089fb1eea282c52e8a0306f6608454240e18e46005c04d837d09fa0aac26c826480d329a482188fd1966326c0348a0b14ca29c40708590993732cc47e8a690df6188c64d8a6514e216462c88a5c99671bdc47e86db14d2410c34685f10dfe25548888f692c0e1b0434d8cb314724e744f64ee591fa1b6c53490430d1a17c437f8957116607842418f991fbe07dc0ba80691ed21a6cc0d8ee480d31b6c34685f10dfe255c45981e114ca29c42c897c514ba03840344fdf9fbe5824b94872d0e36205c24186db0d1a17c437f8959124a255c45981e103ee297453885310eee153431c8f9e9f3323f453490430be21bec31885031f32189435095e31342502403484a1204e288a7ccc4830db61a3437f8957116607848638fdf0e5a1c6c40b84830a021ca40fc80c90b6a1ec425096151f31431e0f090c69dcb1b6c0f0850103ee05d43268a39100e209cc168a5c99371a8428085030ad215ac050961691fb29d447e8a711dca410c47e8c9b137a1bcc21e8501001e18c4010801d002e5754b0986e303320facb0281ef085610e451c8a0309ae06fc10a97cb02393b96435904299372ec453848fd801e18dc01088fd0336410c4eb89bd02fa21ac53487290e461f4453e87c51dc923f647e86df13ad23f6821862914d21bb44eb81e110d629f464d87c526ce26344c789911256249449b896d0aee2994967957f14ba23f44d0515d81ca1ec2894c17502fa46645384a0b891a282a893c4a12ed9445e06999189433585450c5027884228e280cce971d320cf47534cb39966404e26d92f49967476c6594a19b00a499450c4edf82fa3b7a4fdc7770ef227ea2a4c0fd0a92267a7ded02720320b747de4fb7a042404c16e8fb6a1bb109451950c793424a94532508992a6258448885c08b2317c482f8959124a255c48f86d70d1614c42bb85090b224ffa821c87514b221bc821904b886e26f2821c5030c621a7c802d5e3084a28e2659c1b32e55269e65989a69fbf1b9cb034f698c62140c34d95e29e771ca439187d532593bb641f93669bf75754a4496129b93078ca1d4d9d89c657426c8c7c91d9d23f62fa86910eee14c447e4cb380e201bc4fd4cb1937a01c452e44459ede11147b24cad83c65aea59ccb3907723bb2655d5f52a5532961fe900499434edc9fd4c9b907e29f2649c83f2af9323e37c81e928613216a77976a97eb003c010924b0ebe067a5d8c6e32c0d2e5e4129920968b1284b6c48118d36204259cceed076e580258fc723002e2c7a59ad7f332cd2c7e1be8260961b1be40df965a95871a341ca4a858d164b02529d88d0dfd282624697aa930b54bcc144655834a19524bec49d0f6925e602483e7048925d6b5795f092431824a044905b2aa38b247ed3af254104a60948dc890fb0784349850901a605f44c24661832a49522a7c6ed0bc614c431486dd0a1221f44a38661123e248449b854e9187026c44148a99db607246ee4883854a514c156477d84ca441a39ec36727b91ac610786cf23f90e0630083808bef14c42f687c50d624d622f5c83f11f915568639316820701a459a810319260a646588555196620942f58c9f0e7a326c92d8bf5037e135c10a86b90efa1c2cc8384c50bed1df644185eb193e040c649877d191e01a459a855519660a6465888250e7a326c92d8bf5172e135c0df86690d2e105465683dd02fa228e2628edc910717ac64f8103192601a459a855519660a6465888250e7a326c92d8bf509ae06fc10a85bd09fa1ddc4418669083245d42628f80910717ac64f8299196201a459a85551966209439e8c9b24b62fd40818c9309ae13f41aa86b9037e085407a85bd0e1617840a68ac300e204fcb3f88948efb01a458f473d80d22cd439e8433191d1cf60818c930bd6327c8e48bf509a2155465983970936486423b96c5099e17de3e38f848bd701a46ce45c5a4d207a4bb58849114515560348b35086e0a644bc8cb0853301a459a8b9705322fd494985550986326a2aac06905321bec46142998206324c14c91c919350a665cb8069166a471c4aa91d105324acc659429980d22cd44418555172e1b6c0348b35238e255c4599265191e0a642e28ac30206324c0df883109c610541cd912d00d22cd45cb91c712c2227c5058a09042a466cc9690d901ea047411d9829280e32843c08a85288d17160818c9309c601a459a8b97238e256c4b68a0b141263941be810b325a32ac11d80910f7617c4a1082ac853315540818c93037e138c4188b970db601a459a91c712ae22cc9328c8f0832095c0f089551262282c50483550b8a6394118810b2abe4b7cc9684fd19561b3c11d809101ea1f54241966f055a1c5c3c881f9194a1e0c06482988b8b0da4561455580d24b4c59a4389aabe3f84c96410380d210ac59a406987122fd42aa8c9f2c56326c0818c9303661cf465880690b8a2b0c5058a09216e25544ad91d112da46dc65984db25ea085436898b30cd21a844348ca10c121eec2b3c77726d1155608184251925040e034873d1962159c85b895721ce0e245fa8b9724f2323c0d9810300d21cf465885c51586159c64f90b712c224442aa45c186ca4f722b3c38917ea06cc39e8cb100d21b5c2e28ac31416) (q (ReplayFast.packedGroup 6 0x2144d0869f0c62140c25d900514f9070e0e1899e8c8b126c394872d003a1c8c38d84d1243251641cb960708ee205c5ca83c3872e575c16041c38386191451587290e461c6c26a88230786126cb6d97cb163e57f43c289fb0faa3e7479a83471f010f0e0e189d70786254c4ab88b312aa444436d8a2b09aa01a40ef85010e5a0084b9989af075628e497c89352c2a581c34d864d251a494a49ac3fb1ed9208e4eb83c312a6255488886db145621240e1806903be29a449a8981237a208c57d84211ed22672411c95312aa444436d81df273250344188822930326649cc940d106206bc506493592a6255488881df249e2684a068823835e28e21e1c64514e9070e32289d71456003c39680210386066c1e185491fbe26f22a4c49b14150f0ea389615078629c46598934878726d44d991bd1351098e11a9102838719145158501001e14143948503003a070c13186991d96126c1e196172db60ddc15180e90ad6188ca6a8ac50dce59ea1e1ca2b0d323b2c24d86450a02003c28287290a06007400b856f0ad2028c31194d5158a1b9cb6d837701d259ea131c06903fe005c00e811b14d2140400780a52e5218941318de31f263a842a48f8884c729a42f88a66838728ac4d1849b133e13540e197cb2c2d070e51589a30936267c37b864500d207fc28085030e46005c1e186992c1a431c2b78155013e4c0c13181c310c60cba1e1ca2b1346267c26a864507863b943348f98878729a40348a2b13ae19141e184d5100e275c5158ee5104620c44d3868d1302254a4d3c06913ae077c53489b514b6299c51981a50f9252721e1d53313560f0a4d1ca2b133e13543228ecb0cd23b924cfc86d0c8b29a4394872d0e461c6c3228817133e5e6c4d3886b2e521f443e4871b0e521ebc7d0954f06f658624cfc72d0e36191428088172baa05d45d8880700d207fc5348729003a1c8c00b811b10d61f444cf89a101fa17d46c8499f8e521c8c3e88069002e07fc00e811b14d2003c5188617014a26fc4cf89a30d221ddc14c88252fa926fe07e89bf0f8a32c46e949bf94be26fc3488a1a946317844eb806914d2268439d8a648c8b01a40ff8a690e52007439180170c8a583c08d89a101fa21ac53e87d130c91916280961314e21404b0989d7145629a4034864517ea1bb4314868714ba14c451c8827035e228445f90b310d629f2322ca5d0a02584c51894ab001e00840cd97290eee17b45208a61136606944d3864515f5269e394871b134d29064de817d1dc128c62809613001e00840cd850114e2142476f89bc9453206424d84fc943717bc9c049cba7422e824d7cc85145526b6068813c935706940848bfc80d301a451549358866286a034c9ab00d224d44d68a33085626d24d6d1c913d926ae4f691c913da07a400e8017139626b44d58935135d272e4d58a6913da24d4b0794ef0f922964396871b09a628c440b89cb2c2a3e924e5d72909365f2c4fd8f9c935b0474a5c49abaf1227b44d5867d0e521c8c2709674935727b449a89ab242626ba4d5c935084a10dc4d5493593da1be40d98a2b126a26b434f91c92e5526b64f68a2b2c5601a452891c921b924d64f6919d14550a6649a898f0bed01a64f6977f00d20a64b158a4c853301a481389ad053210ac514429980d2409c14c8825149d0a66034902714d20a6452089cb0db64d7c527cf3b149d0fb68f883ed0c9145d61f083e30c9d45760cc864ea25338f461c512789f64d0c436502789a6485437d8ee58e521c8cb3a886c946307a4909866b09a61404394801d1d96126c77242999456134c51888070532484c33591271f32409a893c4d3298a484c33590c70e461c6cb0a849b2f961e12863c5010a0615a40a5856ea04f1a647654299945626f414c8fdf885628e2518ca2b14621a64765849b0d32134c0f485010e520074a6296231dcb3e647ef8ee50c913f7e24d83e52f8251d27ccc49b0a021ca400e91f11dcb535cbe082c09d971404007802103325ccc3264a31945626f48e48ecb085628c2765d1c90d1a32cc21589c8996705f49914a2b80d229324d7c9af085610dc5154cada3fe19f49154a0b872e50ba4d3d61122ba282a4cbc9a7132d326e2fa85c6961b00047ae4a2381aa3a22444c8890395194e2f286d90ca6196c37f93a5245d286625593fa94171404282861b0dca16ca4c1c1a503be50b247ec1e9297116463e584cb1d950a6600e8017023a49a2034c06913ad038636d926e80d301a447e86db14d21a342f886ff12ae439c459800f004203840cd872d0e36205c36d81e10d1a26f45388a1902fa07dc2418a0b07ee08d44c140e194d223f482180690e361ca407085910f5e1b6c34685f10dfe255c45981e1137a29949328a23161a07e495297c50192268414c837b224e260a586c483141610ac21c8a3914061364542c37709f9260e21c8a028b231b6c34685f10dfe255c45989552222078428085050dce26f49328a230b22260c0fb80c9141616cc54286990856186451c89a1106232b458689ec950b1a342f886ff12b22494b948a5d0eee10e454298351405164636d868d0be21bfc4ac8925225229743bb81c91509038636d868d0be21bfc4aa91d11dda29f2034ca6911fa1b6c34685f10dfe25548e88eed14fa23f436d8a690d1a17c437f8955222218c428180690d42578c51c939d0852) (ReplayFast.packedGroup 6 0x48e2209c65108264a744b7929125a6212468a848b0946211435f886120e24b04b7e91a2a583345424592c0a5a7077c4228849107a1afc42e886110d64b4c69281b709161054b7e927b2a223582948cc2110d630ca209c86112de4a4432884132593108460952958e961d248f844138d1a212460d81e10916211435f8831036e1054b7e927b082630ba948c65112de211442486bf10c24a4441881b7082a0e2cb7e927b0d1a61bc4ab90e7252a49e469052958d1a61bc4aa88f9107a4b52948d461108a212441e86bf2522122c67784c910921afc41e884503be4a442458cef0d1a4be4888895530dd4a460ef93cb252a05d493d8d2123863422328c96f08661942916c23119dd19464b7929d16b221ac5b686db0ca22d44916895710d654145b6522d90922d5441e923f097a48b2328d29d16b225bc42f865125222c6a328c84916aa078424588450d9a20f435f886b16da1b6c3288b6525922d4441891bd0d1a254c5b4895512ae256488888b31292540c9e5969702ea2d748bd87770cce601c2ef865f01ea2ff2328c84916aa07843e48109098608142f88650a5ab130c86252d39a4a30cc68692c98916470a960d27b1a62061496050719a2a0ea4679838d097e41c2960c81b09463afc78652b78db650fa955c60915b525be430896f180a1b4411886d125ea2616b898b3e92bf26144af496fa53a332c5d492ab19a24adc59f884912de331a95bd2b725563344430929d19962ea44248cc7108a1afc42e886b19c6180c34687770db61bf44aa8959222224949ce8cc1036e1054b7e927b276a074466f881b0f1201b47cf93e91dc14ade955929d19962b346688849198e21ac6718e050d1525be4358ce30c061b6c4b752b189860e02955d29d199621ac5d48849198e338c4a98955222261344248cc712a62554888939d19824d54a058b3ea54301cc103495f8db6257a94ec861085a2ea44248cc7090e12b427584a31edd4a46368823080cf464c033528f8d2e45ea93dc69b22f549be25b84ad1835496618d948f0205495611c831b063a1eb40755245afbe1ed291cc861042148c65c081e3121e021454f4485890a5e4a912c63531ed487e306857926ca4b927f1c3cb0792259a64ecca90f8a32ba5fbcfe317ee327290ac66f0ce21052181c303129d480e319862f102d235647a88d4892f07c424b51d3854e268c61c51bf8526566a880c6330c5e4402331c6710cc607628d6c48d0205450e466891d228546a60aa8151063d46963a5856aa3431e443ea519f9cea09828c2c043315919963318664a2ef0b2c73e5051858e0b941678e4f11ca383a72fd05122ee392c16c8e5ea2ef0bbc16d900ca0a3399c80b82d720a1451e8a382df05ce0b347dd5147a25e390c1648e58a25f0b3c1708e36a2470b1c1c2510591ce627c8f850dd879e63f2866c381185d431e21a842517b900962eb80250ba11f4e38a87170fa542ae00b801d02313bbe1168459167138168ef88ee9a7734ec30085fd15dd34ee57486091a75174637a866d0ba21b4a116c22d1c0a3bbc1e78f0ca11334ac2848d30a097004c00c81189de719e420b44718fa646448bb446f99be1424668422d9c0a0f1c1e58ef2805700ac11695ab00f904d6238846e804f009c09a807aa04f05b40cd4e61aca63982802d94728f513be78e84ef1e2d3ffe38b87150d9a15e43ea9590861f0c3c1c24fdf83d2503a7d3c0fb30753e962848e86935b0dbc4d64ab78bf22ada4d9c03913653e66013959499671a0c6594511807214427c4c1b7324d3cee34499229dcb1a5c9c44edf85fe451a70cc79123e5384e0a394fa9bfb0f6cc3d4df9abfe01a26e9d60300d111e61818478862f0c5ca984583818a160a6c8d2c900d1328689e871f22d13216348933498a30ddcb2e4b2bb0f244ba58fc6ef23412b5eb2097cc956f1a1c9554a7d8bea60e2534c6872489172626f85c894cf1bb4b9e408d800e0232530c5e72cc1297e026984894b71b9cbdc4a518dea5e82527c1ed22091b7636e944a8d171a2cbeb4a418dc650ca519c3e700920662429c85324725f3a518d19f254928be3fa8df920bd019ea40826500ce448a516c6db194128ae2ff98b4943718045454a0d846e0ab2505c1b32ab2042a4fdc03b27b526fe42593ac936b00ec05c815101d126ce3a294bb043126be1ef846302e244724d5d95b0f3126a617082e71c35269e373983c84e309c4866828b051237f2138c27104f209dc70049a3934609ac13882791f91268e4d1827d050a3ffa4d1cfa705163eaa4cfc6f90da619c41084999844a002400e80bf0ae5084e9c88212930338641dc8e128fc71cfc85547dfaa9e26043ef87e31f3526067ae87db1eb524d632686e886bf1a8404bc09703a5084e10981e705790d6655a85e7156d0cc60df8b2a830f061c79c832d1e55061e19883271e9900be7c18f850fba3dfa002c437000a422456b4005969a121c0f086db145a28bc1ac8c0f12a625544ab9111116646fcb4691ed03f206ac0d680af005e0014452842d030d0d6624381e10db606cc256924719ea1a2c380895712c222cc48881f909e603241aa836506b20d7c56b8c9118a2026c0ab9783021e08d444148238c3658ca318c19f004606d487244bba97a0e9c7b241c38dbe033c0c181f480d3070cbbf81c300d2412c52c406994ea29a403481c314b2)))) (q (q (ReplayFast.packedGroup 6 0x3d8c1e48ed88a3f2a34b528622897700f402c84458c22029a1acc721229908a61bb822918890cfebca8952845312ec27d8377067e52f48e4835905e611dcabd822886b312ec19f91c909f60ddc0f49271297a10f41bd91df08a2188cabd938724a63f7c23d82f905ee4f6c366856f22b25d142dc841f1562034c627433f897613ec1bb83590452147c311833f0c86206a19fc37709f612ec1ac8229088a147c311879b23be201c1bd82c7067e0be417b82b508ea11cc2b785d32f4e163c63b891d0d8a2a8c0698b728d8b03ec3628a92923b0f1c74e46c581a62af22c7cf1f1e4a3a542c78ab501f62f922e9c62302ea1b146c18d851e261b4c2c18345068e3a542e98f268d8b0f1c7b88f770432163c4668b8d17ca26cc48e81df236225322b7ce1b078e389219fc35906ee13ec25d851f23be1b141e38f15067e0ce4789433f89760d6428f837709f6477c36283c71e2a15bc19f8e948adf12ec1ac851f09f60decbd380bd0ade11f2362cf4106823de419c8f2f1fc20cfc74e46238c463c6c1e68eda8c470f1c1e48ed28a3f0ddc27d881f04532a34228816d05e644e402494d70451111625d84fb06ee1114228830906160bcc89c89f129ae4ddc23e4451a41a0f2c1e38f28888b12ec1ac84fb0ffe188c239968908a213ec31186c106ee0d643ff968923be05c4abd84bb03da1b3c36286cb03ba18ac1bd80c90622039c222886b2c6e5dacb99881b27ca2064b6387d522a643ec28f853d0b6219fc2f0869b157610cc5824abb95761b6c6434abb958622dc459889b12ae1c0c55d94af17d52b0e0fa83c903f127c636786c106125f42311c4bb09f6188c40fc2f33209188e1ac87ff097613ec1bd856f08fa0be417b86230dee21ac40d88190c5e1b9c28f86d324be16d47ff856329a9188e27d91df06ee11122b7c4fb23be12ec1bb884908891146a718322888b2fb42678c8a87772fac2678c8886b312ec27d837724a611dc22282f905e60bdc1dd83bf06b215bcac996ed0c4611ec36685b90eaa114428a881e8c471b3c0f591590b7115be92988492316497423d435989f612ec23b82f3077e0eec0ba82b5088a0dec1bb89f108f607741ac886b27ca11c420893ff0ade2b0c311940e95872e345f28ac3189d188e94f895711664984310c421170915be30485fd156911c612f82611062618a1acc4fb09760ddc1bd847705e60ad44f8847b0d9e0efc1dd879b05ee1114ac996ed0822498cbd384710bbe0d6440d93e510321a5c3dc959b0c421d242b744718ed611c21accfd32d0e188c5ed83590c1232243e58c7a93e313ec1df83bb0f36111442495930822498cbd389f097b73c841da8f6693e31b349ef886d10364f943a487d30d2e1ee4acd85df0ade188225dc37b06ee12eca1782f309f61fe44f88a8d223a002c9ac49f180925bf4125c71904951fe621f8c60888b3dbc1d98f64887f111421f92e308823cfa25dcaaf13e230f4a18943918761fe45ed826d25fe12ea3fcc0fb286662843fc8c46a87350c461e942d17b6078ca198c47286b20fc914543390d6310c304906ea86330f425e84c3187650b45ed542f86ee50bc6309431285a130c5f65431897a3152a17c4fb23bf3dbc1e38f1ca0df03ec0f1820523be41baa16d4bd037e085419884e5227950865f691c918c1318e63184c5097a315a631cc490996318aa07caa309922ac29ffcbeb0992314a9eecc87165e2af462a8b910d1e37829edcb2109962cc29dbc32506361d3cb68428985060a247e453af834a471c99293e112b2049ca1c4a31946242ca9d6c1850c7d4e86021919522a64e02973c6a125cd4e6e04d837d31620a943a682aaa733493c436485b8bae17643dd80f5301e216a9cac00706fa08ec44153898d9e1b04071860f022616cc0208158a57315e495c4307aa3a0742100c895113644444ad830704012ade9d98ab6a70321242405017a28e3f2c80b82d31ccd4dfe0ce902707e14dbe160941d057e07b4369536d83be54429b4d93732694d9e33e866902aa07629b2c2bf149e0b027e7d36520920ed47e75365879e0ee47e050659cba0ee47354c6f8c1231bc2f78c7aa08b41141dc9064a6bf49ac8cc51e5ac264794baa52c3a58622cc484873c9fbf13847ef535987c65a92885c0bf02392c969ac910b16494d6688597f0a69f0514a65533b800238bc7a582d31e494cd6373925e862b1d4c18a88e4974f1b6c5d381f2a647136cb47531f8d3214d4422982b0c16501cba786cd0d7e55ba19bc60330d50cb67aa8f85065a0cdc7a195571d3d4bfe1fe8f30a5f308b4b7e83bea5df1a5ca6c51a5a34a1e22971c43f1ec54b869ed800729954b56a72940ca5a7001c9b652c181ca16da56ccad903464ec294ec7890fbd4a4612b841896af0684070417b830a05ec5ab523980124d3a867c09b05592f06b4496f6883706dc2d0841a97334bbc971496fa326106a0bfc17f178112262158b98882725bc20984890ca310cc588448990c2104c94e8bc310922ef44b786510906122408190cf238710845db50cf908a21240db91a309fa433cb7e837706f6004c005907183aa5c740e8465188264a745e1886b17ae1a343689013170221245de896f108a20f435f91c3176e06dc8d196fd24f62f4c36b880f03aa0744350806d178e1ddc301982d0dfa196c9be89588827194420981b30da2) (q (ReplayFast.packedGroup 6 0xdec0158f852b3e0d6479883fd1eca0ebca9c8013001605bc838402b845212841fc958906f60ddc16384010e7e3cc401581cd039e58fc82583491d3d073e17989b2839b3654a9c81cd039e1c64400867f26660d42015c3b103a2377c1f0953900aa3c7438c8721005615043c383508e7f566412f81d10e4254e2200c3f91eca0ff479895b306a31f6c7c0422f89f20ddc12d83f90e4608a425083b1058e0d44201840108ee3d9417982f707fa3c747138f310e7e08bcacc91e1119a377c74f888f1f31100e3e38b30880308a425084f91ede096c1bd837709d60e2c6ca83f92b12100479896f323c256cc3508e9f1f022f8c20180fb157d100621e83b1058e0cf47a182f31e3a1cfc8b8822e86a313e41bb825b07f21c8c1bd8f852b3e3cc4200835115262afca128aa286a33e141a8899310b22fbc07d8e9f24a23dfc30086090c0e31e464492cf18e50d468d591e917d90abe27c837704b60fe4391822909420dec1aa94bd0fee163c59889a523ba1f1c13689911f0a3cc447187d707fa3d941ac83af298a03d4c8383511efe0abc304860729ae2cb4b1a8b268fef13e497a86c10037006c4364723a7b6564cb158c6284b70ddc3918b2f06ee13e412d87c113e1096e391858f10d60ddc3fb825b025704ac596425b84b610ac5ee80fb034a2ff45c247f789f20ddc114882b17da1c8c2c7886b06ee253462f87f7171d253607d868d308e255488888ef16464ca45c3447188e21042415d2192ed60e5c238c76b08e11f0641881bf0ee21062391c58f09f221ac114958909420dec1bb8723249e21248ce87c10f1220ac9ff95511f0120ae8ce868d172231546f08bec8f83253431585bf282a1f04c6a81a3105607424a6c9ff13ea271476a89da905718ac2df8191105627fcb53482b8d1a2e4467d8bec8f8318ac8758a0331a91c8e43584f90e463e240db87710f821a8487591af2b1e2aec3fcc6c92b211f063c48c610f822fb43fbc8ef222225544a98c868f830204bf08b728ee364b47f082148e47321c5018a0118c22e443468c550c1212f41ca8f7f17da4bd40d986d1042a62cc334984a814721ac11484a106f60ddc1aa87a50616028c1fb8723157a06540ba8c870d1a320cc2386090f811c8e11484a10616028c1fb87a510d60ddc1aa858f190e2cbc0ba842b0d2a31545c88609275e53a45f687bb32591b1630487f684b72c4c5828ed5164104ae2158c528147028c17c87a510d613e411484a106f60ddc1aa874f02561eecab9825b0b1e1c8c11387ff07ca205c8cc894d0d8a4d0c1cb959f0ee2265ca038be7023e53546378ea08ee3377c6ec83391bad1c8e23b843f0d8b1b1462f425b83a20f9423b87f882571d3c05184f9045204ac40b825b0c8306540e8425b86ee08a427c886b01461d3c901825b0c820be418584a106f61c8c1f28477087e31242158b228e4719043b893430e451dc6b1f94bd0e474f745f646418e9e04ac40b987910621044ac884192d0a0f9435f866b0cf6466432487890a021dc212dc74f0256205c17c8311061608a4ac484a106f60ddc32092c704b6163a320cca72de609744248641002658fa12dc2230e9e04ac40b8355106264b4ac8976b2d0a1b343688847172a1c8c12d876f1056031c07a811f263e257c4a6cb2f129a377c6ec84411bb9257e62f8b2318b2257c5c3482b84465e9c9af85df0c4a31bc6f18e2b024e3a82051c4f904520dec1bb8ab301461d3c09588171056088cacc959b00ba4b1c39196cd015658749af482b81461d3c27c8ab30256205c17c830b045212841bd837710562b147c481950cc24f140d893d92c7d2b16435961d2d825c5c005803d224e64b4b1f482b958620ac798834b1d2d20ae5618349203104ae42287fb10d1028e55982f906220c2c43584f904525624250837b06ee0fdc1f8816d007a089c05186690cde19e442e883110565bcca9d934329ae11f452786cf2e2e177c0348ac302560654c6a862510e22bac7bf83471e6504ae11484a105f20c2c418831106ee562433786692de60fc41fb837b0b1e409c5628b8d1c3a3a5c0958f32971b0d2474f83391d312b0e7a68f3906763a9a051c3f727b221a436488452a76028c55dcf89036e073c55ad1932b352ace1bb837b0f761e944358355190e1b1455e40a3ac3a02ac1fb83f102da00f411391610146016c8ad8e7493670cf47a1491d9f0220e47c346c58c1253a22e9c5d3123a21444d992cf0f8e1b1453ec7d312ca1f5c3e991c08d8b13e47c289f1098a1b124f8c42b18a926ce2e9891d10a202ac3c487c7129a37946f484f9085620e43bb87d3189a37acc628816929b01c4638491d90d6322a3cdc7c924ed174e27c886b191620943e385d323ba21649598c550d8b133ca1045d38f7217844358991132610ac49b896d235648443bb85d30d8a31c43088c7d01fe59ba362c7c7189e31a430887d718ea3e1453e84c517ca472462d45d38f8e4b3c3068c4d0fae31ac7c28a7d098a2f8c8e48c588b1f0dec1bb8abc8adf10ac55844bb8eee31c200dc69f274606cc8ec870b09f261f422284bb00351116c81869f002e003c03493a3088a1c2a28fd48515650f261d983c90a3e2a34005957a87930eccc6b85630e325c3422843b387663d8c1e483c707963c64c4f8f6c87670ed41dc83b3076e3dec78d989f1db508a627c82288793) (ReplayFast.packedGroup 6 0x542a5c7cfb717b60b445c74bdb97b63f6261ec7fb10692fae61e8beb05c2437261ec3b50772391261dc157272220025f5ce3b1f820b9c7e84be7997a10ac59d43c59d260f147384be5800e00440784bdb9f6e0b2c7e34b8fa0420b248264b8d971a0b4416e8f3c971b3c5c1658f14970f3d041648f528a0b140c28285d700d12c9e7d98b27170e0b2c1728fba970f3f2c16c8fae964f3ecca4982eb1d8d0e761ce914a940702e45014b13a8e6092250cd11114312b169078b0e95771a8c2d04ab3801a007c0cd967c9563123405949a993525a8c2628c3484f71bb413d4aa3a9162a8c73f82cd20512a8e17182cb1cb52a4e5498db71aea0b5c6d84a93952636cc1718d7095270b341658d78945b397c5168a93059a45da549ca2d204a0b8c72c4a2d85ca0b9c1678e4e940b006400580f08fc71f8c7754a03807603c2402c72f105a008c1d2880493ff1c84419966893ef003400f819e93eb061493c90e32775276e0098007033d270e0c286df138649e24e2c049100126a6b518c18934b61e4c72899780d2042a4afc1dd08a91aa6021804516710f4e1e986a892a309144bc924c929b5b248fd48f58002240447a8f5c920300047a548f585923c92479c8f313523c9416f8e2e91e73c5cbf38e2091db00ec4fd96449003451c40048d983c21152466c2bd2722030c10748cb904a115641f82b1098a115493348c99dfa0ee478248c785ce402a452c3b910fd224677a82e71c1d21fe80d8e5b05ce4102422c845059a0b6c78148459c220b3c70b42c3858637f4126470f8e1e47c2417c79121b5200680b880105da5f6a400ce3905aa392a3fbc4c5099632d2354c6a91f891f8e1ea82cf1de11e3e17095772d711db617083b51ce11cfe39f83cd076a3bf239fd5791dd51c8e00c800b01d11b76a2f81f88d53416c16a900e8ba70024a89458f81724632161c7170e324bdc16145418e9a23921e9c3d31fca0b2481743d3859e0f4a28fc7572831147607982bc880700fc122440185aa3c0a1eacef91dea0b8477443518aee1b72145c05b21f90a067cd8f8d0a8a3e5213fd2393102527a134c10306de2b3210cc4fb1eb9028e051826709aa086426a83511ede1274081421986a2120c08180b1803613f2051c4d501463e0c2008f5508060d4426a80b11e3a10047aa8269187212747b784eb087a125c3a587491efa3e1c10c83d522e109a6134828104fe0a2a200c4d501623c741a88401003630e2200c28504d60a0c145cf811e62565c6ef40b189aa028c7c1835109d610f4145835509f664bc20082f306123d0cc828e2701623e1c3c683cb10fd0a2e1a884d51eaa13f424e849b187248741458f8088071f9c7c040a389aa100424e80a31e3a0c2c27e40a38802135424e84031f02028c27e449789aa1e144b2882f27b1028e051917f04d63cc2201c4d50802127427e828501451006081835189aa0d447c184011dbe100426a83511f060b1c6ca8f430806389c16682d7325d100e26a88490dee011418b948309365f2ca6b93ec8803135478e84011e860b24168992e8803135478e83511f060c1471382df05d264ba1a8c4d506a2100478e82eb325d100626a83511eaa000416384fb1ede0bbc713804501720b0438b82492f9651221a8c001058e0b8417382e51e3a389c7b780b909360b0438b941885670dec1bb82b30446329c8f0825d04da567c8ab89510d9a21142ef8013075e13ec435843f18362b846928d1d08021aa2159c01b06f6100c1a882b31e610d461bd801b06a2100e56d951915c10d4600d837b06aa100c43583508807006c1bb843908522d4443584291a1a4a6420086091e6a100c79987892e16620a201cc132a32306a200c4c9098633ba0e7c7672b36073a159c2b310d6006c1bd8355049e0d441acc4d91f110d461288d0d25561a34c23896112b6227c4b68a9b069209dc09f42b390d6006c1bb84f904b61f0421c8b6d16aa2c6c157c609098641ba12dc43908522d42117c51d04f209ac7914229834a1a3c516418983aa06c4b1f416f8c12623485840318fb638b2015ce31068e387200dc01b0b1e096c1bd8377038a174c436401b89f208a425083b106ee0b1c275802b06160c4417c801b1ede3c7471388ed0062231c46588d9114a23d4480843b07f205bc1178dad03123b72117cf6f045e10fca9c83e522be2472117c3b1093105be7a180b11ede0ec421e8477092e0acc76e878f07ca3e148b2891c8037096c27c822909420ddc391816f003603e68e781cc803713e412d837b06ee006a015c25b09f208a4250837b06ee00ac391987902de03e435081cd17be61c450284c513ed07360db889082df2cc426284cf1646472458940f989f203e400dcbdf0d72006a07cc1b7239e4864c79876d30e500ae1bb837b09f2096c01584eb04520ec421d88f111e623247c180f90bc21f9401798c71f0103e607c83551efe08bc7c29907039a3a7c5418abf02de06dc798958f21d6147a117c4030fb63e04b8581cf836e43ac3c441cd858e641c74f816f1e62563c6ef81270fc6389c1848f1c82df234419d8057039903e64688c5715621f1c7c2959f1e6205bc7bf99071d3e03e419d81cd84363d0c3ae919082df18043048607189e314c9678c4c8057096c27c837707f21c8c7c182af045e00ac5988b1308922c8a015c22f09f20ddc12d83f90e46))) (q (ReplayFast.packedGroup 6 0x421a13fc7891872550c137cde505063c8a0e3c789045d036e655810280bb5e6c371832d2f8e1a5c594805d001244eca67815701b609bc0e38147864a051c18d426f8dc6071c24e84a118d25b1cb9a41c78f121ed465088011872550c0bfc2891c0209f46fa40db8dc61a5c02e913b299e055c0058b292f360cb43c481c710d65f1c13780db09ee09fc3da91d310024e4424d846102fd09fe27b886b093a128488e817f882209fa06dcc4d01b60c940a3d3112da1036e3da912880bb2ca4bcd832d0f1235d4be396ef00ba005438e8223044a1cacb9c80a90f5e0fac18e817e80bb5e6cbe396ef16520cb43c48d7510d61ee406d814702a255c4054805d00be43f461e96f52d9a0fac1928e3d23a5051e06d979b2f8e5bbc59486e3065a071c43586970c5e1bcc13f881507d6103427e96f3028e1ed489a93b7016e14b41068812828f1bcc317979b0d2e21ac19697c72dde036c59481c704fe0facb798789028e05fe8e9817f25d238f20a3d79b2f8e5bbc594886b0f72071c19680db04fe0fac34b862f0de64edc0a396f310271ee430a886b0b071f5c197440daf365f1c37187b90c2a071c6ba832d1652036c206849d0f1221ac34b862f0de64edc27e96f3028e09bc09a8583166210ac62b45838de61a5c196862f2de61ee430a886b0fae1f1c561440dadde1e2443586e30d2e18bc37987b504fe204c40a83eb14525bcc0bf81358b0604d213fc7890d2e18bc37993e52dea5f8c1378c4481b75e6cbe396ef165235d4371886b1ba61ee430a862f0de62f0464980db2d8e09fa06dc86b1ba62f046498d712f365f1cb778b29065a1e243dc86150d2e18bc379818f07ca0fac27e84d1081a36cc9db814701b6595c87d8ef300d536ce3da91d302fe36c6ade8e3c9ae35e6cbe396ef16520cb43c48d750f721a5c31786f302a202a4008805d223e20b440c83e507d610444d193b7189a134415e4c938f72185443587150e2e1f4459488152f365f1cb77832d1aea48e40cc8013293609841974bc189ae042a594c6970f72185443586e32f8e5e6c8f287150e2e1f44988979b065a4a72294d82516510cb6371886b1ba61ee430a97c70d2e5e6c1be971f178231ec6b885292eaa479402587150e2e4a543e882ad02a2052c6d8875f26220cb45fbc4a12be10cb6865886b0f6a0afc4008c9317ee0cb26d8c37d2d0514a663d88150a525b826b8d79b0d2e1b8cbe38bc118f60df43dc95d52c260facb708151276e1ed471e8102992721ac34b862f0de61f5c197840d881a103c2d04c7b91ce0fb25e0d79b0dc60df46ba87b90c2a5f1c34b862f0de6318c64996ef178231ea13fd3df04fd2f06bcd97c70d2e1b8c1be8c6319265bbc6348d750f72185431786f302a22f0491c98811b6235c48d48583228a0b126d8c6e318d235e6479810297831ee4bcd97c70d2e1b8c1be8c6319265bbc6ba86150c5e1bcc5e04c7b855a2f064738c7b178135d6bcd97c7038e4ff46ba8cd48d571aac9c24d75af365f1c43587b90c2a071c9fe8ce719b21a5ca008cd0997b064c9264c93a9e24e0a635d1c92859318e371869727ce4a548f24523898e324a0e3d7c70d2e071c2188433084231dc5b0964119f9071e371979b0d2e5f1c43587b90bc2185463181c7076231a46358d750f12148c1bd87d70fbd29063e387c91abd148ebcd86972f8e21ac3dc85e10c2a318c0e38c6b02061ea4be383b1197a1b8cbcd8c6910d6374c3dc86150a46054c27d8ff519565b1c160800924725bba291c6e30c5e1bcc29192051c7a405c23384650b061b4a291cc730dc61bccaea8a412eaa5bbc2918e3d202e5b1c9f284650b06489a6bad7c7197a1b8cbcd8c690f7218541be8d7102061ea46ba97551dca5b826bac6e30d2e18bc3798d75001644ecb7092ee9aeb48140cc98811c7a405c0b684f708ce076c13f4d7186fa5f1c65e86e32f3631a43dc86150c5e1bcc24e831d0b0604d427e4cbd8f72185437186972f3618bc37988e729e22f04aea8c7bac261c9c3fe827e98d71b8cbcd86972f8e21ac3dc85e10c2a318c0e383b118e6374c63d93b506fa31ac0c981ed2de2433c4738bc12df2087c38c87210ffe127415a847e98f71ee430a886b0d2e5e6c63d8c8b18fa50046384c7baf361a5c37197c7076231d43c4886b0f72178430a8c63038e31a43bc8c7b02061ea41158fee98f75e6c3c487b90d2e18bc379837b093a0c940a893d331d131d6a7891052d4a5fea637c7a920cd31ae9d893b50362064c3184c63887a5e6cbe386e310d61ee430a843318c61e2c34b97c710d61ee42f08615038e0784635878b0d2e1ee44358dd32f8e178430a81c7076231cc6378b710862108464596411a2131be3bb869108a631bca608b6114c22d92639c71d2e724792637cc2714c230aa635cd4d1a7a3504377883f0dc2195e77685770cad071e6948d191a3a346c41286910eee0a64a008531163e24940e38b5498d31a5cb61931123c9318e5ec8bc7177a2f245308bcc98bf476c36784d70d7206fc35a80692416186c334897f0216038c2d9804102c20df4a1641d38d3e06cc0e94c5b8dca497a2e8c0650cda1b4c2e898ee98b329244ea848714a9313e6238cca874f1be41d583a730a2200cc8f4c4da91e0c6c61c4c479752121c663417f84de2c9c61c417b82f605fc5854bdba97e15e45f24a05940a) (q (ReplayFast.packedGroup 6 0x7cc94281408d5b135cc3c8b308b7b1a7c2de8caf193a32a43bb88250dde14c43564cf58856342203ac7e919c22f4c03a8963020530fe61f8f6e99c321ac6b24ca390d6476c5ea81dd1195214e3e28852987f13e47a94b198d4e33c24b1c83f321e4aca03ac0750fd21b94abf869f10d61c2c967860d12c621ac57d869f0e16178458c8d471ab62f2e3bb8bc58a620da4bd64b1995f61a7c38585e115fa0ddc27e84ab06d252146a24afd95f630fc57e8b1916cf13042638c0e96334d044c991ab1c892bf634f870b0bc206cc9d181d52b3a005422284ab2db92ae65ea8bc517961bbc4128777053214c4c33963892c701a46f28afb12c60ddcb8f84fd166212ac6b28ed51845258e57d869f27a6492c03485e1187e567400a8b3112c6351c6ad8afd258a30c24b1c4c52db91fa62c28e971ac102c6262981680eb01d443585851d2e2d9c651807510d601d426c85851d2e02c45b3407592c601d42068b6a80eb258c03a8ee9163101d65b485851d2e258c67092cf087a01d4072837b0d6a186c27e815d15721f1c7af8f970fd21fac7d08f9d21fe45440c3407595f601d42558369085633d430394849dd7006c7a94b19963211245a64ee9ad3210ac6074ce196ce328e2158d0692c73594670837b0b0a3a5c27e84d701ca3ba430d815d01ea3b1c6178ca30cbe258a651c83f19453ba65b39699185933866b28ce1259e3b7641f8afb00ea12ac26b8ec703c248a4611cc231bbf181cb7d407589fa0ddc0558075098a377a763cb0f2d322dfa670c5851d2e2d9c6b1882524b63b1c6164c5f88662c6259dc43d0b0a3a5c66e8ce11676317cb4c8c009dab078c9144ec789ae02c621c80b09d4f06bc6e44ea190621364c9884149d2f033c5e94e95a83e611a72dc60930b12aee1bd8a5f89424c0a067c0cf2efd1d5636d946486db03441b692a286ff297c1fb87551b51033e55d80cf03c21b6c21e8dd51cb606cc26d9013297a466c10a86cb1d2a20c48d1837f325a1dc412b945d226e578c3408e9715f61c044ab88b31d3261e41bb84fd090612840fb98ab02ea0c1a74bc1b3042a2694a8797bf231d3a5674a8e969d3324840814e978366136c10a843d27223a3274ac1b309b6466ca5e81e1087a0ace36d8d0914de29c4159842912a6320c4ab830711664a3427e4e8d9a12040c24684bd05620d7480f8e5f89f6403a410cd591042351272dc0cf1cb62bec4a98955222223bc6174e5b819e2aec72c81e10db64d5472d8103091a254c4ab88b303ee05d49da8789190630fc1b58f7509f63d6a72dcabb019e375472c84d9036e20c41bf81e10db60dec27e84830942104cac8876b12a6255c45981f702ea4ed4acd81d09cb3254c4aa91111c89393e0f095e1300e05d432d97eb03a1392e70289529c8b34249ce8c2e941307845044abbaefe35d40678d531baa2da48e389552222502c6178e17106213640df841507360dfc4bf91c712c2227c0f086fb14e22aec57d89210c120da408184a10872320c11a837704ae38ec0648b4524b21e5c3d687309c771284a31814102ea01b413195da9c2f2da495b8cde9c2318241b491789c034acc6b24de5907e3592678c4bd2cf100160028cf0819f2f4c0678d20842f138c418912d0366085c4c386cb012a064494395e2983f06cc8cd9932942f04244104a13885a3002067c0cf2efd236e36585a0896b12d4684487b8f220c7a0e6c49119bd033e60f962b185e379426880cf239e126c0e640cf83be379436d8dd7191a2bec0678e01090612744a98957116607e406881028f1b03ec304834f86d20344c8640cf89a21b6c50b8a1319c2254cbb58f8901f618241b489550f76093c5fe990d29d223840d581ad019e0344065834f10f6236c3c64e018df63802646c4d126aa38446708ccf12a65dac3bb860312b61eec4b687f506aa0d7427e849d191938469aa84d10db61bec700849d1aca351408191a30eee0d7423080012c49380640d84d110da114454691a3009245aa6f2cde51bfb58ac6174deb981e10846004de5a46e342263dcd6518f6028a689d44d1a1131ee2648d08983f307c5e94ba588662e9260fcb6918f6307c21b8d12983f35d48e48c7b16d210dc3478c1f034a4c9404280fb15f531ee63d8d20957720c40df86f929fe639411885190d962aea6f0c95730dd31ee6ba91c918f5375e4288dd58df621b263dcd7509a22da437d8d53238e25548888dd7093637546f08c3118f632526f0d32901ea13441cb92150822126c23b945910da5dac64a8a4f105649243ce92f3078608d41bb81bb21ae0fbc0cd803d2dc1375e5b48d531aea471c4aa91110866300499480f52526256c4b68dd51aca5dac3dd89830666335c86b92bf199d37569958c2e9b6f10cc6704db381ba4a9a6bacd0908562da26b8d2cd185d328695a90b09927034424a81f890af133c42b4c7baed60e5c981837708e11ab6c3482988d571ab43554c75813a4b9a626c1e3121d2cc634f93d3219600f49254b2981364e8a561c60701f660bc514d113265110362158d0a865b071457d80710c0e378c7c993712ada4d3202ed79b0d2e1b8cbe3832d00ba09fe63d8c7480bb5e6c19687890f725f1c02e815502a613ec1bd87b504fe0a2420684ba90271ea463b42898512204c7ed82ef1c81204e17582ed1cf51036142828f1ba90a267468fef05d2) (ReplayFast.packedGroup 6 0x433246ec0a11105216e11a8b45104353dc18e47e98f6a16323adc2b30402024c0588d6100ea24ec3ad837d1a1210a4641475b893613f42558d610d3e354c6b28d450bf21ddca42981706ba320c28881028d2706d40ec44c1af2e057a159c093016258ac03a8d53036e1344c3c820101f2206c4df886d0de61a7c9258bf527a6174c01e819f315a004c1d081eb0822498c8c982b315f603ac069971704c261cc8df945d053612744be87350eb643c4398848103b64454a0e87070bbe2bac57e8e8a85671344208869f27a6420cacd420190d63582058cd2100ea354c1008afb012602c415980751aa62bec04986930c021fa40d98d09098246dc4c8896d0f8e0da454d9485190632646a247e994e21ab2349c85110d90ace670860103c23584a0487550206255c5388a6f1aca22cc80984db24c207940f3817505660c1c3e042018d26024c05880751aa608044288a7114de342470088fb1326337c4ae92730d021a7ca7e8d608fcf1c643c1469399c2024c058820100ea354c34987e709b635923f3c5fd0366085407a81130fce142c34694fd12aa24c441047e7919a3a32349c0931ac629ac53694ff19521036047938a840306cc26b98e5134a52f4c3c8069249a640c0c88ea110d902c66908c2f016201d450a8d52816334841008c2f012601d46a9840d1276103434f84c71a8a17e4a4287770d2202c41ae84531906040c66f8511846a2b5a206d1b31ac10bc606b848d0f520ac41ae82f111ba237c47c892f279e33c2100c9d100ea354c3708093081a2bec0698511182e18041c080fb295e132444b820119d622cc68f9913249514463f48d52881b34846b2886b012601d46a9840d1cb23582206c6e126aa10346b0870312ae25644598949124a171c3468d4502061ddc727837b14be337a206c5fd0bf2350a049c09317a50f0e003991a81272da403a8d5301262bec30080d31576216c1e184d3217606f433d88fd10d6103424e86930a221af438394d7255e175c17b9191060a1d847ac8f950fce3e4a288c85b07862aec47e886b09a642ec0de809300ea354c57d80d3081a1a4c08a866b058e1c2cb1a99071aca1f1c718991d1c2603ac0228de91f1e3c9c03780710a211a4e57e87d7299638c2206cafb1aa6034c530409390b60f0c55d88fd01ea472443580751aa61ad40498b6b169a27645b14093878601d442d8abb10d607a435a8dd309a642ec33d81a30cd647246a98ab90d7e1c1cc7d810b081a1a4c049856b1676011c02594d702c20dec1be9719123a1ea4b5e46938d26356255cc3c310b62aec26990bb0cd623f4385814d02962cec27e46939a8a1a4c55c4b3b80ea354c24d849d12fa0674b5e8b1f8f52040a587c4cf07012bf63e394a895772aec5b44a2981f628a4a574ac589920e0255dc3c310d635943a18c2e9573209458f4a15a5622bea4e9c98d132224ac49b973a90b72da467a83c310b6135c35c886b00ea354c6908d6513a62bec0698a61142a2bec6b283c300ea354c2508edd09fa58d41aa80371ab129863da80ef2302040a4e9c6b50f1635645308d4490b7216c5b449d183be078460b485b90b63484b4c8c2e90b733841e147e9a56230ba1e1c3c3161e2ecc3f491c907862c3c5d983c3161e2dfc5e880750dd21fa442d8ac517a9216e4e889d300ea216c5d24ab381a628aa4ecc4cb13b10f0e5b483c319e9247693a8c9087871fa48e483c316d1232e36686cf08f50f0e43687e900ea1ba46b083c3238e25548888d711a110f0e219807519be135424d91e3192a2acc15a82b71056216c1e1871b2e61216e2688397242a126c8f188312ed632549248a4f0f3a11c487d83c32c525a141f7804328d51fa66908d610fd2385c5e947e997a62da46b08cf500ea354c8e389571166171c4b0889f03c2040c2fe8abb15f6034c21c83691c76320a2e3c1e12ff90cce199834b0fe5106e0f1883f098e216a03ac075083637f46ba841b00ea4724617441b8fd24b3c03a86e510d6232cabf869f0e1617843068bd315f6106c6a281df03fe2474a3f85c71ab1247634894791a16356c0d792d488372bec34f86f3249606dc26893d3007a03e440d819f315a004c1d080a708361044419829b30e6120c24e8ab9099e247255ccc9d195d232e5e98d7516d21fa496780750dca21ac55c920b0e1618346a288cb15f601c426881ff0936478c1cb84fd023e486489083ef1cea4d4407d8dd09573473c4654a158866337a465c1df28a236dc5b5465983be4c1a03ac0751a4116f607a992481f3126c26880f88aab1554982433189ae13f2196c213000101d672288cb0fd21b9403a832d2afe1a7c57d870b09ee379496785e10c1a16f455c84a100d2359419888fb1a12351435686910eee114c6174331904a01a434f8ccf142a335c3bb99030f8a1964600432d96d201d44658e45020612846db88251676496c57e843300ea13dca5e87e9259e1b9421e8be7199e06fc8ed83310eee08548cd86cf00c60cb4306811c967710cc7228b3b17cd2bf662f8c0091971fa437280750906232cabf869f10d62bec38584f709f64b3c1b785e10c1a01a455c8c9d19c22bf4b8f990316ce3d52465c7e900ea120c72288cb161e2f545d98ca31d8d232e03a8e45090607844658d649c8b21ac3f44ca99a0e108466e4c9d86de034434f8b31a4964f4c0ba806d03e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212437186f30c5e109421b843516a226e459783971062137cbdb8be8825304ccc75812d025133ae3718697064a0c7405c97a499c306cc3304559836e5dac2e495e30ed215640ec4c9189be20aa647c6e30de618bc6478c90974b2e94bc24cdf81765e9266ed19907d6191a5f4c3970822095c12a915317d1212e425936099af10b4bc5496f8dc61a5c379862f29b64bbc4df979903d606ec4b74c5da4722ffcae9811c92df3174419896e97f310942168bf89437065466781df084a335c8cc8a1b19f9335e0ca95d50a0e1b8c325880719ee1ddc30393cd117e4faa667c42518252b1e2168acc8aa31ddc34885508f3310942168ac68b9f1b4c3cc85ce98db31b45b04cc582ea5782657d2a91bf5323e27081e910921b8c3178c8f24be2ffa654c1e9109249a499f976a99470f741ef9754991f1bcc371862f03d22124369857b0afa1384c7d8c8f0d2e320c980802326a6019487e923b193b2054bcc4c9183d2630a646d2950f05320e0cb89a682e706340b94933917a24ccc194c8198b614f48a94c7b89c606fc3c5992d226e0852636c0d30dc212b49514c5f8dea20ccc0a45dd821a17722f1c5770bc50c9e1938f2e895f12bc8ea44178382095420b4c5da1e2076c3984c4187723d42618c11f01f63a7257dcafb083a033a2f1c5e3267130be0c989a6985b11dc98c847c985317f46364bff97fe430a611c33d1ef12b5e56b8d24982f463c3cc4c0f89661ef25f4d0f1265d17962f28be92969300636081dd25152fd6317931122692fa69d2870297cf4aa4884451b8a3619323d5c7ab2a8d2f5689987b08e6f1cdc3854bd1821e06cc8eb86b500d22f425e9c6ed27912f4692180230322074a59dcb3b07e12e561cb91e308225b2490a82b723262e525d9c191047e0fba5d2c4871a512dfe22d846108292d3624f8b4c96d70bb47124a8b836a020c0ec44f39a3a5e7468d430d89d60c3446f867f095614bc54584f296d350540114b678dca487a1b6c49306da040a5b1c60d0af2561c130853b0ed64c4a5a6c2352bae2cee94483ee95fb19fc8c998c095d720fc0f091b711f6263466a827b19b12b5e47d8ce29313355c64589891a992aee6138bed1312309255cc69f2bde06dc418961b09c6640a4c4c77b1311297e0db88312c36138c50a82150ee2044c0348a5e8a231a7c2884a8ba6fa242a537c7ad2851124e249810294db0324bae45ff8bfe034caf341d78322075a535c5cd0239285e2f68a1693a71eec4e94a618dca18349724a4591f2113a521c1bf249128ae25b8f54932f044c4cb4a159062138caef4a139db63dc431c8f7a93a7274c8ff49d9893e4d0a4e9c4e10cfa4d4a075c03b2c3e03aa1fac01303624fe200fd1951c790036113800d003e08840cd83f4861f1c84187492f890e306a127c0ff0bea0d4c09f87f5049e01b4ba5449189d6124462749118d96083a39bc6c1041d12e60aa85b4896b2c6c547838116c112c62438ae086e31cdc3039898861f1c9c3ea42a3890e2d52091d737024507ce34f84e30d7208c4c96987d0f161b2c89b95e2839b15dc2f386e10f8e1bbc0f092b3107e274a01bc7c901fe5f3a002c91d000a10946844005861e001434f891d00ea06dc0e6837115f612d401b8c2f23925e746a9860101a60dd49d181d500da05d40a081f3112a121c8e8987f1a4500de0e6837115f60dd425a81b70d3e1f5c57e803723923d7c1c3945d03b20a8c7ce87771a2e12c46a3403795f60dd4618811f185212e461185f5006e03fc6a986171d9d12d62e58c2e86e3073443790830d3e57bc41881b7085a10d4b0d8c4124e62fa20e6c08515f621bc1b8924f039a5e121b8d785090e348210bc6e510a21c2a002c91d061e01d410b8371000a254c212895523a261fc685919d096a303a002c42500090dc610b891d084a341a10bc91d061e28544888afb06ea358474b895301a6255451591d101ea085c9348a12842f0dd44a9842d0db6034c4ab88b313b228ac07a895b12da25548e885fd182e3314c3f8d231b3a085c3dd837118b9085e5228a431b3a085c3dd86a1125e345a488ca15123a0c3c530895312aa474448891c91427284c927987f186124464a98961122229ac39e843518b929ae39e842d1486291460b8a5f198929866168a61086a3202530ca6b14da297c2168cdc94bf590433393b5013606dc8eb97bf0316042cb4a8023080a043c0354a15923a0c3c03a81df142a2bec52f8e970bfa2a2a52fd785090e124468f945b19b9285603a808493b3078424381f88aab077c2678554925f0d9cba1479b86d21e6a32bc83f0dde195a2e1c92f245504f63e485f501fe1fcc2e1813d0f4a4b5a002cceb000a341a4e8d82b0a6a504ca03495d8f7a3e5a497c66b2415247603a8d3091fb1ddc986430f80ea5e3c698430d8d8e36ec6df830f061a16da46fc4191bc60a6c14b906290a3138c0df88310dee185c118992d042a1b2c89b87090cfd01d603a8bd2856713ec7334201905a1052058c6a1013a5d9a049c779302d01d61008093016258ac03a8d5305662bec06985ff253e258444f94af185d1d6e37d9398856702c4049962b0eb621446f58851056602c2428c8511baa0802428c0b1012608043ad885119191d6eb158c2f01f20ace6898c7a84030acc1008cdf08423422100c093016258ac159820100ea354c3ad8afb28fe) (ReplayFast.packedGroup 6 0x127427e84310035154603b91c91841139e27385510e7b343456b8d668aa315442738b6d2c5630ca2a8c4e700ee34ca273c4e710de154439e8c371826301447d8c1a8e7b170439e8cc1104a06cc6779267098a263487387f724f201d23fbc05d0f72178456d8369290a49f467b8c9925311cf60d9869f08421fdc2148c452762326456685f79bbe33422e0cd110b271084673455189ce2dc4278cb51167e23ec5aa44e789ce21bc24e805d103601d47bd880f31da58ac59f44e790de12742738c1309e23dbc2658421180d13c627c8f5308420da455244e789a658ac7b78b7109962d42258c833252112b603481131bf1124e0c583992615124616382c9059a3c6ca0d8e24890f03bc3738fd487831e94199436d801217021b2d1fb11cd01de03b977486a746ac98b430d8fa62d9a151c5ed03e71ddc2c941d78a62228414c418397de10a460a4133a66e0a340e94077af5e060c275808503ae060c25b81df00ee1a7c09985f70dbe2b842588367086a4af421291d5157a24244858adb0346197432f88b3129224948f681752ed25d8c03683c115e1060e03b869f0bee060cabf9789054607cc84191af27a605d4036809d15750a8e0c18ccf00ee1a7c59493bc830704cc03b8b0115562ae41b640778bee04cc0eb830d06ca077c36f8353096e5df4418843716aa26ec4db82a306ce4af421a97a323aa589c484890b165e2d940d1865d0cbe06ac0d680f5020222cc4a4892523da060c43b888b00ee0f045ae809f21aa35a434e92dc87831a1c3bb93450aa10d96547992b15c10c361a9977d10620c340eb85f70de6323c35a81bf09c664b411892df042a1eec365878b18f603d433f870906ca0d9c9618d1d11fa34621b2cb5516ca2d7425685ed0f790c360998c4683af075c275808502660c340eb8365085a2b34927836d884a2b6a1b2d8611601075e216830d03ae472461b924f1809075e1868133085a13ac0eb919d199d075e5808c3714f6339c0eb84e6861b0c340ef85f70dbe10b4bbe8353086e137c34389bd167e0e5c25b8367249220ac0d1820323aa22f424190e72bb22cea1a9c43716e10c36bbe91c9191d075e2df8bd082670d9418685f706a60f040ef86df0d0e04cc275836d092213c4bc28483090e124c62c8a4d046a12dc9f58381117a230421b8d1b21ce226c471896d05461b9459d824f0d3e06dc1cd8d1d03ae18342bc89d11a3221c43038a6c89e35e14243843518c112460ef8491121d0f061a98ba506190d4e18685f70e7a077c343813306da20c426f976b0f765e14241849307820d4c1cb924f2822478c11a975b24a6232c27881eb05ee0fbc40382f902ea066c02591b50b7255ac5b04353896e4fac07d88c119ae238c0db8cb706a50f0626f812509d60e1c515436d884a077c36f8687085a04cc66084b72f0a4fac07d836d117a230445990e71136238c4b68435086e31545a88235070233f437283c103ea18f40648507049e2b1c681424f8f92093a1e0c48303be05d40f883c12e92181c67b473d861a1094688842d19ce0e5c0ef85f70dbe1a1cbc293eb092622f48738435169a322a2e0c57d10e10c362fb978919ea1cf460d81e1125e049436f86870de60d9493785c1086e0db495189091636034c459869f184e47b43728175084a304c0db88312ed201b44839765184a1ddc3038bc5061a18346154907886a2fb239ec365120e2ae436f890d03661a7c39e890911664aec8f6490d884a33ba483c907086e0a8a483d77d0dbe10dc27181bf106225fc21689bd167e2d5439e84ad03c2241c48692a306da24c444d896d0192034c5b086e510a204f45b292e516c6285420a8257073629ba5b1cb63142933d62168c85180a33d49278cce99eb3214647c437163532168e48c84979717d45e54c85a33a5df2563c60d23ed17de09980048b271f143fa8969126247442fb44b58b265752257c45f1dc904ce34b84b5095e4b1c09996412ef104ce25784b5258e04cc56344af8f7212d434b86e309d621bc64286150f16482c04284af10621a5c371862f0de606fc63d867e990b04cc623c437151d1cee2f4873a8a0b1414a694485890a311a3e0c4e30f8131ce173912e98db17a4984458f8602163a4fdc14313f530be3a7920297f30f8cb594be98dbe3cea5a5c69b185d00a6023802896932ca4a024b478d224de22e2c0213155137626e85c48b1b16142c64a1b8d42625a443c60719091e6633b908a8cab126cb14426d844609b22e5c74f329116862f78654896b13ac2d085cb010a12d45fc807f218d172e2d08133084a63c22d0c6e30d2e12d45d881b32ce21684be3979b23ae4c540ca818d18e618c22d0c4b5036604cc3308798896b04cc3dc8425086e2a1cbe3979b0c2a2d245a38887169512be6128c2b110e309a099c4eb024a21bc09984b5095e4b1c24885cb085a331c60281e1121d15663bc84ba895f12d40998425085a33bc660848703c20dd467086611826068c25744b5826613ac43787b90d2e18bc2ac84b489db1bcc967979d0b4112d6216842509d621bc099919d14363302099c4eb10de1a5c0998425086e2d545a882a303c20dd4636979d042e2d94bd48b1a826713ac437812519ae323c0998be9086e13b425a4cf1ac6a33da5f4c4eb024a21bc66b8c8f086e5e1458d413389d621bc66b86972f3a01a464e86971906)) (q (ReplayFast.packedGroup 6 0x9a496780750dbe06143e898ed184a209441947d1830a1a7cbce8069259e1b7cb1586ad0fa2209443848fb858e32bc02e88fb01de1ed44c48aab184e27d63d482b381a20dbc1594989858e58ac2538e3d195613e410948fb80ba1a7c16392cf2f3a23ec134c26919a20a8c66c48fb8d3e5e7496787b90bc223ec61286ab185523ee34f979d259e1ee42f08bb12c561ab43e886ab1a0623ec68e47d199ee23ec68c44f189e201d40ce881b0fa22cfc4bbc2c70f6a0614a348f1112df1ea45b047d1967e01d440d819d058e0614a348f0d094e13ec782836f151e482c3359213163513c602e82c70fa203bc53f87b506ba13c4a7382b289e301743e882c70f6a29fc0778b1b058e32bc4b784f11956135c8e481bf272208524b7ccaf094e13ec8e48e3929ba242e1da8e5c90a7389427d88f28fa301743e88a8e89e3537427884d326b51f4606882c7195e1a5c02e86e316364b3cbce885327ca5b1c9f393310fa21f7c27d8e25166a533c87b444983be4d7422488b10d4e324a475c16d2a15238e3d48d2c912f078432b44e580ee034406b8ae487b3067c1ec84e51acd1a9606e90e5036206d46d9458d81360df40b044e589ca16345b843518f520d422c6cce70b1a206c03a81df030a203c35289f5160255fc6ab46a5858e04940688ee71c661c8ca85458d99ce017458087b90bc20b1c2c98d5f0c1a355c3da87a90b19164e0ef80fd135a225444b93ef11661a9464944e789f60c6471044e580ee34da1ecc3d919ca2d046038077199a2894356859319850f660cf84e700ee34d461a8b6f2c56349c0f081b314f229dc16388e300ea1b7c0c29781101e49e426b98710e7a251410a94bd09ca5b246a588eb11724e441c583ad223a0f640fd871905a61ddc3c1903e91c7139c5b780771a6a30d453b8a790d36343c39ec1b32481139e273886f16e230dc2e2970089cf21bc61b962b16e10ace1598e7c833f139c0cf874319ce10cc0cf44f3899203ec56e4203899e06940ef90b50d4e2094864419f820613cc0cf84e7040601d49b68ce28b7b2adca3e4353819216f2101c19f09ce080c5b68ce31ace1cf434d83532c8210c4643435383be3494b49899306a62bfa439c17524ad080e27984e7033e21cc10184d1093a242c471420391c61a6c24e8203289a32fa101c1df104a133c210843118a64c141bb89931ea646ac1b48ad90405238e67288e32f0124361bd890891c710c464488a386ee2422439c4f3033e139c5b7944d121a2d3a279c19f10e5112626695f684ff18bc66f419f89ce21bc13f88e309ce13cc08180750d3e112492593d302ea01b401e819f02da228c497896f159a55fc49d8cd52c8e33424b7d279086224f48e8969315c2420c630492f836e1a7c24e84d1082a633420848a3a49605d403a86df1145112603a869f089224bc24e890f159a3304663957f127613345758cd508de334430a85f909ee1cd4847492f80ea24bc5668cc12afe24ec66a846f19a24e3c2fc863b2ef6185439a907a925f01d4487c1850dbe2094210880f15b629a449d98f8889301d40ef890f093a5444224490f903601d40ef8f7b26da33042668a3119363354bce977a89e7139c02e87b90bc2040c279890f159a20944868ae12d2620fc2638093131a263c55e923f12925174862882b15e1243e34f84f327a601b45f887b8921b1274268890b899e3dba279c05d09e617ae566842115b513ce371869f121613cc224c449198113ce412844919de131cafc85eb271a25dc681882b19e111260ef84cd089228c464d84f292171ee42f0849d06d2133c0498eea9147077c45181f69213127426884fc91c72cfc437810311c6242403a881b033a0614a3492791e1a24f424e91d12d262d52484c05d151d238e41288e3239a2d52471c1df2a2201d447e88e3161e2d82471c4d1093a1b8c34b94ed1d9625bc96788e316b923f62108b5084ff339c4378b7104fe23f403a81850d3e5c049e9806d160255fc49d9641131123f602e8b0084ff139c0ef81f309ce040c484970104fe355c9588d2884ff06dc37187b90d3e127426888fd09fa599c3088377003661cc631827f045d242634f979d259e357c5e58d4c920f22dc44d942291fb04940ff849d1861238e9f39772919734bc5e58d2a9147598c458445d88ba118c20a46578bce195a416c7af2be1139e273886f10da20b42198c04905b07142198ce72e2620b403a817d038a06748e48cc709ae228a416d1c9198e01744168acd19a213146ef485380ba1b8cbaa92ef24724b4c08e81b8905b135c35c96350f1606fc8cd82150de6047462e96e5105a4a3a3e5cadb11f62b8214cc7cb0bd203fcb2141f3aa2201d2096c7770d22181c4128853053214c40f98925025a154a3e2c60101a639e2355c8250f8a232c29886aa919720943778777053214c49eb4871901e20ce3bb8a6890571a443bb83b91075139e27381028aa31a6c0db927b23f220b43ff841489cf139c2a8886c8fef1a6cb0398b28aa315443fb882b10de1714602482b90de171461b8c1b104a20fc2628855131a439c93c807500ba1ee455585e11bbe024c612945d17d917160db84d70d5a2ec42e247f7967e15443fb8b1b037e135c10a8b7116aa20fc26291c5131a439c93c807500ba1ee4547990708621f1c1b4801b20b91fde03b8b588aa34724602855109a2) (q (ReplayFast.packedGroup 6 0x67c6b2869f27a62b8e8e18ba880c301d443584fb09ee120c24d84a100c21ed45d284a101de126c34f93d3301207440ec819107ce06d408188012b8602fc0948a9f15562bdc53b8ae32eae3a0a030c4a1093601d443584fb09ee120c0308ba582060304487c90f14d32f645c096991779243e0be831915562b84b4c8b0086330dbc0688ed7121e3882060ca6916e1018696786e50942126c379869f27a607449d381d90e165e741f383dd0bc2040ca4a84f100c24d8c18c80b91f620f4c1fd8d11182633bc9c68d0280c319c40948061174a02f406088010da65bfc5ea44f189e22c026b8c71729a1171631785c49ad310cc5fd4d658ca22ea25bccd3f16f1358e9a394c49ac32eb412a8b79810a2de26accd592c25356ea0e86d29ab30ab4152855d0ece44326a9c963183528c64b18ae087d71ed451883eb145522c630d98a290f7530c458477181ae179c85281531d21095635a8069239228540df84e3325a1294111876b0ee2095497994bd0faa0de411a965710f5351e34f93d29a8b0f7420a4b75885a2dd2684c0771a8a13ac4378d091a8e353e9278d4b884a2eda6a3c0772f19342603b84eb09062ef469f923086a3342467e8cf706a2340a511c6010f52288a6a2c0771a8710dc5884d3f8d3e4e8a581c07702622c0a67ac0011bcd0be63cb82f919ea1ec269dc1a50d1e4c9246ac8d508752d3e2d38b4e9a731e448c142ff8f2e0bfc3a98b129a6f48143264d358286549a693c72303dd348eb5887b0961f34e45874d218022513a68fcdab1b6a0b7c6bb4d179c2a39dc31c8e7e9a273f6c73d82d32045343e7c58e249a170a54bfb4cdf99be3772683c76b311d33d638a87172b6a0982678c00722f9339616382c094b70114391819914b50bf605c82fd2891337e71281271d39335e16380e8999f193403a4c93a83a1f5c8c893471925333612382450e2e51ca65fc6bf26ed32de36093c2993700ecb454c938ed217625e8cbd122e5323e1e790849913181c69d43138626636c1358df0851f32247ed828f1be1322614182851c050b5680f8fd705aa41e263dc25f04ba1c54003824898bb097412f80112b8930d675582d51d7930c68408fd905da39e2603c6e725292fc616382be97a31be4c944bcf88ea200c1d747d18fa20ab25d8c045009a16e25d2c0bf02364504030c06102352dee179879d16252dbe3ce8b6b85ee50da5b1c2fd2329052e02c814a969f054c18880ee95d31824574430b8ea60c2caf4414b8296029a574c5fd0c062ba229cc69d2ea614e42b54b4187fe094a342c8492ebd153e342854e96631e842ef853d2e5d2c7e3e38ad8961f55d469f85f91a9d2bd62fc8af495f306547724aeb81f6042454e4ae58eee2dea56cc7c9179d2b5e0818acb8f522f224bbcb1f1aa90f56163897707a92b1e0df841130f24364031821495774ea41f383e9058e1ed455d954d0a460b1c3da817d12de2c6c5aa84c7213218e48484abb94f6035c5364ab79a36131c6134aa5858e1ed44b78b1b16aa131c7414a7b9a362d84b4c8c2694f3017424d82c707ce29e4206987d04264cb44004a79a97a0b1c0cd88e900120af44004a7781a2035c57b4a6d9c1a38a431c8e3283af1bbc58d8b5d16ca541cb2a81d68f4f2c6c5aa81df2d2620fc26387a6945728acb094a69951e2c6c5aa836f098e64ba518d5d51457167c3dc4a25a496638c8ec484f8e321c9c3d8479f8f3e213a4c4cee710723b824bbc49b042525167a78f61059a38ca3f1c0770dc234b2200c08518410f563f183d505921002291c0011dc509ee41f827b131a148a487c7230a4923ee34f93f491730664c4096d690e300047bb485385be3c6a419cf7716d63c6a3e8c03b272d067e0cf81f308921f4443647fd858200023e8c1c510de1f4402e87fc8fa321bc0e287d10ffb067403a817d1db51f4616381c50fa248e49b18caf0d2e1b8c1638f1b1c4a0bb47c58f770f2e4c443d847d1858e32bc34b86e30c5e1bccbaa917b2d8e1ff49988fd526de32aa254c5b50b661b3c5ea444983e6067c22482c7095213ec03a817d038a06741ae8ed6889311240cf8ce3058e12a427d84a70de61b8c34b805d195e1ee43e884870632119c47a47d18c5e0b1c80288f308ca17169888bd48b27166c3da4449886607ca201c403048a01240e843d9858e129a159c1b121c907ce0f9886c84d324f44a291d1117252b442a41f387b2067c437826903e61a7c16384490b8a164c159893b0f6a539c66a8cd101ae11bc2fc940119b2185474493c7213d0ace16380ef29ce1ed415982c701de206c56590b901ae3a4a2c9c2c700ba32bc07787b50b262b322e2c4490d3e1b94967979d0e16178466886ab19b11126224936d00e9112622482c700ba32bc07787b50b262bdc06b87a91cfa390c25384fb10020ed42308e708b27034442944498d3e1b9438585e12f3a4b3cabf844909e32be43558af088931a7c372870b0bc25e74068844906de164c5988d0283e72cfc0f984f100ea067440d897689e307cc163805d01de1ed44b782b3151d07ce0ef81f30d2e0174372870b2f3a1784547859316c909a62788269180a58ac2e28cc110522364663426984d223ec16387b500ea061440d87d131da309c06b87a91e22281474947d1858e58ac25385c5121e0494068880f01de39fa134c8fb0d3e0b1cabf92cf2f3a) (ReplayFast.packedGroup 6 0x14246384121a12e41643d4836b18ed030602e80750c52374c30d957f24164b3c0068041020603041018d5281831a0433387a701820e2cb644041a41619ac30d86e50d6a208c08582111a6a0104090412d90d61bec241812d08922f6443584830df604b422484fb00c22ea45718a9f13ae10c42198b91162202840f986ad178e2f245c086910eee60642298075177a1b8c634849d01de2b5cb748102825b21ac0968bd9025a1284435848302062c0414687b501de27d46ab428d8942040c435812d160203441b784fb00c24b3c1bc8d2124fe3882096c4a109f60f4c0818a9f025a1ed40778ad72dd22f22096c3d309ee13ec43584a109362ef40818a9f06de105c588842b176e20fc4eb89d500c21b949678d21051a2f1c93f8075025a243c5e690cb0c1a15e4976441793ae2754c818b81098e07cc3da8ad720b507ce34f86e5259e5e7438585e103e50f4e25084fb07a61ed4077810314ee537c57b97571c5d0f4e250849b09f6018496783791a4249fc0818a3106de03447104379a59e1b94250886b09f6018434f979d0e16178408184f106de034471084e7136a2c32145d2cf0dca1a5c4d397552baa4a3cbce80a527ca155c3fd828a851b02ac379862f0d2e327464180a500b65c9c9cb83e907ce5d520f9cbd9178e1aac5e640ed81da3d820ebc8fd167d018668481d703e6168468481d703e60a340308b79161610ac6b0428d90de07ce0eb806109ee13ec435805d07a62c446b2849b094207cc56b87b52d7a23a40b0861d051a0de453c810283e72c446e9861b241605840af80e5094e07cc2158bb687a7017434f93a32afe24ec9e9873515c6128424d837997022b5c3da8bbd217a5c545ec4351800a3afc2b6420382fa080a0ebc3d3038a075c0308d0910de0d441bc85c3239207a42708cad298a2cdc24f8c9f0f6a4d1c47196bd07ba4e021bcc379010a35a21bcc49f193e0de43da88e32d7a0f740428439085627944f18c1d17c2302406b88312ed6137c20b93a11c5d106e4748e2e86f3482c3359249010a10ac604435180c2075c1e9886f038a1bcc25184a506a21ad412a841b164a0de411a82a511065c940de821502be083c43287090c3a236a20dc1c512250f4e68481d706a234fc5ac435183ae0184684840084d302145fd843117c1075e03086fb090613dc27d886b00ba067c6e984a103ae0714134800d021622c43da81031162017403a817d0942126c53c82130a45003638e872f102e0032134c1d70df6120c435819f0942126c030805d00ea13ec27b817d0dbe374c37d8483033e09a41a88c3728ae34a21a8c1030f6a071453d8abb0f525af44748c3a84d31bec0cf861b241605840af81f3085633bc60996991a21075e030886b09f613dc0eb8d3f0d6a017403a86df0df6120c0cf849b04d209ee5b08b5516e2225c5b242699a7e374c45889b90215075e37d848310d6067c250806109ee13ec24d81d700ba01d41348d47005218740b0815f016a4cb4023853880531ed458d8b6102062d545b88b5d0eee035c3d48509098e2a942fc9091212e00a484a42698906018427b84fb0df621ac0cf849b0942075c02e807504d205840af8be5265a103402383512ea62c6c5b08b5516e22d940ef827a86a3058402286fb0906067c25087b509364e54ade825d0f12268c8e98bdf07a509a62f087090c2a18741348b1b16c22d745b2965528ee153a134c48303a207640ba81a302060d441348d571a9a357ca4a854e84d31b7c1348c251a3234f46a081df0cad09a641486df0d5630ac6a88d1d097e035c134947c83af017403a886b1ba61bec0cf861b241655fc967816102be075c0f9c66b0cd261e4b6484190732018c6d941d796e21a0433386290183541c58d8b5503ae59542bc841a80c3030468480611785030606080611a121bec24181f30892128c8ce91c9166d07ce06080611a1234fc1b881f315cd0dc624f886f14aa2d6426e983e83e7030469f80611a12120c0f98b591a2a10ac0f08cf326f6328c00283690dbe05f44c581f7107222d445b8925115a25044b6837117d234ac28397531a5e17d4bf241f380c221ba060c0c100c234240f985a1973a10cc2108b0b1a8e2eb20f9c0c100c2342437986fb0906112420984a31996308421084310866077c6798c6716b254440db883109be5dac002845d096243f431786e30b9d07063bb85a0818334240308bc300c2342457380c100c2342421581c110f630820e0c49f14b229544378cf3193e0dbc924839709be5dac06881c1070a07cc71093a11dad21ee06080611a12345456192b11a564b3c696431990f607e2060c0611a12120c6108b5903be1a7c32081d127a600140ba8cf30dbe22ea030c6fb090621ac03080c1033e34fc6b240c180c221ac2418d3f093612840608b1117b22ef4081842b104a2edc4af91da83e707246ed40c180c221ac27d84f701821284081842b093607cc5708963160107ce25081031a7e03441b78ddb1c42072403880ef1dae0c6496783dd032e33dc6588ac68183018469f886b16e2128424d80611a7e120c412810311b22d52030c86b0df6120c0f98061033e3592030c1f300c21ee42f0886b09ee120c24d84a1020603045348ba5186e2c040688a28974b20943a188d9183507ce030869710d61bec24181c527a619040f98ae280c321ac37d848300c2)))) (q (q (ReplayFast.packedGroup 6 0x3cf217ac0b3162202cc24d8bbd2e9a00345eb94c90d1642dc5e48bc719ba01d212ad491231102ce25081030166126c5aa84a109d60ec412a8b1b09b6084c158835d09f6403c25e8b5126f61f041ef83dd07b6099c80d8ef51f5e10ec8b683d684ab02cc0068b6d09362d54346848330de2554888939d16a21364261835d325d02ce12a80b305ea13dc27d84830936128436d91c712ae22cc37b833700ea0d44a8f8213310a56441a64351893612841c286e706f20d440ee81e10b8a519c60d43518dce120c0fb81f902ea032414590050f6208841f494f506a21ca4085834c870b1ed41bc82131836171c613437980022c3448083291f050cde21580e103ba07849168c1a85eb02cc37b8483066e01d431781a503be1a3c36d84a10936120c27d91c7264a25544ab80f5222222cc9e597c503f205d4064815d06e21b9c17a9119310a147217ac6e7019264dc802859f05e90dc6a058d1a86a30fa41f383db12990d362158c12866f077c5ab40b3801a126c69282b106ba128427b84fb01663cf41098c328167003424d8d25056207842508483034a4b6ca0584c30d4e22f405988b300ea5f140fc8d55019233743738d490eee37246ae97b529220c0cba38f4884d31ed413442f587d2193a134c35d04310956250810304d2003417a869504aa126c57f8ae129fa437c2e342f5894209542c287b501de120c4fa42978d32146a145c6e72f7509562508255020509ee303807112922494456827a84ab09541458269951e126c006826916d90a2e145849b001a120c57f8ae10db61a3c8e381e112ae2564459892501c207dc03a8cdd0dce2bc43018777051b0cdc0e4922130590a2e24180d106de13ec1458609238e2e9c4b081c925050a2e0688e210942126c0068d252b7a540213dcb47110d09a64908b5484ab128424d800d0206080e6aa8af71242346a096c109025907065e68a9f178e07045884097836e064404b41e3adc235620ebc6971a6104b629886910de206bc41386af21dd03065e680771a5d029661080771701019e66881c119b1018650b936b2395017e29584a880b7029402d805f21f900360068437001a019c03b8b10801b00345e18067001a018404fcb590866332a030c067013e0184096800d184221bc12a983e80c3078c0eb8067001a01840f083711a290186006886f15ce01840608005194610ac9bd8cf2818301b4241817d1316030441c81a3035210e46798c67106228542718d4505360a5c1b48f0083c7027c0068c2083af019c096c00d16b10486344817d0395027e04f843700ce027c0ff8b02813f00345e18067001a018424181df013e2d6434a8351034a021403687b902421f8c25791eb0abe5d42090d2cf08be0a2a04fc00d010a0034096849f193e048442481df00ce018403686f309062d640d280c1000a1a5c37183eb1faa027c3718697227618bc37992cf193a029402d805f2e4e43f443183850fbd04b6096800d010904b609081df001a07fc033806100da120c5ac81a5018200140968d1503c62b9a096c6e30d2e44ec31792cf193a3484052801300b6017c0f7893921fa15ec91d40c18d1216ac0be84f480cf019c00684a310de4674060807716ea04c4060c0c100c2026c033800d0906128cc0e809b0df6067c8ce82688183019c006806100da120c251886f233a075c5e18ae7184234b40ef8601120e4a92033c00d00c2019c03b812d01360274abf80c1010a1e24040809d266e27544eb8bc7217a2f245c085f9294e4272096c06700ee00344378203025a2e0413d92df1a9509ee03b89d713aa1a7c3858b49086a2e42101c06700ee0034437869f025a2e0410b8d4a825b019c03b8a9f001a21bc241812d093e31345de412d80ee353c2524067801a0184033809b013a31945e180612afe030404e9337001a001404e809b0f12296452a84011a5634b4a53893e80cf00345e1800d15ce019c24f8c9f025a238c3f48d2c825b00340908ae700ce4674610924f19e606bc34f806100da5e749678d2f1a561a443bb871080cf00340908ae70d3e01843798d15094a080c0d9812d1a5a034c300827b0e6e1c2ca7c86bb0d824b7c97a886510ce019c7458e4706d20cf473182f51ca909ee5738a5514b21a7c5a4970b18ce1de41b98ab919e60e1cacc9548840700345738c2103ae078e9588d2c83af0034573812d8d3e5e7496788ca8243003443740c1aafe027457c409f91c613947174041955201dc5484029ae26075a006c86b00c21bec241812d00ba01d4006844900522ea45e4843330320d345884029aafe3592006c86b00522f6401484a1093604b402e807510d6374c27d84f700c2120c00687b50206355c06b87a900822dc40be841b1dc5010604d809d19161e242ac8c6e801b1a1c036957f001a01046948b71186e07840be81a509ea16aa014c4a1093604b402e807510d6374c27d84f700c2120c0148bbd020603043da8ad702422c440f1809f03e710e45c841e3a66e42f47c640c193aa20940208b8103c61152014c4a1093604b402e807510d6374c27d84f700c201b424180c10f6a040c09081f30052027c4b18b55087231820f9c05d001a128408180750dbe126c35a810b14f209ec01f817d07a900a653d802902fa591c61296991a31048604d808f013a1e242938559024207cc5319903156d07ce3d48c6f2142) (q (ReplayFast.packedGroup 6 0x1e4418e40e19baa0cb406784a90f820e22067c32d1baa136c05980e10d2a033c3f88ae0819f033c101c42b15b5033e0f0843d238e256c4b689571166255447c86db0df620c40df84150716040c158835d091a171c22b81f7019e080c41e817523325644b398af0871310e42b740e1865a038421c8abc81c3375426d80b307121fc4070843908563122070cdd509b602cc3f88213297a0e248e38957116601dc21f8227075e1ffc38c872d2c5a53fc991938902261b04367821523fa19ac90b891d235a0382196cdd5065a2a3c254c4db095113763e08dd4865b375426d80b30fd20cb426e86950fe22a2226ec4db0fe22d0c2148b22865b37543f484db016610f45478695297a084c26e843f065a12341d7884f1eed1fc66568d6326851fa65478389942a136c34a83888fc702dc69346378c6e51a22b6c2e70ad91e9e05989aa8e2302cca9d46dd816658fa362c0b32bb11b0e0928c8887b302cc1ec44498166112235dc0b317651abe05997048d5b02cc19846a797b633c234ac0b32f95172e05985ca8d2302ccb3b468b8166478a344c0b30d8519ce05992fa87e702cc1f943f781660fda1f8c0b307e10fbe05983ee894f02cc25344a38166128a32bc0b3230918c6059967c8bcb02cc89f449f893e2e5209ec3690279178e31881988ba302cc42d45038a0632022e7c60b13a1170e1aa8bea86ff02cc1bf43c987620f220c4d1af0311009601285da84c702cc13145ab81664c0a2d0c0b316750fd631a83f48af702cc4a841db909a076a0e7c1cf2b6515b68288c72857702cc15d455f816636b22abc0b32205153e0598da88a871be46544539a44a305a293c6d90bc914763038bc48a371cb440244f58ce617421f4d1c712b222b4492895721ce255434786eb0c061ddcc4c83e889e310e462a44e7816608fc1fb8043063513962148b2e89bb30e42148b32827303440df84d712c2227c4ab88b323b608540ee80f503ea072409c44af86d21b12252c609094912a605997c0894b0da424944a186d22a3a0dec4d3046a0ddc44197250379126e07a91a72e49124e3fa87f30ee61e9415695cf064906f60de935288bf1b6c068860914a51156c9783ff1e5d0186084806088a725a43f840978d42025a21ac95b12da4afa20dc0011f05105e30187770d061b6c9fd95610cbe0fae2a6863930590fa6314817d17d2251c2a181ca87cf2e040be8b1a87bf06cc940409181224e521eec1b703160e64c5443db89f640121eac1b311da4d8c0e843d380d2047403183d2865b0b1c19643d3b0f2632420c40b381660daa1c2c4d7081a26921b5c00d10d90d5e78190610c7241b217ac225288a261a14dc5f10f9228ba067c0e1019d0a2ea6682ac81c3078407041fd9062138c249912d183d07ee67b8d030bc633f20afc195051502ce0598151801a21d2059c4a1020600340a88bd70d1a275c4ea80b3094207ec5db815f1702136c80981b3042a1b44c5986610cd21a8403a8869178e1b5c3dd81fd0c061bfc4ad842912da2e4495f939b06de2a7a0afc4fb09362ef40068bd70d1a2edc74a8a9f035e209c250842917224ed404d807f07ce5c9403a888302be055c31486d7002250542f0918d0dfe2f1c3078955247a2f320fdc15113ae275405984d92bba20c40db8d4507b60e641368b8103f62a7c9aa93b50f120d5c5c8426d836e13648cd83070f8107ee0068bd70d1a126c5de8e05308d054614d80b30936120c1c2840d02a207ec5268a4919de53fc60d835108524ed463041fb82a202cc1c2829b06d60784206868d0db6128424d848309f609b49da809b02ea0f9cb92992502be03242f0931d03f509b627b89fd03660854109826d022601a4a7f822105ea28021b5c0b3070a0a6c241835130364ed42ac878909f60d747ad415181660e1414d868d0db6120c26c935514be577441881b71a8a0f6c9da81d109f605440ef83d282a31e246128be317da180c1b59063303e3f240a882ed1cc90f4e3c486db30de622c4ab84bb11663d6c79182df03f10e1614d80b30936120c1e9838507aa404c0d981dd0cc201d41ee8ae101a21824af343dd8166126c14d848307a60e141ea81b30942233426d892115b60ac41ae84bd1cbd0e161c2868d124260dcc3743d3853602cc250849b09b257744188359036e35141ed83d307aa404c8cd992d25be085436781d124fe13eca8f8063023a200486083d78b9a49121eacaab1242306a1e9c0b32bba0e2c14d849b09060e144a989550562130c522438583be1b6c57080d10db90d5e27d988a8537003453a8a7301660a6c20694ff18660d5c27d800d06f24ed404d800d1a1a06bc24d8d2509420f9cb928883324a057c0089415231a183c6a48dc91ab90de66868429190d0d5e00680b309b24d5441881b71a8a35249da84fb0eee321c3c4836b1eb50a6e006849b1a4a078453a8a7309062bfc068836f053630cc26d901303661b4410a866101ea62cc03a86690d421b7c4348d490f761ddc30387f512d625c4459889d03f64ecc09d429b801a2bfc068849b1a4a0784241829b1a1a4e7445e88b3247e2c640fc429b801a2bfc1b780d12bba0d641ef83dd09f646bc0e894df0d4203b414d8c9a86a305d40ca93cb034201d219bc42917690bd615883572a2e09ac7fb40b38942040c05982f51702136c24d8bbd0942084c158835d09f6) (ReplayFast.packedGroup 6 0x6cc10a901303ce0794b1583d5272210fc1d7884f3296040a0eec0cf0366198403a90b712b625b44b0889f1baa136c05984fd06aa085407a90130da2017c2f98609027e01b49d390eb10d21eec95f8cf68297033c0d98dd509b6085480981e703ca1b4436781dd0d82017cb15891b021e044cab180690ace56c41d38553091618dc03a856f06f659c43fb809b02960dcc28c84dd0c0627e22b3c1b30cc208dc2e6451992361e2428c856713450dce067805f1baa136c1b981b3042a044c03490130da2558c48d81e703ca196a1b9c1b3042a044c034891b01364ed4b8f83728cb71e2432d8221134627ca32dd24304e2315231bc4a709fa05241be81d908061a6c40d83be8be706cc330823715b617360d98215081a265a2b7c0cf03661b6c0ec81d10d0205d4a904521845e14846c1826b1b0d061e0c391f48acf00fcbde45218f12457ca848a1a8a3306cc8eb891b03b207443c4869b04e227dc12e84f1800e004c2f14373842a042c0249724865b10a40498adc855b1be48f089112de509b6c4f913900923c2211bc2270e3a0884397881707e1087639093490e2107f63e58b0080bf033c0d984d723b661e435c82151baa1fdc03a805f237a56c209cc6090acd017e10e80cf0366135c10a91db0da237549b987c123365774258813907a617341ac8063218258ac3ec945d30f21ae43fb80f50d961be405986ad2f7e07f41aa856f05221c6c55987b107aa017c6558a06843b033c6ea95dd23b61b449b984d703661f04258813930f21ae410a87f700ea51741ac806310621b3c8cd94bd2c561bec10e83ad223a42e4ad8872d0a360614136946f2a16012c873920912ae2ba482f421d819e3754aee91db0da24dcc26b81b30f8212c409c9879134207f209cc1b309ae08548ed962b070a463ca8740cfaefe033c2198138819f033c09c9711239204e421980cf02725c446ea80cf082604e410e8acd26e61eec27885190ade4dec36d91c712ae22cc11b82ad23b60cb436081e7310245bc97887d929ea0c6a196c56f23b6079488e86c103ca463cbfd897507590ab6067821d02723754566860908264dcc3dd84f10a3215bc9bd86db238e255c459823712b625b4373832d22de05b4b7e81990c8e1c6439094f501ce00f43c18325055a1e943f987ed06e612ea196c0cf043a04e46ea8acd0c12104c9b987bb09e2146436d91c712ae22cc11b80cf0dce1be46ea841326e64dec29c856f09b606fc418897f0272087429087d5094207740f281e7223a1f64196456f86ee1f02290c7210f9e2ffc1d6432d8dce193c2808521004644b4347985b22720cb418e4237882620c40df84db090613ec35c91db0f8252f410a919b26f644b40ee84b1075a04744d781f70e32146cb4b8175046e1e0cac1864e8a33471c4ab88b302061b6c5048cc689e3471c4ad896d00ea32cc70890b8827304e428c44a18c5e4cd209cd1c909e223f45aa80cf0272104c9b987bb043a13c42b786db03c2122c547841d16c2254c4ab895b116625b4af0817523322d7425092be8adf01d40c2863712cd04e609c8b708aa7061436d81a12bc1149e25887d4843b1bec10e88748a33033c01444dd9efe0fec7b3421d819e00a40678dd5043a136c20986fb106208c496f992d2392557cc7287bb0a3203d426e92b71a3a149c68d44dd99b2149c66a421d843a2d4421084f0843b13c40678dd509b6104c37c86fb037e20c411892df325a557cc7286cb0a32154c26e8b610ade1a6410e92eb27e115be07a87bb0db644dc33f86810dfe255449894b316c9137603a84dd21d2417a2a9c5fd0be22d7a28cd8e500d206fc4bf8bc12abe043c36786cb239252f437c8db30a3244dc33f86a30a4216e4904879113fe543a278c0cf167d13962458d1489bb1b6c37d807528e218dc9d644a98f8e132c6529074894b13f41be8c6a892701dc633445780ee34b21ccc07719e50d3e05997dc865b032494b8aec84036214a8f9372819f033cbbf416f8736080209cc6db172e2d5208ad11b22e9038607f85f30db60d3a067cdd50166033c30480e1022a290c1968377046a1d544b0895b113e25b40b74115819e0da46ea84db073203841bb80cf022a02cc11a875512aa23844b0889f12b625b409c868f0c12049424d849321861eec36e81750f9210ac6778d0303c2515467e90d72d36093e9a88882827318240928b5509422d4425e84a509363b0c12787bb06920d0c5b28ffd1662403a08ac4db0eaa256c4b68961113e08d41bb80b30272136c0df84b1106210541cd9879046a0ddc09280b3137a115c25287170f761f245fb8d9d16ca1d3c87f811509ce49521ccc4dd065b06f417ac42b09e106f62728b5082df0da424d89d3092504e61b4860909261eecac88d9d108e03d4aab93f702dd03866ea80cf09b602cc36d875501c206f409c87f1040710ac677413982060dbc09c41bd89b602cc3f88b5481c33a64067c0cf065a471c4ac88ad124a25243478dd509b602cc25480e1046a080c17a842b1336267456889d910923f7c0de82b728da0e7c0368773282e2b4c301989b0aa6072c32d81751076201c1fb42f594862b82101c20303c210f426d823506ee02cc41881bf30f2105489684b107320e6c4d084570e2e57c43a38a6f0e9e0ab457b86910bfa05d401e946305ea032492c44578e620e2690395910f3a))) (q (ReplayFast.packedGroup 6 0x46ec0518acd006701d48de803300ea059c85b89552222077c0519233198100ce03a90b712b2249405180af26aa00cc0c28390806702bc019890d00ea059c85b89571166028c34186fb27c24f2c241886d2db65dac1ac837d3122100c7c581028723206c3418175276a074403683910c7233442ac97fe87231e2413a8f9e815f01d40b380af1fc64f8a057c07502ce42dc4ab90e7014600cc21e86830db60e4431e84ff167e28740574391814601d40be8b3e840b0decb6d41678146059c02f839082cf059c9aa80a300ea1a0c02f86db31da08140c2863f21ce255c1a9c6fd1849081602f8c0482cf028c03a805f31da32cc58d414ba4662d42051c07502ce42dc4aa9111259a00cc051807502962b6a0b3c0a30409052e3ad83530296077c0b384c915b50d4e34186db0696439c6f0434b81660e5c2689219087e1a2a102c05f1555052e02f8a811966201c3af842b154d028e6eb803300ea1a0c1a990b712aa444422180a30163077c10240a380ea0d4c85b89552222077c91980b30db601d434190b712ae439c1f385bf081a154c4ad896d12b2249428284d5014613f41aa8c5514724a6414d8d03021a02c467b878902960d2c751450598ae1de41b1829b1a0a14143dd87d3257e259463a8cf88a0b28fc08690d30a0a33e430785bd19fd110e0198dd70ade154c03a8353216e255488881df246601d41d8843d08862d4c51d8a3d015d15be03a8353216e255488881df2466154c2b3c2f516a1154e26880b324321a2c03a8683216e255c87386db072e10fe56085a086a702cc37d835306fa5b6a1a9c5530b7e1034059835300ea017c36d89dd182a277c4f08bdd087e13543dd87c909fa4f64606867926ce17722a9c353082d110e26a869486a701d402f86db01f20d4c1cb86830e02255c87385a1169a195464a89ee86a7017c6488bef08722c72102d3b50d2a05d425593e106a608121cec0b3073910fe4f089df0ef20d8c14d814b181a302c08680b1a1ae02c220bc05f07d10f9e11382210b410e469648c0482cf4a4ca138a8681b32d449328cc0806701d401980d9237a331a06ccdd50066059c06c8ae100ea42dc4aa911103be0e449198cee872301d485b895b12da1bec26c93550b561a541aa837b0f121b6c6308d190ab2040c95f985d1f020d2c00093911d45059e1c8807500660ec45238a4b16aa02be0b380ae872300cc06cc05f183500ce03a8dd501b200cc1c88553216e255c4ad896d12b22494459881b159a0f9c85b895522224e742a98cc087cf104c341883109b24d5443487bb19a21ddc30192bf06aa13f424193cb02ea4ed40e8878900da4fa47cf4391806603640f0807500be2aac6028185091610c44e1932117da03242f0858c8067036403a837f0aa600cc59f437f80be2c6c95b8c0481b30e4403a90b712aa44449ce80d91baa0dfc56d8dd501b20e441bf80b309b20f9c2468103150a0d6426c8abd0ef2073cbf043e780ea42dc4aa895711662564492911103c20d449e583e72eca2bc4261841687cf0d4455e8779016646bc7ba86a10f110dfe03a90b712aa44449ce8959124a255c87380b303c20dfc1f3848d0206142c1bd8cf709fa1ddc30185bd095633f410293fb01ca03d44d8989a87cf42dc4aa9111273a02cc1a893b530361e2494c8f7486ff1bec26c83590b561a541bd91ad016601d41a881d106fe566c9a48a12872303646ea805f155601d402f86db0722304c41383e70a163094c16880708522fb404d82352bb608743f3871087cf017c60980b302061234158835d08522fb41be900d2b7a4e44c9243918166017c36d86fb09b24d542d5869517c61e241aa837b184a040c30196250536123483f87a91856183c61340d980ea0f9c1c88a8f006742dc4ab90e71166255488881e10c521b6c3758cb325262d5c994991917d2110c24680330e821adc2c580d9112624640b3850e872337541f38075216e2554888939d072202ccbe08103016610fa1f3c05f07ce2aaa1f4c34d16350f9e05981e100ea017c36d83e7163610e465991c7086a2fb4403895706f608d445983f707e207d40b6819b019200244e084e6872312ac26c929316a1069e1e78ed2815f42dc4ac88ad12ae439c45989552222077c341817d19660694994991917d210ac21c80ae82cf32cc41b83e8815f20240e581a7015e6274019888b115e21dc1c88166850f1de4143443f898610fa28cc0f5267a184c3d09057065640aa21fc48d06ba30fa21ac1e1235a2d5a1efc4a10a7a4ab21d3c1b317310dce245841c83cb466c9f9821483bb208419241a18db607dc0d08afa82971bf4301877b124d033e08986b080bf5dfc0a58dd500be033cb1581dd03ca0dcc03a83a70842289a1d3c1b320261b0426d87f704290dce0c284212642182456841e58296033cb1581b303ca283c330823683cb052c067962b198e07740a580cf1baa136c80986d12c5602cc27e8355149a0f7c33486a110d21eec5708d19086a1d520eec14b019e375426d81dd0ace1084b158a0f2c56173466341dd819e06cc6ea84db042a044c034814b00be58ac5138ce90b9a282c2f88cb500ea0614990414b819e06cc6ea84db042a404c36086db029656c42a9848b00ea1a6c3fb973928c230020a5cdd5019e052c0d984db042a404c368805f016613f40ee81e50036558ca8c41e589b6) (q (ReplayFast.packedGroup 6 0x17c58d8921020610e400d842b0b56304a0a0c6f70c62136441895e306b25da488f876f0c5a14fa065c953016318243bb93cd12b101ce34781a519f5013e01980730d36032c0278ae10162331c070c421086233bcb208c6081631a34c378955222202c4070842918c1032e01980730d1a1b6c02791b330de25544ab911111664e7406586e716022b6c26c92c7159a33142a840cb8d1a61bc4aa9111273a2564492894912ae22cc019869b0c5e1b6c37d80e1019603dc6608cf70eee180caf0817527a103de03e886c81c31a34c378959124a25244aa911100661b9c325819501624b1c320880723324a64036883b115633da027c03300e6017c36d8aab13d2013c612869b06a61ddc3018959129224949e88195180a10842188c132c822fb2065c6472e72013a039c0e101ee2b845aa8203034a10cc663895312aa444499480f5252612ac4ac88ad124a255c459868d00661b9c36d80731a3210e40658c612136072c1be80c900da056c30789831a3903de02f8c1b01c31a34070986f12aa4444a0580f680e71a648cc85150c8e18640ba807281ef0384346986f12aa44449ce895b12da2564492894912ae22cc0f08dd50dee00cc37386db16a22a3c26c80f708262cfcac8848b2bc21eec0fc8175019246645ae87770c064f443f684310cd65b243d28b2f0a725ed429340f78d1a61bc4aa9111273a2d4426c803301ee1a648cc85150c8e186440a83e524c610442b4856b0ece582a07bc68d30de256449281e100661b9c36d8b5d0eee180c07b848d0206039426180612ac22d942a685790c1e50aa07bc68d30de2554888939d16a213644ac8925129223e40198c0302ea4f44b64838b0986472c227832b325d03866ea805f16360dfc555834d00be00cc37384d901c21a648cc85150c8e18641f2843924c620745f640e192a62564456892512ae22cc02f81e10d1a00cc36d8c2508721ddc301989917da0df4065946303ee072c064848d00da040cb2f834f2bb6095cba340cb8c061ddc346828c814702cc27e407d8dee06dc1ac88312c822bf2039c1cb07ca01b496c4053846a0ddcb1d88dc806701d48de803300ea1a0c36d805300e61c044ab88b300be30140ef81c30c122874510895b12da258444f89550146071407d96631cb6508c1b494af264a339c66080cb035a06acbb588770f76222c54d92bf00f901ce03a8683006601cc36d870112aa44448f4803300ea01cc0ef86830db61c044ab88b30386258444f8959124a014c0518dd5249e10f40928077146e28d495594af01f6508c5d080d1019601b40d1865d0cbe06b40d5887711fe12641a881a121da33dc3bb83ea80e7014c0518dd5249e212426a803300ea1a0c02f86db18260da4380842912ae25845f688b3123e227c0708c2b01ee30940a0837700e6040a0a0c05f1baa014c26a88490146493c60986db006610a45f680e1185603dc612853500ea1a0c3808961113e255c873891f11660da430489ed016618ac039810328da2d3411a87810efe0e7c24d8731280e15fa039c05f006601d434186db00e6117c35980f50b2a435c61340f780ea1a0c36d80330e02256c4b6805f00a6028c6ea924f182610a45f6882706d227ac4f384d5016610f403b8777305a4afcc0f880b10121eec3df87c3110a4f6446789030cf203dc08197e9093208d41bb8fc281ef1b6c380895b12da258444f83690c12017c1ad87a908be479c2bc8c2681c300cc1b4807501c20a6c081877328d901ce30486db01a205049d981f480a700cc03a868300be1b6c38089552222014c66388ef1809014e039805300ea1a0c36d80330e02028c07d9325035606b45258a4712ae22cc0ef81c312c2227c03b8609284626b4a57806d019621dc47f849906a20742039c05300ea1a0c36d93270065014e01980750d061b6c38089571166017c60d8a090206439c4ad896d00a6304c2148bed046a168411a821d06ee5a0c3b98557095e54e43d2872717ed014e05181b700be01d434186db00661c044aa91d10166306c4ab88b31412040c05784d902de20c41ac95dd07f21824ac4895b12da0da4029837717da1de454d829b0f7630ac43486c90d9a211c0e78afd1f023dd433384410bbe555c7a4405380be0da430486830db61c044ab88b31836282408181e1038627b44f390e707ce02cc4ad896d00a6259c31e945503ea20244058c27019201cc1f083250f4a29bcc0f87f30eba1efc4914073900e0fdc41c8d0b1e01014e02f83690c121a0c36d870112ae22cc60d8a09020607840e189eb13ce439c1f38961113e071403b817502f2052c0f88141321a01b402980f721da21dc61288f100e610ea0a5c05f183607844f680b30bfe309c0a590552d7e4d245798a6f2be1052e0598db52b12201c41c86af1dfe0fdc8278afd0ac2229a057d2b3186d028e03a86830066028c85b80af02ce2cfc03a90b712ae439c4aa91110d0600cc05781df0db60d2c0a5416780ea1a0c01980a3216e02bc4aa911111de2d52057c959115a255c45989552222077c0be81a526522a54c8c40a38146017c03a80af162e63b465940af80ea1b6c341870112ae439c1a584168147017c602805f006601d434186db0e02255c0b3841711661bec05180af0723006c2d5416788722c6a057c05f17e610d458a40a380be1b6c5048c1a806700cc05180752172) (ReplayFast.packedGroup 6 0xf0c12e962b2e06127427e84d5095603243eb837102ea42a415a8fa7067a1b7c0ef837f035e4e4c104437f99fa0e0456d4371893a13f426a87d7104a0f0c12e962b2e0612ac0e891d9296e068c15a833d03be3e9c10488c5132a290442c433d95d62e441b18ebb1d6a0cf476242b7b1720d6c1e1825d2c565c0c24e84fd09aa12ac1b890a9056e465c3c480eb04e231dc55f838117250ade15b8373960234445628d5686e30f0c12e962b2e06127427e84d503a203aca5b91970b050ade3eb8aeb17262b6415b8eb886cb30cc0198b8086b7127427e84d509565b6c967869f2f3a06ac372870b0bc2024c1ad41ab83562af21adcd4d19162c046af877b0a390d4eb6f83f086a31084686434f884227221a6c7eb1ee90d2e30e8a7d27a90cfe25e84c318210cae0cf848b188907f60fe8acc847f08fc004800d0d2e1b8c641818085e72b8460d83811a350ade1288bb8853710a454c429788722c42146c203098a2ee2137cbb704c310ac5884257976e2ea420f8b1084975c2c6ed4203897a132c5df41f9833e07de692848b19c507d66218433165907563e987de83972a0c2198aae83872a4454c8aa1153a2bac2c841ad958a31e20d5c7890976528a0d0ccdb159e2f2c669417f899e2a9a07bc01d01ed05e634d817f02f103de0088009003203da0cbc197006618845c1419798861084629418f899e13ca0c0d7a5028d05fe89c989f2d4a1924005957b24a505e634d9139043e19349298193049642b20bbd0ab1bf105be0db86f710622bf41ac4167b1fe2fd20a0c3a32dd904e600d884909aa12740708141194e08bc40f813882831bdc418976b08e2059c9f296c7103e1f54311822f0816563cb4b814082cf18bc5468139045e102c57e958f0d32050613a826e827344e417994d70c9d041e26a97c0820b1de40bf41018b7e065434d80b30c9620441fb83f30d7e140411f80cd2c7603da065c3f701960fca070c789092e1c5407040f78c565a9a070c497230e0a5a06cc76127b103361f083650c99032e1f0952281630e5c20880b1002e5c8a058c68b056e0ad41cb884b01620fbc1f88197031e205459540b18d160ad434480b30c5608fc12090fb093d02be2d883050b6501ce2148c7c809f017c05780731826013c2108c04809f017c039868d015e013c61394fd13fa032c4ab88b31826209c05880330db606542e38103046a1abc36e8807036260b4bb18c248197017c03980af07d101ce05780b103c2013c065895300e625548888101273a122c67e841d15b501ce02780b1015e032c03986db12a625544ab911111664e7466095e102ea4ed42188c5480e71b6c0398953097e255c45980d88197013c06580cd015e02c44a9895522224e7467e92b115b5033601981950d3602cc20693b5303607540c481a311ce204440a824906f6254c0518a1912a9032e05780b1009e130c03940af8162078402780330c5e017c37d80cd184e02bc602837f09161a6c20e80f7155502be02f8033019a1a340278c2729fa25548e880b101c2032c05740e180be0334346804f184e53f44ab88b301621bec58d85c7020610e41c840cd8df600cc31780b10db6033434d80e101ee254c4ab88b3020221ccaf04101855e2b32070c139019b02c40f0804f01c204040669803167e0dcc54740cd81c202c436d897b009e254c4aa895712b2444447c88b3129204042e3810330062dc459f89bb136e1364209848b0bfa56443dd80cd16ca130c8e593fb325e197c195844f10560dec28c8b5c819b1b6c4a989571166078424581f9019a57840bb81810bfa25644a4895512621a342bb89cb020e299c9cf86531102210442185330e2620343ba883a8203335495b8b6081c302c4027810112a6255488880e128164ac4547410187621a341fc80b103c21b6c03b895312aa255c4ac9111126222cc49281410b8e040c1bd8dd509b2059c4dd89b70bfa130c8e5974127f65584080810516ca06ac28c8b5d0eee1534286888111ee10ec13383630f1241620b3c9532e9a02c20a0c95312aa444402780e186e22d82058c03300be306c0588cc708662d5434d895312c2227c0278d1b0bfa038443c8ae081631a3402f8c1b009e346c2fe80b1072a33ba058c05f1836254c4aa80b10066032c42b8d288163017c60d895312aa444405892cd19dd02c602f8c1b16aa06945fe80b101f62b82058c05f1836254c4ad896d2526013c68d85fd034a2ff437d843918c20df443680b102061ea419940b1895602cc5248a4d046a02c41e095f082734b1c01940cb832a1a6cbb481b70c5e1bdc7b4883109b20d6488f816f232609848df870507ee20540a040b18e2e1c7c1c44073a5261b6cb2a8b6118524fea027c0cb00e6331c0b384130162013c01986db12a610cc4ad8b5512da04e472d8cee82731b9c41884d92bba21a42a8916f0f76191c09c8d1882cf032c058804f067e34a2065c0cb0161052e1db8f188163017c60d807300be301402780330dce1b6c1bf869b12a6255c45995e102ea466432491fb0a0e201c05840cb9c96013a039c04f00661b9c039869b0c96065432488072332141c0a580cb1a31052e36d805f009e00cc03986e70c96201c0ca91990d36192428380b1024a4b1c4a9895512b244449ce92ab2aba33da058cc2501620d4a039c04f00be052c5aa80731835052e0278e4b0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x5b34b41408981121a4a080c4cb02fd036656e84c91559014e927884909aa18bc34d8195020251b4029881501b107d62198b6c82e7006c1bb98b9009d036637b97270f0619f406c416f87ee05b41f8414189b206fc258937b106244b41bb90130d5a13f4a5e945d23361b444d783ad0e32146c3c18095141904e626d81b32026028ca5e8c99042a466c360971f2b621fdc1a78075060e05d49904121832a0622073c01b06ee62e2058c36902e5029e34d862f02dd01be19f8c19067e1324676401b81ce01bc00d8909014e02c400680b30242013c0fa412180de2e42058c0e700de006c48480a709fa12ac26b84d917222cbc5f694a1118a2654645934118c101be09c80e7014e09b403791c909ae06fc35c91db042a466c36586cf04e219a40a084390e16178414c8b5480df09b41038139014e02c415b806f08722d5414d8b1a80df30dc5b881a500de0d8407d9329117e2304456889b0242092c09f42b78162081c09c80a716022b84547926d155502c607380a7016210e42188b3e828310e45b840b189a20504058875f243215249a4919e85370784a1a4299898a024a138c6f308323f84031913d15fa047429d87090bad09b64368139814e081c09c8439009e21ac5b64139840e10e40738c91014e21ac59e80a701ce1364bb5847107423244484849d006604e496981992b1a0124117962f08a22cfa103c0a7052d039e05380e7035b27c4597417982f213f2070c42901c1039e05384290acd038621c8b08814f039c00d80a701c206b426b84d917da2e440ef8c8b157a50d463041ad89fa00340d540e7814e039c92581751a8e01b4070826d0956135c26c81ad04e2081c14c82b715550a6634f829a840f081c61b4271835a09b426c84d709562b8469482f31bbe4b3c68c41ad84da13642558a9f035a2f62136d24b02ea351c036869f10d609c4136829905362aac61b84c5056f024c6ef8601184a4b3c613429b83c21bc4103883f098e5a4c4c68993235623bc87380930bc21ee438580750daa1b943148687125618f42c38af6840f2c043bc92b10986355c10397c8853309c4435869f0de606dc60d8d29099e1de43e38d951f023e143b2981284db09c41368bbc84e361e435c844484db21ac5c08a9f17b2131c0d6c0931bbe1804be18bc682e7130cc9740e7814e039c3e0886c81cf029c07080e709b205cc027826d1a4905ce26c81cd1779039e07080e7035a05cc027826d98662bfcb718d6682e703840d680e7014e20c4027817331e61a6c1b28aff1a921de426192a0839b2e0454f96e317b106b60738b8117ae0abc54f417386b25054350958d0ff205ba073c0e1177a013c69240a781ce0034053801b10d613f4255869f0de61bec0b98bed03665cac5c881ad19162af46ef8c71282a4b3c1958a0111f634fc01e81b3031631dc01181cd280631f20d6c0e118c2029e073869f0de606b40d9886b2e56029c25584290ef20d8c6888adb24fa377c3008cf7259e33f2125d29b00e9029e47d8d3f007a06cc97a990330fa466c3608015023a58d405341ad82e6071a073c0e103560384073872482e703840ff81730036064c0d5cc87009e2e420b9c17301c21c94435842903be33bc56d94351a21064e00684fd10d613a20bcc483089105ce07080e7066e0a6c21482af1755039e027829881c3039c317869b01c206dc963817324ae24249e9816f003621b437986e302f209b455a822e81c3039c24e80e1003613f4b6d8193079231120c9c69b032a5ecc11f919912e505e637187b90d3606aa070c49d01ce03840c9869b0c5e21b437987b90dc65bcc27c8179045e06ae8af87892e16157494a8641103247c20c9c69b0c5e13f4b6d87b90bc21bccb7984ab065a0da43bc8f2d1eb609dc12540e181ce127426a884904e2329c31584fd003605e411780e12c2e1e240c6819316d105e640f810102f1039e07380f9121206ac4368d47125e492c1d098ca835703e4bb583592b1e56340c7c9db03a1039e073962b13f9039e073849d0356006c15b872500360dcc267818e835713f425584d503562e440d6944d06fd06b655f81ad18ad06ae392818f88520dfa073c0e72c5612740d5801b056e21b4967869f09f21e24bce811f0ef23e040c78ea2856f21ac3928033053310a468641abac5613f4b6d84ab09aa4b3c34f86e52f3a1c2c2f081ab023e1f5c19681292b320cba075c4291771039e075801b01ce58ac0e3c4291825060e424915308f9039e075849d0306039c27c862a830758ac0758309078609740c1827110da5c0c17b82b704e2006cb15849d09f21bcca6b80f7107a0dcc18882992c6a071a188c8250a42068c9ab429986223e9c14c4311899a05fa15bc2710612006c27c83c304ba5c0c5ec84cf053203ec14d42999d6e09ac7564271893a135442480f6830742a4a5b81d081cf03ac18482f70622006c24e80e703064b3c6c8869f09f21e244b9847702da2d6c0da81d92b3208ba0c1c86d01d60c2417b801b2c56127426a8849194e11f40f58183038e5054b8190d6830701a45ad9415038d03ae24e84fd09aa12ac03a962b06b662e4138818307865c0c14c80eb03a205d48548bed1556465c61385fb18490a664128aab184e0a646154271b1720d6c03a82b707860974b159703067a03ac0e890a9232e1e2413881aa81d703ac8cb94b6867b) (q (ReplayFast.packedGroup 6 0x1ce03980b101be00f40468099020227f4086d49504b61964597410196e210e4645409980360dec02e823501220264125968326964dfc1314073803602c402e807506f613f4046803d01be01cc27440ff8f1255fc34f84bb18e231dca0085f90a1231f430a909c80e7006c34f8a8b00ba08dc6e98511081a55fc28586870c520dec27e84ab0b7e454c0119657056a0c6c19082412d9a1ebc23f879507c2031c8ec80f5021a068ca4a89fd0de2077c10488bf1182228449b81fb00e610a42988c7081bf023400d837b0162017406f80ff0202041c090c23504da5afcaf8855f2d3a54d40729546820f07cc58841018036017403a850b2afe492c6a3817500da2f1cb238bc881ff037c00d837b09fa00f427440df80360dec05884fd00ba02342688725172208d428880910132092cb4190bf2e8e0d4a058c86d007b0234435801b06f616ac43580b1007a10ac686403d81be02c404680ff10d62db400d837b0a1600f207fc0b110d60de206fc107003502c643580b100360dec06cd6db009d02c6058808d00360dec588842b0b562eda058c08d00360dec28596db0b5600f45c8801b06f616ac392403d846a01fc01e408d816202344358ba9180a339c41280d90cb22cfa06cc01b00ba142c34f957f19a23354a0087770bf211bc4a18cd88163023443580a38036017403a837b09fa1bec051819f0842122c058843316aa13445a840b18df6067c24584210036142cabf80b109a2346cc0c8d18816333dcc0c8cfc8147359400d805d00ea203c285957f178e18ec5e4408d80360dec43696ad011a028c671804f1751028e0468351009e470a046c2050035016e3618ae915ea2bba02cc0fb01fe2df2029c10101b100f610e808c8037014c435805900360ddc02d8271016208d4ac48177007a18bc34b8147047e1ee49678c9d272e078cb8f97271a4243ea01ec05b016202cc00d837709fa028c02c8053046a00f2051c01b06ee242402d405980360ddc029805b04e202c411a95890166492c0db869f00b206540c8818b1932028c0448237095613641278177054e008c9a581dd01be0fc4bce8b45292e0e6c537876502423e9c6bd4121955630dc6ef8c2481cf08d4059821d011a05a4b41405b81ce016c02940e7803602c411a80b306ee039cb158ce10366087464c808c81cf014c0c9805300360ddc058886b0d3e0224059817702fd014e00d80b102e6014a02cc5bf09a20e5c345864530f2486435d96aa80a7039c058801b06ee21b402984db0145014e029804f15fe30cc6868a7514e6006c058823501660ddc07d8ac506d2355474d904b2e4a525c02c8b5a80f332845ec405380a62ef454f80b100360ddc03c812104e22e040c08b1110d607e20c0c377036e32640518bc7095613646ef8bd8824309bc03c8053003602c411a80b306ee0484bdf821d03024b3c046407980f202c400d817386ee16aa03ccbb700f2098209cc2af17ad01e60298a9f00360ddc5db8bd70d1a2ef443686091d2a04e45c0405b80b602c2029c0531622006c1bb842b12122eda029c9d7016202cc00d837700a61a7c484808902fd014e058939917ae58ac5c080b1153e006c5db95a500a601e403a40b182e602c400d837703fa081c13881f7167e331c60281a510d65baa0fbc01b06ee02c4103827103ee05cc17982b718350bce05881f702e60bcc435827309161d0c69442f383ee02c40fe817316aa0ade24582738df621ac0cf420783fa07dc0b980b1130a1bec4358273033d07f60fb81730162003437d801b06ee13f4255886b033e07f4138945d040e122c6738acd2dc63012103cd29040e2b820fec6fb001a21ac0cf84fd095607f41398cc119ce331c8db8993235642cc60281b3193217da139c48b084233ba103cddf1a3107e6b4c8bd883ef006c0588a9f1aca00341bb84fd095621ac5ec8ae328ba377c5e3417380360ddc484817300360ddc058814110d617ac2e081f7180a629c2aa41f78b8220942aa92c882e7006c1bb890915c5050600698b6816302c40a081f519c505060588207009e3592058c20702e602c40fc804f177a2f6454f89d713aa1a3441281410e7a61c434d8bc700ea1814262827282832a7c8e68b808163081c0b9801b09b205041578bd715fe07dc69280b118650abe0278a9f177a0abc5c04207840e05ce0b980e706a20a6e0278ae282e72ea40b98ce283f307e45eb4299975200cc6714271801a0cc2136c23506ee0fdc0b7953526fe149427396cb168900f601e96bf17ee157cb4e8e75259e4d44b70403d87ee0fc49bf8409080e101401e921a849f003427e81b70d3e103c20283f12d7e2fdcb4e8c2f09d9081e451801a82431a5c00681208327006c1bb81928303006c11a83770ba25abcb4e871082cf0efc8f7822c828f1b8c34b800d028e00240c0408dad061e0cba3955480b7006c11a837702ce023434b86e3047e314464687630ece016c152408d803608d41bb82072bb602343e893510abe2d12103c23504c639d41274167803608d41bb869d040e08fc96781478dc600343798ceb02ce051a103c01b013308d40068377040e576c04c968304971c549a4937f0a9d081e11a837710d605a61318e7511061dfc34e800d0de6156c04c937f0336440461e81690cfd0776b6781dc82ff08d42df97bf11060284b8f8023056a0c7418d8b5b2d9e) (ReplayFast.packedGroup 6 0x6c0818849192a20c437b80df2392134437d810f06fa0404bcf80ed016219ac34086992d9216ec0b987b5003e4aa4149816916c64d1c0d4815b0daa1784380895b12da35940818121167e30141148d3b29ce0cca090c43316ba25bcc224101821e375400d8c9501be1bec0198075053203949aa93b5178e05d4c1140ed9baa20c406f810f06fa006c08188492ed6325437b84d10df618bcbcf80b10cd61a64b6484b108ba2dfc07681010286048400087b53299043e6ea976b0036325406f84d1021e051c07281f706b1051e087801b1baa325426880a70406051c88d8ccd02d1051e0a382051751051e00d8103028e10e459f410f8036375464a86fb021e029c01997870531043e6ea84fb0036040cbb58c95021e080a0bbc17705ba0bac7ae41779e2e0b947924147892a08ac78d40ed89a213f45bf845d003605dcadd85932009037e268801b0df6375464a810301da068c07280df09f6064c14885bb028d064e0728d650036040c0fd84950325037e424976b0036325426884fd01be078c0ee93690ea64552072c0331ac9037e41886f70c5e037c33580e483473754076801b192a080c00d81032ed632541c1810f89a2006c27e810f03d654340d141eb91ea0954c4540ed9baa006c081976b192a0d640f5820701da13ecac7829103a24f4c59a869b02fb174c88a40ed9baa20c4bb582070036040c0f5835909a206dc1c98c9502fa5a24149829504122a7c1b780ec8413295c01942078f76006c08187a50f6a00d43c887b10ea200fc0198a9f0c120dbca7441eb80363254053838303d508162178b10840731142198b2e83fb388471282dd1c35064e6c9862f08a2188c78d92390c860ed49b18f630326343a0fdc6db00be2b343c68c0483f3135c252409988260264ac841f789fa0df404c41f3837e135c00d962b25ea1ae48cd8215094e1b3c1ea84fd272221b441887c1142a64b4896829107a643041eb8caa83d7134440d976b082620c437b801b036e468c1ac83a11a0e1dac0f5847d03da07cca869449145907ce593948f2312542c93f9015045a43b413a41eb836e006c20180e5200a195cb2841e394b603ba0a3d2a902461afc0a3416988ee535c1d0816883bb4aa4232846708c20484b64864d247206f685782c0814723cc05188f4835311cca0e8664834717949b4419388ea11cc6ad418faa3e6214ac840cd87c603320c0cdb1164d05fe88d83ec82fb006c00f817796fe23d20b9c3a109a212c4c3c837d00361b9c0b98101003e4aa40b4cbf902d105ceba3879102e61ec491c97070e360a2a0b9c7911a4505a6a7a915c828f494c5fc864d17ce22e2090d6c717f264e4a3984808163006c268987902420df4436976b09fa02c495481230dce051c28f8d36828f4da4230934708220a4c0ab41438e9a443a091d2a90e1d02c6436976b0dee006c058919511e9007e00f8b2682431ed43738ecb109e5244a71931129b6536439890f103d61e5c240410f88c2341c208410188ba18bc373925f0f4e1f52072c01b01ca129a06fc01b0906037c25340eb8dce4c42073cf8b1776343a072c4fb16fe117447a993b0b36401206fc6f70c5e006c24380b109f63c6c6878e250f3a0bb49b28f770dce1ed2058c01b2db623cc802897d08ca1b9c2e240a381724d8a049c0eb172501f61468203175500f626784c516ed006e01e836b007a1274059801b01621364051803d016602c400680df19c607d40068bd71866077c05984d9093a338c20995911062120c00d95dd06b2489403e869b00ea270c064809281bf00f405980b1093a013c5d48651009e2ea400d850b2bba2f1c912860300fa1a6c03a9321086205d49da8b90816300f4059800d01620d4467140b1807a02cc24e829a81474deca5e98e5326102663b5958d2b36063a049c01b01660dec04993b5013644b4c9285d30245024e3b58fe12b36055a01fc6e7043d00f600d80b100ba037c1bd803d2f82136c26b84d3095a00fc04c80930146039c17a40df80360dec01e97c109b602c426984ad007e0264049805d09ae028c07381bc8147006c058837b007a5f0426984db095a00fc04c809309ae00a2049c8fb1a7e06cc34f92732982026c39b81432da900fe00d80b100ba01d41bd803d2f8212ac26b84d309b655fc07286e5259e482c30d836d0d0205740b08093021e01b401f80a901ce095c06f810102fa051c090883f0146331a0a3c01b06f600f4be084db016255fc269805d09ae039430d815d021e058496786e506da024c01f80a901ce028c6604121835220a444488548203006c1bd803d2f82136c058957f09a6017426b80e50c3605740878161259e1b941b68093007e02a407380a3167d037e00d837b007a5f0426d80b12afe134c02e84d701ca186c0ae810f02c24b3c372836d012600fc05480e70146339a058c01b007a5f0426d886c81331c74110872b1059024e3d58324811b077cbec40738f161af41a5403d81be00f4046801b06f602c402e84fd00ea12ac03984d1028e048408080990dde1b7c314816903c220fc9a0898d132224ac4b684390aea1f1c04983630ef217843f787a50b122d8407286e50b6d05a621c8b548243006c1bd8120828f006c1bd80b100e6017403a803d0a1655fc841924b1a8e1e2439a817500da051c14380fe828f3534b238d56813331845f69699165d))) (q (ReplayFast.packedGroup 6 0x72a120c0b304160902119c23308f213dc00d846108ce1e5c3d887511dbe13ec00580eb02fa09049798d071296445492f9167235e498c00485a30b024e5a120c0b3001a268c1538411032d05f600d80b302f908ce27b801b08c23b7c27d80b3001a18bc90a894b13460a9c0cb4039860a00e2034c66f0cea166a01cc0b32906002c2d685a709f6006c123933123e61ec439980690016161401c8f571e2e3d641198f0520d20f341204233879e09047ad40398016161400d8103048a092c1648f47059209f401c8ef71df60f3c120403980720f341208233228640fa125cf210fd63c8a122c2451fd21fac7f34245859240d43f5903280d302cc0068069082621b2034c00f0036129c32b80430166520c00585af09f604e41228068848f02cc00d884f29c6003c3c9800b0b5e006c42784fb0166520c0b484a70272091412380430cae01a6a92859b00d2454a123c0b3290616b4006820b00ea091c2cd846316720a62123cdb91b7a3602122c01b2b76040a120c74500720a142a294bb0e71082e37394e30c9d07eea62899f041642ea0f5ce311c3e0d0471341bd9fd60ba47444101820220ca077cf7305de38aa02dc263059e0b6c832400b89f6002c1208219003602cc10692a9001a040c12280ef11ca42bc2a08719037a25dc4b7801f046a42b427b81eb0002092c02d80a12a7d016e02d8627208a0b9c74083fb1cdd06f600d824102060004077820d038a02cc91c801b037903be1238075048a13ec00582410432006c059820d2552080c0068103094e25dc00f8235083e25bc0e880a1276a03bc02d862703f6118422d84dc848f002c1208219003602cc10692a9001a040c123824f12ed091e326869b12dd07ee123887f03f618e44484247859e0b6c7304245803602cc10682450012091c38b82410ffa040a130c26104c60edc2b68ef484c7231c7264261908a0b3c16d83b71cb9002e007820d00365224c9c80090a2602cc09c800b060e090410c800d020625dc4b7824f803e107c11a423f849e0edc11f425b81660b0a10fc21f07a20edc83b4257849e0ee48368e93059a4102127d0471ce20b3480e424b803645a4c924241803609a408141eb841a006c4bc80b301de2f94502920527365e7c0f5423f908a3be210fcf1107723c1a10cc01b0206080c1ae801b0166539c10c420d84060734101820d043e006c081823f003602cc08194e7240a0904b5e8a0311e909060598b3e843f083400d80b329ce080c1aa8218841b083427d82030036040c10f823f91ea163c50181d0846b1ea467e420d89f6080c00d810311e6006c0818203040e13ec11a820d08c202cc902814b1da508d610184fb0457006c47a8102841b118410642299baa0eea10fc2030399087600d933b02050836106858f043a087c176890a843f0ed4823421d85be1db2106c78f0e7d08263d48c26840f006c25342058b863f3a101c01b0f6908060598315322a5aa20fdd0371ca504e60fb8139085a07dc52a41f9863a2c9c08141f783ee13ec00d8103044a088447a872b0e3a006c3d841f78036040c395822504421c743d88b3483e7003c1129444822314f4088964e83d7088c010825c802b0054041806903a1064e04d89cf0043006c1be93b5013601a40108193110507761748fb8834732ec66186ab1971035606a8ccb01d301dc5d440d581d2035466040e9803e4d540db80e919c633448ec806d2afe01740ba8cd52c8e01d206ac0d50852311206ac01b06fa4ed404d8021143e01a407480d503275a44c2a40e9803e351c67140d581360df49da8a1f110601a6007801109e1008615598570549007600d8103033e12346634017892a067a007d043001e005c00d87290e361edc64b8a7501aa14040068dfb0325003e00d80d500d214040078729003a1c6c37381a303ba03a200bc68d001e008400e8017003e275c51c805f246a58f20d1c0d50e521c6c0d141dd8f624ae20d1c6e70345073627d81a881ab07740e680690a021ca438d8a5914e2006c08181eb0f6e299443596191ba6268468080d514463a1c308850914b907ae0e687290e361ec46c841dd80ee275a0e6c87513ae00cc53a41a9803635e2097d7090c7204ba03cc07910e1068e3d8985283271ca400e82c101b505ce5168321020505a600d835d0205056e0008f771e8212447a940db8646036a0a3c35910d9050e135900082330e9c106810a80cb13d405e8065023104e65088077138d04861809436821f0b64754410182020bac1748e2e8203386c1778f2481db0b2c70786391ca5037e17182d71dea18e480840b19c6e0a1472b4079961a0b2c480401f803e006c081804f094e2ef405880df09ae040454f8079106208048968609056206fc8cd8215325a29ac7a34079803e013c00d84a7177a02c40768b1101be040403c8a9e82030df419840ed8162007c00d84a702061bec06f84d703e61a540fc40df803e013c058801b094e1bec6ea84d92f9604e2058c01f009e2e4414b801f009e2ef400d81030df602c40808b8101da136406f93550f1202040c784c3056240b206fc01f009e1bec00d8103016204045c080df00ea2ef454f8e05216d04061c281f281db007c0278bd9104a037c03a86d70d062ef45c081cd298e4d543018bc68163007c02780b081bf007c02780b1258e041a058d7871751007e6ea976b0f76) (q (ReplayFast.packedGroup 6 0x607c5c5414781f213ec085884909aa006c2018015028e213c6169125003207b4a58414789aa18ac00d80810012023c07193a70287069c9ec410baafe03fe01781aa81f355fc01781ab2afe1bdc017801b02065b6c26a8849016615ec01c8139002a05f41ac8197001e18bc5a586e70d4a454c40086d301f215f4120815681f3003c05f82b303e5036605880c70196036406580d7805e321a065c02f127655fc02e886b0e6a01d407f8c8a8163003c017801b02060df404080b101ae053c0e8818b004602dc05c80cb074e351c27c886b2b26106a06bc0b100ea0df401780cb127655fc39a8b912afe24ec1be802f0036040c63b8c710f52035c7d240cb86fa00bc06280c7805e2e42062c033190d02c6007808106fa00bc00d810300ba1904963869b032a198404e8155029e06ac065867b0362454c40a80232b5a16041f7809301b62f3c58786e701890206007837d0036100c040814f03a202c40c680230172052a058c14f03a2006c1be840311d6206c1df80d48103006c081837d08060402037c7970cc6074400d9585224a253c0ac85a30ba656241f880f9179e4dba01ec71d2fa500be017824b03aa099c00d806f081a19040e8818b007a1e24b9081cf0d42491ca0a867b0102570418982672e1e006c08180b1050609dc71a82ef23e63eb2058c2672e1e006c08180b105d20bbc8f98df68163372c1358dcc8103003c0a98db32c9900f63bc806f081a00bc12581d504ce006c081803d2a8a092438b8753010209dc7038e0305de0b646e78b6b1bfd0206800900705de0b647248b6b1ff100f60ea84f9005e01bc0e893a70496099c00d8103010202c401e8c5d23c2567c0638fb91d5e0d0c7f840c785a2072a01ec24b005e01bc00d826703aa4e9c0e884f9010202c46f982230b9a351c07c803c816302c47ed403d803e13e400d803d031e3d242208d2481030f84c698c7a80df01bc040802f0496099c00d8403018e0a3a058c2831c0501be040800f03aa00bc12581d1274e13e400d82672a5204e400a80b10d4a36cc47581b1082a491c12e87890ef201ba058c24b005e00540e880430036099ca94810301e2281405c869b27a60974085806f31b6083467a408181621de404040b18162031e133878926aa24ecb87915f03aa006cc6c802f0496040c27c81d1248e42b43388677018e32ac8b4941d057e0b040ac933d03da494c30c868510d9031e00d91f28163099cb8781d500366364125820d16d6052a040c02f04960754040802f0036040c05882d105d60a0c70383051bfd02c600d826708063c8a040c2670036040c201828901020b5c1748fb91bea0be413b8faa805f075401780c70161042e14282791f51031e04e82670f1102c61858267045e006ca48959a8103099c73d8e4105a209ac05882f91c9101be0a18fda805f07540a4809d029e092c133801b020601bc4358789005e0a24af487150fa6566c7ce8ea306923cd2017c06f2afe027402e933704ce1e240ea8155029e006c0818081005e0a0471780d71a7900be007806f00ba1a7c0ea8155013a091411b826709f20524b198be30e161b0435e957f029e092c00d8103005e394406384c924860f7411a402f80de099c0ea84f902aa0524b19809d17c60914abf886b029e092c00d8103192600bc07c95cb020100be11a84c9005d01be00d8103049607540a7806f0201024e0de8c3080df003c13381d5003657a438a959b0eae446ca8a8811029e1c5c12384f9011e08840858083049601bcae5915310da1ba442493652b9a5942037c01b020601bc728403d9352013c00f803d012501be133886d028e01bc0c1c00f030501be037804f139906f60de82eb05de38fa125c4fb03a9091e0a784b8848b099c00d810304ea0804040c267010108368c495a90f1214dc2d685a72bd5075600d8103041a09141338403081a09243a98079048a099c00d8403081a09243a687530e2e083427e82bf09aa0752122c20d09fa099c00d8103048a07e471e80b905821c5c38f87851346097c2688180848b0834133801b29221ed4abf825513464c0c12f420d89ee099c00d857b041a268c01c817d8036129c059800d020621b4122801f2ed6029c0be8d0710363efa122c849194d0836133801b0af6083400684a710da1e2424b86a1248e186404e867b2349090615992428303006c0c08102802f0ec400b4233891e2f0a100c3b1092a09ca0d3d11501b505ee0bd8c8f1fb105ee1e383cb1fd9052e00d8b350205031600786770ce21b4c3cc80c501b504a609483cd029504a676c83b51da50416082817b079a13ba082c1a71dcd03960a88039803604148f98797109e19cc70c803909ee13ec00580b302524aa418a820104160cd4072817c8253006c09441cb850637fa0bec0b3001a5d82082c105007213ec00d884f0016040c059800d29c605f495483150402082c07297611289039605980e482fb006c082803902530f6c081410586060034436801b0f2e1ec43a893311dbe00e427b84fb2922213c00580b308c205f4bb581cb16720904c3a96832b42055c0948105155d072e005801b0f2e1ec427b800d10da05f49ec866901d602cc2e9912482fb1184233801b0f2e1ec43a8933108f23b7c01c84f709f6213c00580b3268e08ccb64894b13460a9c120817d0dce191c01f866525a6165caa0815d0252) (ReplayFast.packedGroup 6 0x51d20dec2c72d5106c61639706835b0b1c4a741ab858e56ba0d3c2c72b95065e163951e83270b1c9a3418d858e44520bec2c729cd05e6163950c82ef0b1c9c84173858e52220b5c2c722d10586163911a82bf0b1c895415d858e43ca0abc2c7215d0556163824c829b0bec08141498572040a0a3c2c70491050e163838282830b1c15e4135863e040a097c7ad0205046611c8102822f0b1c3d840bba6c6195c2e986e701750446c6f8022821b362408682cb059236aa086cdb505a2369a085ce2105ca38ba083c10701fd04260e88ddd1db63cbc22a81c904ee2c82083c1d105de3b8cb5e8f8307f607c458440ff9ed60bbc7b140e1931207c4070812f1609037e06f8aa281e32a8c03a80df81be284a076c0f114da0b8c1ab82ef1cc1037e06f80ed1cc103e6268868b15824862051c01b0146040a078ceff1a2e0b9c785907d0c724232075c1771eee3c6c1708f52801f003c08c40e5801e0f7a06ec00f16b50366007811681af003c5e840d5801e29ba065c00f0b9d031e0078db2818b003c50540b1801e178a057c00f1691029e0079902810f003c043409d801e4c0204dc00f29fd026600782ba8127003cab34091801e510a047c00f0d89023600791528107003c2b94081801e505a03fc00f280d01ce007926a80c7003c903402f801e1cc2011c00f00450086436801780c6005c017837d00360084a4891890fae29042ac8f9c8043018c00b802f0fae0df4006801b02061e24010861b0dca3f745208559214e0bac16c8ff1207a446ca0e80ae804300840318017005e1f5c1aa801b020629040398fa10f5234f41518d5080e7357c6ab8a410f521dc2031c01706fa008401792cf00c6006c3da87d7020629047d087a9087231da031c01b0f6a1f5c00a810312de2d94520877116c100be00b837d00ba00bc9678072805f185400b837d00ba006c0818789005e1ed403f8d4d0eee018c63c877900c6355a03fc01b002e185402e802f0f6a0df43c486b500420054081807f18e21ddc0318c7680ff20943bc807f00c62d8432c8c2680ff10e45ae40638bf21ea4851402fac621f4c8aa8b668043005c1be802080535ddc5e4401780ba01d400b802900c600bc64584291a2100be0318015005e06b2031c00d09fa12ac00a801b00c6040a017c01b0206005408681c7028210e403f4029802e008600a8106802f003427e86fb002a00846b2801b0206005c00e84d10051008600684fd0956017403a80150036040c010802f00c709c4268806300fe258c3a18c1a80ff258c5aa406396e230dc5588d28805f00540178d1108562dc2017c05d00ea005400684fd00421a1c41286ef095618a400d810332224c14048898f132646ac0178b5116aa134c58d9655011a228407a81090a5e2d9430a90f90b0203c40ae402f904a006c08199110cb210ac67784d318250086010801504dd00865ec80b309fa134400d810306ba1f1c010801b0206253cade951f20d639a4177905280431f1c00d810306ba3d7c00d810306ba1f4c8aa8b0c802b003c017809b0cc64ed41be89cf0036040c00a83d909fa02040419481004210340c5808f00fe21aca7f886710c2024c0318db301ba0264a0a852d009e166c0c087a32912640411e92010e62096408882ab0ee60d946ae97f91a91018e0b0815702e61864a48877d00c6441a04cc00f003600bc1be809b0cc6040c00a83d9010213f40419481139e0084206807f011e21ac430809310ce53fc9da818b1b660374a0a852d0b3606043d19489320208f4900873104b204445de8b81176e2f1c7538bcc81271ed4374980102e5023e04d84e91a7e21b2041c01b020600541ec802f06fa420c9814081ab7a4e440ab4015801e00bc04d866306fa273c00d8103002a1bcc006869f2afe420c27e808927621ed401080910362008c26086150e0e04d403c4015805e0df4b6d80b30136273c01084f7005e02cc00a80390102086404d93a706fa273c9da801b020606dcbcf8b7f0ba6020a040c02f01364e9c1be89cf276a006c08183b1002a02040db90832f3e174c98180e50016129c5bf84d10107020c0b5816d270221b2041c00f004636cc4e24081805e0ec41be819280df0ecc22885630c4500be017806f00ba21b2017c02f00de006c08180c7006605e4040800d0d3e55fc54587b50402035420682370161020601980d6805f032c0178b91018a003c00d802f010218bc34d8a8b03ee32f48a980830f6a03ac373808f18fe2f52041ccbd03ee1a6c5458082811f003c3738b4b0d362a2c00d9153010617148188da0810713dc06c4081819603fa037c02f00de135443581aa80df21ac07f806f001621ac27e801b0f6a040c424862b0132329c040840d016206d4a0a8a8b01062f9408886670cd2074430f8b0f00d64f64049934707c211da040c06f001618ac27e801b0f6a100c00a80810012023c92693a70086050a037c10b09aa01bc04cc0a7192202641ac406f8216135407c84fb0c56212400d8ca7028e103403780b1036a2a2c04186670cd201ac9ec814d028a4d1c65b847c80df051c206810b09aa03e44248ca709f618ac00d9491013a060c76f806e813b2a2c04181110cd246849ec406f801e006c08587a5028e16fc20684d501f213ec31583552afe00bc8a98183004636ccc4a87b12662057c037809d02aa0db436a8c870066)))) (q (q (ReplayFast.packedGroup 6 0xae00d82fd009a18bc37380512b1200ac074405183960c0415f402b8c5e006c0a1829d053e099c11084f909f608ec04c8051031a00aa028c62f149e21b2015d589087a006c0e59121044213e427d826f02ba0e74369802308e60144047810702e6027401580ff05de0fec79b8f9b1f46094c4699148813b3e0c1778e26811f13ec7bb8f750fb63de2029d0bb13320272026c01b09f2050c029808f009a0a749d393d910d9023e029801b09f2050c14e81cf009a4e9cc57404d80a6006c27d84f905fa050c14e829f224201340d6814102ee54d4047841101dd023e0a0801917e21c9c1d7818f10d9013603a801b09f613e417e8143053a072c0268301033a08342dc925315e62a345098a6d167e0bbcb5e404d8036050c11084f909f608ec02683e12a6a39d404681c6809b13e400d8143011e562403a8053009a13ec17e829d053e072c8908edf02aa058c579847510da21a433786d30b3a09aa0b1c4f909f6006c11f80ef820e03ba0aad58900361b0436586d108e6093cb5f83f2824f365c6bf86391b45014e27d801b09f20bf40c680c300ea26640048197032601340a1829d0396448476f81630fae1f4c30581550a56023c2dc8cbf24a6573457981d101de29b41778f831d4a379c093805282c70064004829d09f213ec42f847b02c607441f085d282c72fe403a829f09f6006c0cd81630eb209ae5368a1305de65320b1c01b09f62fe414e829f09f20554047994d062203bc177816281df13e427d835508aa337c4548a86809b006c27d84f905fa050c14e829f04d61b9c76f85b50eb2013429582770326435c1878817329a03bc3f2831084ef1afc13b85710cf262ba083c107006238ba13bc669315d09ae0e58edf0b6d06ae79b827904ee09ac0d58f24863762241748a6c86333d1c7b982d11e410c4e7918e2d05d23dd2076c0ed00350c467ba82ef1c5908d64b78427046907060e08b80806300c471842779e6e09dc6f342799e6e09e47cd430b9e423e541758f72860f0bac7528fa106923cda16ac30705a9043e7588c3505d6043c7584303b27a652a142c28505a23c9c3f08f20850b3d343f08f46850364f466b85af016e09c20eed9551e9238b416883171e4503ce68981dd05ae03ca0bec01b159605fc0be41f78de618bc37180e881e70b4472040e98396073c0798140806f03a41be993f050e538c51592cf03ee00dc56490b90eee3a3c1748ff2806f64fc14394e314564b3c3d281f706aa017c66887770c0e0a04a9e860d19b200dc3e4893108a50a06c9f92cf0dca1e5c137811706da21ac3e9860d14823e720fbc1f7327e4b3c0bc41f781d20a7c1814179855e5d1a076d2cf327d03a602f8179002e07f402f82811dbe08340fb828501da03a403a8cc8802f602c4358017028507760ee8e5682f3017c185817932950c2e02f80e6861301e418482e305ba0b2c78a94831c3d0c2679e82d705a23884a418f16860f0c1c16c82d11fc90c1e7da82eb205d0c0e02f8100807700ec02181d0860309bc004987685f706b40804067967e2b340338c0485f3494474f413d8c2e04f20b3c16f02cd0bde1d892f884670d94052412d8bde04b2100c279168103e605980f882ff080400d4165892a08ca042c17f0245017602e8084822b04540b24261802a021212dc80304c1053612d814c85eb21ac00b4135900204d2179cce5003502c609c80b085db19b4281418981660622172cbc700ee34aa170c3e1036108b6006822d077e06740b694e084c311d43cf425983960634c494167a5f2059c1d283be83fb09640fe82e310a509660fe8f5305d23c5a11fc0bf038e05da117c26101660964117817317f25b1c170800900be339411f426185ca1d5c3d2817300be02cc12c8bf904c10b96117800901665b1c6724219843202cc373881a85c302ccb6381c88563138415840bb817664f20edc46503b50b7e16f83cf076a3db216fcf2907723c6216dcf731c560ba479042c99b0a0ed46c742c787fa3cfa161c5a323710b061e88522857b44cc3a887b280bf017c059800d19c5017e0a880b3175202cc02f82c3002a2cfa02fc05f057a50f416042c3858202cc566805f057a077c36d801b0906034418c42c1803e02cc660405f840e02cc02f962b160e007c24442bf841a16e2103c20709450af60598c0485771d4c08b41db83b6093a159c75305650ae6010886e856f21fc83682db1cd50ad603b805f1a6502ee16380ba84b70b1c12d42b3858e455201ec2c70079063e163818e82cb0b1c0b24103a582040a0bfc2c702fd048e163812281bb03740814115858e045207bc0f70205006e00d810285630b1c3f842af858e5242152c2c724fd0a8e1638ccc85370b1c6f641e3858e078a14bc2c719e10a3e16395ac851b0b1c3f1428b858e3172144c2c712ed0a1e163884e850b0b1c9e04283858e4d8a140c2c7195d09f6357810281ab03540814271858e2f52137c2c7224909b61638b1284d30b1c353425f858e549212ec2c70a810966163851e84ab0b1ca24424f858e4dba126c2c713f5092e163872284930b1c9b24213858e084a122c2c723e5090616395bc806b0b1c01a4239858e491211bc2c725c108be163993884470b1c70c4219858e172a106c2c7255107de1638ade83e30b1c91141d5858e50620e7c2c73109072e163941c83930b1c99841c7858e) (q (ReplayFast.packedGroup 6 0x6c14b993d01722dbc1208b6b060a43dc14180512ed61c5c38f80470cd209944d380750a9e0ef4c4483071425009e436801d803e005c27d801b0df621ac029803702fe0a6cc9e824b046e4b3c00e803b004e00cc34f86970a4a157c0334027846e009c087403bb27a4b3c05c8b6b21ee0a0c38b8047007657542a78066803b005c27c8083298a557c02186dd0039014e00d8053327a4b3c30696310f720c32029d6b5055e44c4b18403789f613e400b801f10d600dc00d993d046e4b3c3728057008e010caea8053038200c4a62955f00fa0b52029c55f03e208b45cf80531745015e01b801b327a4b3c11b829b01060702029cbcb152d00de3eb801b028600ec34f8089006600dcc3c81b7249612c4c39841102da008c05c8b34806f4d3cc3e801b21ee070c02c810e80675ad437285a70e15007e00b84f909f6006c029803310d600f4c9f82af006e1a7c053979d2342047c04c801f163e070c02c8ec91c160ba4759401f80a600cc00d808f0f2e07240a180370d3e022415784fb09f2005c43580ed327e5e748d0809904ca00f4053811f0dca1c2c2f081c502f21bcc133817f012a015c18984eb148236bc6be801f1b8902561f881a10952068a047c033006e1a7c029801b055e1bcc076993f2f3a0a1c43584fb09f2005c0a191a1013220d41fa8089007a05e413282a9012a008c29f80a7023e1bec079984f011e1b2c0f6817f003a19fca4681888133006c34f993f0dca0abc37981b730e6104420c866f00ae039a047c11f163e2b945758e0b1d660b4c76040578f2e096c127403780a600cc076801b002e13ec02b808f01321e5c13781c91a421d7c116803704e62a5cac28cde8133039c00d408f89f6005c029801b035a039a02bc053003600cc07681790286005c27d808f0552348402b408f855e0994008805784de039a019c03300a6006c0a1801709f200f414382af00ae5054050945d274e0994154822301025b4c436405780a600cc02b801709f6013600d80e70f2e09bc08b81c900121d44323807526fe0132019c01b002e13ec01980e680e700f401a81c903e25b1cc9680730db9013e3739843009e4c4a042c0850c12181c6a4408595e2180c57f403380ae014c00b84fb00361e5c04285a90dce09140e4808f00660c4a026c31b142500ce0268545178e00cc6a4408f8036014c02b80850b4613ec00b82da810b014c00d81ad1736014c3cb801b039608e431285e104de030c02b958524be128452887bb1ad6021400d8bd701a22bfa042c07500a61e941aa8def20bd015e10180538036005c27d810080a321a49ec81ce8063072c109899902ba07ea013d5c71f4e2aaa00fc0570061001e0e5822502ee02fc00180532176001c33d85d72215005e27c8017003e009c148801b00a2021416c8f3700360ce420d4085804e006c27d801710e1014600b80271202006a018c3ff11aa0802013c031003e0a4414e829f06fa099c00b84f909f6006c1598051120a07ac0138dd905ae3772013c0990b0a021401382d71845009e02a8f431e8a08042cf88d71e8e223c2a58026810b023c04240999e560b5c797408f871e24544688055040226ca042cf391e9a0ce47c2405185661d4c2d380452b120a046cc8d9b0fc2367a027c0e500c9013641c8f9080635a8400f837d002e13ec181801a803f006c0a18015002e13e427d804d00622c4427d84f9002e0134018801f087210ac5c2404d8036050c17a8015190e10e45b64031803600cc02794d7022a11da015d4f30c9d005e27c84fb0036072c015803106fa05840d382a3002e03e4028808502be11d402690bb03f619ac49a404d803600c41be81a7054603e4042815f09f613e402880152b7e058401595532242023c02687150e2e090c04c959310263e0a04cc01b19ca00440b5837d002e00540e584f909f60d54294812b0db202649ec87bb21ea4cf405481590bc21c0c4ad896d2cb10266334866f0c9a1ba4124404d803644840159553006200541be81a7054603e427d95bf011e021423a815f09f2014400b816106aa0a3c5bd8109013a08a424b8869009a19a4667408f846a06aa042c4fb09f200c41be80510036069c15183f324a61d5c1368b7b0e4e205c00d80850cd24f640104051803600540d38049011e051c38b8ce5018611ec42480208063006c0a1829d00564efcaa9912109f200c420885bb27a6014404796bd14fe38ba047c04907c2453a028c01b09f200c402891210b76050c14e93d3003e00ac144801b10d605f4104896f0f5203e40d28d5725fa346a028d1c9042500c601593bf2aa6448427d80311eee389427c84fb06aa006c3d4845515aa2eba018c01b0062064c27c802b277e554c890805105de387400d84f9224200acaa993bf0062064c02882ef013a0d1470440519e6e02741a28ea48063006c27c8143053e00ac9df9553224202740188f37068e3e82015c01b0396088427c84fb005621ac17a92cf0dca3b7c0a182fd0b6e01445d885b9053e0a745308709047a14ac3eb81f7013203340478031020e05ccca6403185de00c2015c01b0396448427c84fb005600541be81612b7e0bfc0d382a3048e16e465f80f90d821b9c92995cd00ea057c0708009028e1d3402640e18036072c2dc86e700ea16d430c824706fa005467287170e3e1e1c026c4f909f60d5408480e114d9) (ReplayFast.packedGroup 6 0x4e02f80b30e9a1d1c3a480510026054400d84f7040e00642308b39040a5b242c786a90172301c66b80150339004e3a4874d0e3202cc02f8013215a0b7a013c015007e64f2009c74d00be1d2459c871901660ea423087170272005c00980810099004e3a687490e3202cc02f8b3907520eac230807d004e005c3a5808300a2004c3c488c30209020e006864f0dce002c43a402780a21d343a3805f0e922ce42308135001a092c013407d80be02cc77783a91671017691c8ce480a3001c0a8404f99962f0c02787b91a62206c75f818500fa0304028848b1a2a017457385f51e1e06742e989db233a029408d8ed080bb332c02e8d2d2afe020a02ecbc3199601442458d15009e1ee4698807d0182061475f881b0bce3c3c0ce919d0801014602787b91a6201f40608bc31996061475f881b001a4214786819d0bea2b9cabf85e71a59013e2098bc3001a1bcc027807d0c2a18343088d3115ce34b46958c630dc61a5c04380d30eee09fc73d404f8826332c060804f1a62206c75f8083178649e449e911121ce178402880a503be0984573930f1266503425587bb2b2206bc67940518d3e49e449e89310bc200348ce8d15091610846e08cf32bc64dcc428852f0f7648bc696404f8182332c01e800d0d2e021c04f804f1a2a01440d98ab919e60e343e4805d15ce03149fa886723de41ca02ecccb009e3454679838d013e021c34b86e308262f0c00686f3024a2f2c17286172c9234b413f91ef01a639b2028c04f1a2a03045e180a500ba2b9c0288d2d0c2e0184695404f813e013c04280c0810f1ee46658bc30916345402780c10106021634b86e30c5e2f0c8ce80a500ba2b9c07e80511a5a185c695812d0eee33ccaf1976b226e1da46468ea280fb21bc3438ccb101e2f0c02790e11a29013e665976f199601f4698881b082600f400686f309be20c4ac889bf0f9a1f3c03f843118ce021402780f70232021c172869d0a6a024431a81bb0cfd021e042800d303234b4372857901aa05ec081860715cd021630686111a5a6064695407d9786104c31786e30d2e5dc403e80a50f72185430885c915ce34ac5618b5880fb18bc0f484a10a85013e6658bc302ca472403b8ccb0df6067c20980a5010a098403b8085014a077c01e8ae72a2234c4317807d1696316c04682ed009e06d443190fc810b01dc041c43316b101f634b86e300ee00343798d2d04fe1f12028c5e900a101ce46483d1076e4122037c2b707a2211477a406b8dce048a034c25720ca0b3c452826280cf0f441db8e7280b308bc02f805900ce211416783c508b20ca47414067845e016402f887f07a2383a02cc05f059a0b9c82083d11df2097481d405788b611840ed4053818217b417240518dc2034c39d8c6d02ea24a425a404d885a6042023c23d0825010e03b80a519e634b45628ae6803f007c68f82e305d2369a01ec9d500ee295201dc36706d22b9a01bccf308562d6201ac36715ce0d84633403380360e1a015cd89005635dc1658d7280570b5c1668db4804f006c43a401f9a3e35cc16e8d6c803b07f400d4009801200643a780070036005c08692591b4a00f4c9f82af0062007400f90bf010e07c200fc007002e49640048019003664fc2d38b8f006a007a00ec0070036005c92c8009003264fc2d38b8f03921e4c157801d006a04346d2825f03e2466485f801fa02a1fac3f080268033001c00d80170012496400e801f021a369427e802b04be1b4443080312dfe11b41f88018804f3ef4013905280630074138402b87ee0062013c2d11f99007e00f802707e2001c00b9259003604346d28009327e00ac236846b0b3500ae003801b0012007c17a82870b561c42013c007002e13f200fc007002e006400d401d8b5e64fa00cc30902b5005e01c80098456001e0048021000d002600382f506fa005c27c84fb00360074004970f16d6091408040098036002400c83051eea3c8c1758f9a80330c4c00d40098036002412082fa80131bdc1be80150036212400f810104de1e5cac2993f0022002400c80c30392114402680a904ea05641fb82c30c5e066a00fc849039608940a78153028a2dbc182830b0bb60144bb586690cfa19e4145806f0ae201ac5878275073a031a00ec007002e13ec00d801d02a6039a00ec00706fa005c27d801b003a052c15791a12312007c18c82850fc23de200fc01b03ba3dd200ec01709f6006c073801b09f613e400b800705ea05141348b352d6a00f42bc98430b5e16b407180c70bb200d40c1816702de199c8f88298800f00cc37a801f002e13e400d993d052e15e400e80b916de09045b5815d054a60ac38b871f000e5c0c12c93ab0b4a19ec33c866d02861b4c23984152e5e1e0c1544007848200c4a6285a5000d00760138033003e006cc9e801d002e13ec01b8b4f0056435c029402b803e006cc9e85ad09f20a1c14b824b003a005c27d80b52e060a0c158807305ee00ac1fb8298806f006c00b84fb166900ce00f801709f213ec00d8027046e00cc59a801b09f613e400b801f003a009c0a18237006600dcc9e824b050e0abc5a791a1007621a43c9841303920fdc1f887110086011ca2e801b00a7021418c40478036066c18c9831010900eec9e867d10ba01a410a828c806f0a5c125993d053611dc0c18043166a0abc8d093d90cd258dc4d3855e8067))) (q (ReplayFast.packedGroup 6 0x4b7c3c58012803359b437985d510be035c05e8c5a802b14d486b869d0dca1bcc3e787cd10c6217c00a80b5017a4b9462d974f0c6601fa00ac0d7012618cc28b802e8007001c43792cf002500062bc860d0d3e00640db8013004a0004258910d2e8e4b2a000c0070af206dc37b8dc720c63b34af18c5f002a448c825800300ca14f4031812f01ba011c0004025800e1e241c390628027001c01f80131785006643388610049004e0038011007e00ac3bb803700262d6434f81b3007233cc00c86b51652030400e8789055a12f43e4825100b6402200cc007007e00440098b59007233cc0d9869f009e00f401b802b15ce181c00c800517960304bce9403026634b417880d3211218ec4038429003a02bc13e90a91d0900660038011007e33840274013800e004401f80370056004c69685f9085633cc00c8ae710fa01c469886e304f6226401d952c8033001c01f801100561ad40608027125a075a009c007007e004c0df983e8027001c008803f00561ddc01b843d008a1ad48eb920b0c3603040298669085633cc271992d104601cc0099039003211048494045800e0714008803f00561ddc57380710c0e10ac67984e3106221446f180ab0076237a013c4e3037e009a00cc7770bda006201fc42500ee00445db8d430073138c0df869f004f64b437b8215004e084201bc039190a00da01cc03700ee2ef201bc031233a47240114033800e2d62018c0071a2900b6003977e805700ac03b8bc68057001c69540278d96019a011c007006d00760038493000e2e24010801d02621f045b94021800e21ba00ec007003a10945c4401f800e0ad45e1401d800e2e1403b8c4a800702fc00140018002036a00dc0011b7d0066000907e802f00047fd401590c61754968867e8027044ca754011800e21d2006c1430065002e627848509ca2f0a004c69f03b1001e0038169001a002400583051eba02e400d954d04aa0bcc3ce8f5f0fbe1f746b886191eb1002e003800d0012006c000800a80130034003801b000201e410185a700123d4c5c38f1b1e820c5c0008f73064e000414a834c8013001c00d800100f2080c2c2800d0b4e16b40048b8d062e099c00882cb1e8e3d1400a8dd9026e151c00b8f2b052a004a00bc02d00aa0b1c03d888b111a234448b821b0e1a143a00ac2a100271fac7a44011800e006c0008079001a0c5c00882931e5a004c1268e9a8027001c19d8f3c8023006c003800d000201e410185a71eb213f418b8011052a004c4338186802720bc0c340119eb60aac3f08f5f10ce34e2006c00700360004006801100260b8c16b8f3c802765147a94011b2863882006c0010036001c0068edf03f900360068f771eba0b8c717400d801a0bbc085400d9ea60b9c7124009802205c4004800d008a089c05b80230036001c0008297002607bc23584fc8027026c15c4011801a0c14006801b0012080c00982e10b5e2bb403a8753040616b4003801b0002284c09380311b160b2c6c6400d801a006c004801702c2080c2d4801507c2001c00082bb050e0abc76f8793152600ac034817108d663741d781ef0b56101400882f5144a03b49ba9106802f00241018015002e0f8400d8013000e000403a8edf01bd005e3739174802b080c004801b002606f42b281b1041a001c00080f10602006a009c1730ffe0f8cc2f820d0415002e18280ea8013002c10180090b5e001c000801c8013001c00d8001001249640098475039d004e000800b0012001c92c8797003635bc00f824e8013002c18280088017000400381f9001611a4006c001000e13f2005c007030200060a8800d009a00040a8800d002e00e400584f7000e006c0098207003202e4141801508ca119c059819d0942017c3ef92f3054e1044aa54019807206a2006c00102a2001c00d8039004201240ba8151000e006c11780b3041a002c00c84f7004e0a0c058801502da067403586812d92032402f80b3001a2b8c9f081f4804f48e401f85d2804308bc02f936900a201ba00cc15109ee02cc00082070042009ca5e8019242606648b1819d0ce2012c37c801b001600e465f86e700ae0872013c02700fa017a013c1510002081c00380830c5e0054010801708ce118400d80b300be0b7c16480a304325b1c127402182a2000427b8007003602cc106822f004e00840b697ed146600fc0054027a97a0064519402182a2001c00d822f0166083402c805d0106009c00d802103c5017602c800102a2006c103805f01661bdc42480bb002a01f202cc1510036001c11780b3041a00340408059007e08ca02cc1510036001c1178001062a017c02c80b302ae0172041c00d04650206005815080fb10cc58d4019ac56081a000c15100720544003801b00be000402681288003017c117807d00a2000400c407d80fa3b9c1db8f6c80fb0ee41e88ed880df01bc03e82e71c460ee4719407d9ed60ee47d14073858a1f64a4c406f98823d82034c5990579019e431931a80b7219cacf900280b3095c02d806907720b9c15b405188c2053200cc2c11f45004e0a8801300be02cc00d8007040e00e400c8461009a09740ea822f00b201ba026c20708c2005a00cc039000e006c00c8673045e1c9c0268121002d013600d822f0399006601c80070036004c02f80b3003209740ea821f009a0b9c039404d80ce260200cc2df00bd) (q (ReplayFast.packedGroup 5 0x1dc00080390006004c0244003800200e400480770006009448d80228007002403b8001009200e2000c00900ee000402280030096077c09292cd099203ec460896d000a00ac09680430076013430387772e9203249dc8a60800b000c004807700020114214801d024a00f434e8005009a184429a8043262643e406588630c660062002c00900ee0004022800300964b34460896d113624dc09280430dca04f2000c0090002001403b879b259e00da002c0010006012c004807701f6077c003803d009a1844002803326524b3c3dc88bd006e24744599116800b14d4308869d00ee049404b924f2bc600c431a86c725624f5400a80368003000c025800900ee03ec0928007007a00ac01d8ac30c0e1ddc019924f00624ac40308037009a1b9400040038026002403b8005006e000c022869d042d00160048077000e000c0228a43006220c427180130d3a18043cd804d004e1844363801b00824342001c013024a002403b83f9001a4674001800b000a007a006c3f9001201dc011400b87f2004c34e81b31932007401a82ad001a005a004c021001200bc0058029009600fc00788310462138c0df80110d96079c10a869d015a0472007c00f176d00a60088009009a00bc005803906ea17d40078bb7096e03f4017930f112a04fc21b806d1a8e2c42007c425005d002e008802f00120134c30804b007e0094967861d176e00a425987c912b900260178021001200e4007802f007e033c0d981bf00162c42007d86100950026010802d17ae00bc004804b007e58d496786110d7a4b7c5e493d5176e18046074009805e0dd409281ff084a10dc25b80fb176e2c440db869f2f3a2f24300800f177a23bc460889b234e0022007d76b09be0be43de400b88462eda002c00b03221a7401e81b3000a61f4107804f0d9602b44328020800b002c0d98c99003a00bc9678053032a001436f86290322062c01881e1007a003c06c8039089a01340698d3f007217a42bb86ed06c203d40d9869d0de601b404581e5027607cc44a893117a6111cbac844b085239342978d892d6e011200fc077003e06cc029804703a658ec1af804f29f2014403b801f0366326400e869d2b12034c6b5972d04a23872027c1b90221006e6c48dc30882006a020c17700e60524aab403980720084623801100ee109454c81311572010200bc251002d001e003804e8087001c0214035800e00d201dc007007500f6003803c80a7001c22b4051800e0e62026c0070181012e00380a48083001c0204049800e1002023c00718b1002e003800a808b001c6794039800e2b9a01bc0071a5900be0038bc2804f20c40df92dc804b) (ReplayFast.packedGroup 0 0x1080110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39625 : (runProg 6 (evenMask 217) (s39625,get4 s39625 0) p39625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h62 h64 h78 h80 h87 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2934 113),Z7534,(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4306 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1369 28),Z5241,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u56 Z2065 56),Z6824,(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z167,Z3325,Z7783,Z167⟩,⟨Z1002,Z4734,Z1002,Z1002⟩,⟨Z1518,Z5403,Z1518,Z1518⟩,⟨Z2242,Z7010,Z2242,Z2242⟩⟩,⟨⟨(R u23 Z314 23),Z3602,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1129,(R (R Z4903 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5688,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7233,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z476,Z3863,Z476,Z476⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u109 Z1931 109),Z6186,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R (R Z7372 u16 16) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2998 u124 124) u126 126),Z7599,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4463 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z5275 u62 62) u126 126),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R Z2098 u120 120),(R (R Z6920 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z187,Z3403,Z7823,Z187⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨Z1556,(R (R Z5479 u62 62) u126 126),Z1556,Z1556⟩,⟨(R u107 Z2277 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z351 u87 87),Z3652,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1145,Z4940,Z1145,Z1145⟩,⟨Z1775,(R (R Z5741 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4044 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1292,(R Z5119 u78 78),Z1292,Z1292⟩,⟨Z1982,(R (R Z6284 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3124 45),Z7628,(R u65 Z65 65)⟩,⟨Z927,Z4520,Z927,Z927⟩,⟨Z1468,Z5346,Z1468,Z1468⟩,⟨Z2197,Z6941,Z2197,Z2197⟩⟩,⟨⟨(R u65 Z233 65),Z3464,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z4802,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1585,(R (R Z5596 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z7104,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3710,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1163 23),Z4990,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1837,(R (R Z5800 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R (R Z7323 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4124 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1315,(R Z5151 u78 78),Z1315,Z1315⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,⟨(R u56 Z2793 56),Z7423,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3241 128),Z7669,(R u65 Z125 65)⟩,⟨(R Z985 u87 87),Z4628,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1497,(R (R Z5371 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u43 Z2225 43),Z6975,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z285,Z3536,Z285,Z285⟩,⟨Z1108,(R (R Z4857 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1614,Z5642,Z1614,Z1614⟩,⟨(R u45 Z2338 45),(R (R Z7183 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3764,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u23 Z1207 23),(R (R Z5034 u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1877,(R (R Z5855 u62 62) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4208,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨Z2049,(R (R Z6772 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u56 Z2846 56),Z7459,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z2949 60),Z7558,(R u65 Z20 65)⟩,⟨Z750,(R (R Z4362 u62 62) u126 126),Z750,Z750⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨(R u56 Z2069 56),(R (R Z6885 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z175,Z3339,Z7788,Z175⟩,⟨(R u28 Z1006 28),Z4740,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1524,Z5411,Z1524,Z1524⟩,⟨(R u43 Z2246 43),Z7023,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u23 Z320 23),Z3615,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1133,(R Z4909 u78 78),Z1133,Z1133⟩,⟨Z1742,(R (R Z5696 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u128 Z2478 128),Z7246,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z485,Z3880,Z485,Z485⟩,⟨(R Z1253 u120 120),(R Z5078 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1946,(R (R Z6242 u16 16) u80 80),Z1946,Z1946⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7377 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u43 Z3018 43),Z7603,(R u1 Z37 1)⟩,⟨Z883,Z4472,Z883,Z883⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5292,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6925 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z191,Z3432,Z191,Z191⟩,⟨(R Z1039 u92 92),Z4774,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5488,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2301 45),Z7069,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z356,Z3671,Z356,Z356⟩,⟨(R u23 Z1150 23),Z4944,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1780,(R (R Z5752 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4072,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1302,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1302,Z1302⟩,⟨Z1986,Z6304,Z1986,Z1986⟩,⟨(R u56 Z2750 56),Z7402,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3147 109),Z7641,(R u65 Z69 65)⟩,⟨Z932,(R (R Z4546 u62 62) u126 126),Z932,Z932⟩,⟨Z1473,Z5352,Z1473,Z1473⟩,⟨Z2203,Z6954,Z2203,Z2203⟩⟩,⟨⟨Z247,Z3489,Z247,Z247⟩,⟨Z1096,Z4829,Z1096,Z1096⟩,⟨(R u23 Z1589 23),Z5611,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),Z7142,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z385,Z3718,Z385,Z385⟩,⟨(R u23 Z1167 23),Z4994,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1853,(R (R Z5809 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4144 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1319 28),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2028,(R (R Z6715 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7429,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3263,Z7680,(R u65 Z130 65)⟩,⟨Z990,(R (R Z4668 u62 62) u126 126),Z990,Z990⟩,⟨Z1503,Z5382,Z1503,Z1503⟩,⟨(R u107 Z2229 107),Z6979,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3560,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1112,Z4868,Z1112,Z1112⟩,⟨(R Z1624 u87 87),Z5656,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7189,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5045 u62 62) u126 126),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1884,Z5998,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4246 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1351,Z5202,Z1351,Z1351⟩,⟨Z2053,(R (R Z6776 u16 16) u80 80),Z2053,Z2053⟩,⟨(R u56 Z2856 56),Z7469,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2971 u62 62),Z7571,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4430,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1407 u92 92),Z5253,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2080,Z6905,Z2080,Z2080⟩⟩,⟨⟨Z179,Z3359,Z7799,Z179⟩,⟨Z1016,(R Z4751 u78 78),Z1016,Z1016⟩,⟨Z1531,Z5448,Z1531,Z1531⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7031,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z333,Z3619,Z333,Z333⟩,⟨Z1137,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1137,Z1137⟩,⟨Z1755,(R (R Z5707 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z7288,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨Z1276,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨Z1964,(R (R Z6257 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z7381 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z3044 107),Z7610,(R u1 Z41 1)⟩,⟨Z906,Z4492,Z906,Z906⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5302,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6929 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1044 23),Z4787,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1576,(R (R Z5501 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z7078,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z363,Z3680,Z363,Z363⟩,⟨(R u23 Z1155 23),Z4951,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z1789 43),(R (R Z5777 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1307,(R Z5131 u78 78),Z1307,Z1307⟩,⟨Z1990,Z6404,Z1990,Z1990⟩,⟨(R (R Z2782 u120 120) u126 126),Z7412,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z7656,Z88⟩,⟨(R u23 Z941 23),Z4572,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1488,Z5357,Z1488,Z1488⟩,⟨(R u43 Z2212 43),Z6963,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z261,Z3498,Z261,Z261⟩,⟨Z1100,Z4838,Z1100,Z1100⟩,⟨Z1599,(R (R Z5623 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z7161,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z392,Z3735,Z392,Z392⟩,⟨(R u23 Z1172 23),(R (R Z5000 u62 62) u126 126),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1861,(R (R Z5821 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4166 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 Z1323 28),(R Z5178 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2035,(R (R Z6732 u16 16) u80 80),Z2035,Z2035⟩,⟨(R Z2834 u120 120),Z7440,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z159,(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7697,Z159⟩,⟨(R u28 Z994 28),(R (R Z4688 u62 62) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1507,(R (R Z5388 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z6988,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3581,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1119,(R (R Z4874 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u28 Z1636 28),Z5666,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7198,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1219 56),(R (R Z5056 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨Z2626,(R (R Z7363 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z688,Z4262,Z688,Z688⟩,⟨(R Z1355 u92 92),Z5210,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u56 Z2057 56),Z6784,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2863 56),Z7480,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2994 u124 124) u126 126),Z7575,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4448,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1411 u92 92),Z5263,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2088,Z6915,Z2088,Z2088⟩⟩,⟨⟨Z183,Z3394,Z7813,Z183⟩,⟨Z1022,(R Z4756 u78 78),Z1022,Z1022⟩,⟨(R Z1541 u62 62),Z5457,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2270 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z347 u87 87),Z3635,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1141,Z4931,Z1141,Z1141⟩,⟨Z1770,(R (R Z5723 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4000,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1283,(R Z5115 u78 78),Z1283,Z1283⟩,⟨Z1975,(R (R Z6270 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 (R u28 Z3067 28) 60),Z7618,(R u1 Z45 1)⟩,⟨Z922,(R (R Z4508 u62 62) u126 126),Z922,Z922⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z5325 u62 62) u126 126),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2175,Z6934,Z2175,Z2175⟩⟩,⟨⟨(R u65 Z226 65),Z3458,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1078,Z4793,Z1078,Z1078⟩,⟨(R u23 Z1581 23),Z5589,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2313 109),Z7092,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3686,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1159 23),Z4982,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z1819 107),Z5789,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4114 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1311 28),(R Z5137 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z1994,Z6466,Z1994,Z1994⟩,⟨(R (R Z2786 u120 120) u126 126),Z7418,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3236 u64 64),Z7662,(R u65 Z115 65)⟩,⟨Z972,(R (R Z4584 u62 62) u126 126),Z972,Z972⟩,⟨Z1493,Z5364,Z1493,Z1493⟩,⟨(R u43 Z2218 43),Z6967,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z270,Z3517,Z270,Z270⟩,⟨Z1104,Z4844,Z1104,Z1104⟩,⟨Z1605,(R (R Z5636 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R (R Z7177 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3760,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u23 Z1203 23),(R (R Z5019 u62 62) u126 126),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1870,(R (R Z5841 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4190,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1332,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1332,Z1332⟩,⟨Z2044,(R (R Z6766 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R Z2838 u87 87) u120 120),Z7455,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z163,Z3318,Z7772,Z163⟩,⟨(R u28 Z998 28),Z4708,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1514,Z5396,Z1514,Z1514⟩,⟨(R u107 Z2238 107),Z7003,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u23 Z306 23),Z3589,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1125,(R (R Z4887 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u128 Z1660 128),Z5679,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7223,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z466,Z3859,Z466,Z466⟩,⟨Z1239,(R Z5063 u78 78),Z1239,Z1239⟩,⟨(R u109 Z1918 109),Z6068,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7367 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4278,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨(R u56 Z2061 56),Z6794,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u49 Z2902 49),Z7496,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2937 113),Z7541,(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R (R Z4308 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1386,Z5242,Z1386,Z1386⟩,⟨(R u56 Z2066 56),Z6851,(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z172,Z3326,Z7784,Z172⟩,⟨(R u28 Z1003 28),Z4735,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1519,(R (R Z5406 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u43 Z2243 43),Z7012,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z315,Z3604,Z315,Z315⟩,⟨Z1130,(R Z4904 u78 78),Z1130,Z1130⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5691 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7234,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5075 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1939,(R (R Z6234 u16 16) u80 80),Z1939,Z1939⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7373 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2999,Z7600,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4464 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u28 Z1419 28),Z5279,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R Z2099 u120 120),(R (R Z6921 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z188,Z3412,Z7833,Z188⟩,⟨Z1034,Z4768,Z1034,Z1034⟩,⟨(R (R Z1568 u78 78) u126 126),Z5480,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R Z2294 u124 124),(R (R Z7063 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z352 u87 87),Z3653,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1146,Z4941,Z1146,Z1146⟩,⟨Z1777,Z5742,Z1777,Z1777⟩,⟨(R u113 Z2513 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨Z1293,(R Z5120 u78 78),Z1293,Z1293⟩,⟨Z1983,(R (R Z6286 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2731,(R (R Z7393 u16 16) u80 80),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3125 45),Z7630,(R u65 Z66 65)⟩,⟨Z929,Z4530,Z929,Z929⟩,⟨Z1470,Z5347,Z1470,Z1470⟩,⟨Z2200,Z6942,Z2200,Z2200⟩⟩,⟨⟨(R u65 Z237 65),Z3465,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,(R (R Z4811 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u23 Z1586 23),Z5597,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2320 109),Z7110,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z380,Z3712,Z380,Z380⟩,⟨(R u23 Z1164 23),Z4991,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1841,Z5802,Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R (R Z7324 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z559,(R Z4126 u78 78),Z559,Z559⟩,⟨Z1316,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1316,Z1316⟩,⟨Z2020,Z6606,Z2020,Z2020⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7425,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3242 128),Z7673,(R u65 Z126 65)⟩,⟨Z986,(R (R Z4642 u62 62) u126 126),Z986,Z986⟩,⟨Z1498,Z5372,Z1498,Z1498⟩,⟨(R u107 Z2226 107),Z6976,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z286,Z3540,Z286,Z286⟩,⟨Z1109,Z4858,Z1109,Z1109⟩,⟨Z1617,(R (R Z5645 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R (R Z7184 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5036,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1879,Z5856,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4214,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1342,Z5199,Z1342,Z1342⟩,⟨Z2050,(R (R Z6773 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u56 Z2847 56),Z7463,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z2960 60),Z7567,(R u65 Z21 65)⟩,⟨Z761,(R (R Z4364 u62 62) u126 126),Z761,Z761⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨Z2076,Z6898,Z2076,Z2076⟩⟩,⟨⟨Z176,Z3351,Z7791,Z176⟩,⟨(R u28 Z1007 28),Z4743,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1525,(R (R Z5417 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u43 Z2247 43),Z7024,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z328,Z3616,Z328,Z328⟩,⟨Z1134,(R Z4911 u78 78),Z1134,Z1134⟩,⟨Z1743,Z5697,Z1743,Z1743⟩,⟨(R Z2483 u80 80),Z7261,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨Z1254,(R Z5079 u78 78),Z1254,Z1254⟩,⟨Z1950,(R (R Z6244 u16 16) u80 80),Z1950,Z1950⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7378 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3037 107),Z7606,(R u1 Z38 1)⟩,⟨Z894,Z4476,Z894,Z894⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R Z5296 u62 62) u126 126),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6926 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z192,Z3433,Z192,Z192⟩,⟨(R Z1040 u92 92),(R (R Z4782 u62 62) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1572,(R (R Z5492 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z7073,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z357,Z3672,Z357,Z357⟩,⟨(R u23 Z1151 23),Z4946,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1781,(R (R Z5759 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4076,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1304,(R Z5127 u78 78),Z1304,Z1304⟩,⟨Z1987,Z6314,Z1987,Z1987⟩,⟨Z2770,Z7406,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3150 109),Z7653,(R u65 Z70 65)⟩,⟨Z933,(R (R Z4547 u62 62) u126 126),Z933,Z933⟩,⟨Z1475,Z5353,Z1475,Z1475⟩,⟨Z2204,Z6959,Z2204,Z2204⟩⟩,⟨⟨Z249,Z3493,Z249,Z249⟩,⟨Z1097,Z4830,Z1097,Z1097⟩,⟨(R u23 Z1590 23),(R (R Z5615 u62 62) u126 126),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2324 109),Z7149,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨(R u23 Z1168 23),Z4995,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1856,Z5810,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4148 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1320 28),(R Z5172 u78 78),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2029,Z6716,Z2029,Z2029⟩,⟨(R u23 Z2807 23),Z7430,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3300 128),Z7682,Z139⟩,⟨(R u28 Z991 28),Z4674,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1504,Z5383,Z1504,Z1504⟩,⟨(R u107 Z2230 107),Z6980,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3570,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1113,Z4869,Z1113,Z1113⟩,⟨Z1625,Z5657,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7190,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z437 65),Z3827,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1214 56),Z5046,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1885,(R (R Z6038 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4247 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1352,Z5203,Z1352,Z1352⟩,⟨Z2054,(R (R Z6777 u16 16) u80 80),Z2054,Z2054⟩,⟨(R u56 Z2859 56),Z7475,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2982,Z7572,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4445,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1408 u92 92),(R (R Z5256 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2082,Z6906,Z2082,Z2082⟩⟩,⟨⟨Z180,Z3375,Z7803,Z180⟩,⟨Z1018,(R Z4752 u78 78),Z1018,Z1018⟩,⟨Z1533,(R (R Z5452 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u43 Z2251 43),Z7032,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z335,Z3620,Z335,Z335⟩,⟨Z1138,Z4921,Z1138,Z1138⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1278,(R Z5087 u78 78),Z1278,Z1278⟩,⟨Z1965,(R (R Z6260 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3045 107),Z7612,(R u1 Z42 1)⟩,⟨Z907,Z4496,Z907,Z907⟩,⟨(R u60 (R u28 Z1429 28) 60),(R (R Z5305 u62 62) u126 126),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6930 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3452,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1067,Z4790,Z1067,Z1067⟩,⟨(R u23 Z1577 23),(R (R Z5508 u62 62) u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2310 45),Z7079,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z365,Z3682,Z365,Z365⟩,⟨(R u23 Z1156 23),Z4954,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z1801 43),(R (R Z5781 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7314 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u107 Z545 107),Z4100,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1308 28),(R Z5132 u78 78),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z1991,Z6416,Z1991,Z1991⟩,⟨(R Z2783 u120 120),Z7414,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3232 u64 64),Z7657,(R u1 Z89 1)⟩,⟨Z960,(R (R Z4581 u62 62) u126 126),Z960,Z960⟩,⟨Z1489,Z5358,Z1489,Z1489⟩,⟨(R u43 Z2213 43),Z6964,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z262,Z3500,Z262,Z262⟩,⟨Z1101,Z4840,Z1101,Z1101⟩,⟨Z1601,Z5624,Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z395,Z3756,Z395,Z395⟩,⟨(R u23 Z1173 23),Z5001,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1862,(R (R Z5826 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4168 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1324,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1324,Z1324⟩,⟨Z2038,Z6745,Z2038,Z2038⟩,⟨(R (R Z2835 u87 87) u120 120),Z7441,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z160,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7702,Z160⟩,⟨Z995,(R (R Z4702 u62 62) u126 126),Z995,Z995⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z6990,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3582,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1122,Z4876,Z1122,Z1122⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5670 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7200,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨(R u56 Z1220 56),(R Z5057 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1889,Z6054,Z1889,Z1889⟩,⟨Z2628,(R (R Z7364 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z692 u16 16),Z4266,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1356 u92 92),Z5211,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2058,Z6785,Z2058,Z2058⟩,⟨(R (R u56 Z2864 56) u64 64),Z7481,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2995 u124 124) u126 126),Z7576,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4452,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1412,(R (R Z5266 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2090,(R (R Z6917 u16 16) u80 80),Z2090,Z2090⟩⟩,⟨⟨Z184,Z3395,Z7815,Z184⟩,⟨Z1025,(R Z4757 u78 78),Z1025,Z1025⟩,⟨Z1546,(R (R Z5462 u62 62) u126 126),Z1546,Z1546⟩,⟨(R u107 Z2272 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z348,Z3637,Z348,Z348⟩,⟨Z1142,(R (R Z4935 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1771,(R (R Z5730 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4002,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1284,(R Z5116 u78 78),Z1284,Z1284⟩,⟨Z1979,(R (R Z6274 u16 16) u80 80),Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u60 Z3073 60) u64 64),Z7623,(R u65 Z62 65)⟩,⟨Z923,Z4509,Z923,Z923⟩,⟨(R u28 Z1434 28),Z5340,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2176,Z6935,Z2176,Z2176⟩⟩,⟨⟨(R u65 Z227 65),Z3460,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1088,Z4794,Z1088,Z1088⟩,⟨Z1582,Z5591,Z1582,Z1582⟩,⟨(R u109 Z2314 109),Z7095,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z376,Z3688,Z376,Z376⟩,⟨(R u23 Z1160 23),Z4985,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z1827 107),Z5791,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R (R Z7318 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4115 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1312,(R Z5140 u78 78),Z1312,Z1312⟩,⟨Z1995,Z6470,Z1995,Z1995⟩,⟨Z2787,Z7419,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3237,Z7663,(R u65 Z116 65)⟩,⟨Z982,Z4604,Z982,Z982⟩,⟨Z1494,Z5365,Z1494,Z1494⟩,⟨(R u43 Z2222 43),Z6969,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z276,Z3521,Z276,Z276⟩,⟨Z1105,(R (R Z4847 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1608,Z5637,Z1608,Z1608⟩,⟨(R u45 Z2333 45),(R (R Z7179 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z402,Z3761,Z402,Z402⟩,⟨(R u23 Z1204 23),Z5023,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1873,Z5842,Z1873,Z1873⟩,⟨Z2574,(R (R Z7338 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4192,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1338,Z5195,Z1338,Z1338⟩,⟨Z2046,(R (R Z6767 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u56 Z2841 56),Z7456,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z164,Z3321,Z7776,Z164⟩,⟨Z999,(R (R Z4730 u62 62) u126 126),Z999,Z999⟩,⟨Z1515,Z5398,Z1515,Z1515⟩,⟨(R u107 Z2239 107),Z7004,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u23 Z308 23),Z3591,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1126,(R (R Z4892 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u128 Z1666 128),Z5682,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨Z2435,Z7225,Z2435,Z2435⟩⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨Z1241,(R Z5064 u78 78),Z1241,Z1241⟩,⟨(R u109 Z1924 109),(R (R Z6106 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2647 56),(R (R Z7368 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z696,Z4280,Z696,Z696⟩,⟨(R u28 Z1361 28),Z5237,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2062,Z6797,Z2062,Z2062⟩,⟨(R u113 Z2921 113),Z7503,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2942,Z7543,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4312,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1397,(R (R Z5245 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2067,Z6858,Z2067,Z2067⟩⟩,⟨⟨Z173,Z3328,Z7785,Z173⟩,⟨(R u28 Z1004 28),Z4736,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1520,Z5407,Z1520,Z1520⟩,⟨(R u43 Z2244 43),Z7016,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u23 Z317 23),Z3613,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1131,(R Z4905 u78 78),Z1131,Z1131⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5692,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7236,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5076 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1943,(R (R Z6236 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7374 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u60 (R u43 Z3005 43) 60),Z7601,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z5283 u62 62) u126 126),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R Z2100 u120 120),(R (R Z6923 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z189,Z3417,Z7837,Z189⟩,⟨(R Z1036 u92 92),Z4771,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z5486 u62 62) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2299 45),(R (R Z7064 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z353,Z3654,Z353,Z353⟩,⟨Z1147,Z4942,Z1147,Z1147⟩,⟨Z1778,(R (R Z5745 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2514 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4058,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1296,(R Z5121 u78 78),Z1296,Z1296⟩,⟨Z1984,Z6300,Z1984,Z1984⟩,⟨Z2734,(R (R Z7395 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3143 109),Z7637,(R u65 Z67 65)⟩,⟨Z930,Z4532,Z930,Z930⟩,⟨Z1471,(R (R Z5350 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2201,Z6944,Z2201,Z2201⟩⟩,⟨⟨(R u65 Z239 65),Z3467,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1094 u87 87),Z4812,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u23 Z1587 23),Z5602,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2321 109),Z7115,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z382,Z3715,Z382,Z382⟩,⟨(R u23 Z1165 23),Z4992,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1849,(R (R Z5805 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z565,(R Z4128 u78 78),Z565,Z565⟩,⟨Z1317,(R Z5159 u78 78),Z1317,Z1317⟩,⟨Z2021,Z6618,Z2021,Z2021⟩,⟨(R u56 Z2795 56),Z7426,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3244 128),Z7676,(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R (R Z4644 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1500,Z5373,Z1500,Z1500⟩,⟨(R u107 Z2227 107),Z6977,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z289,Z3553,Z289,Z289⟩,⟨Z1110,Z4860,Z1110,Z1110⟩,⟨(R Z1619 u87 87),Z5646,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2357 109),(R (R Z7185 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1209 23),(R (R Z5040 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1882,(R (R Z5862 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4216,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1343,Z5200,Z1343,Z1343⟩,⟨Z2051,(R (R Z6774 u16 16) u80 80),Z2051,Z2051⟩,⟨(R u56 Z2852 56),Z7464,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z2961 60),Z7569,(R u65 Z22 65)⟩,⟨Z764,Z4424,Z764,Z764⟩,⟨Z1403,Z5251,Z1403,Z1403⟩,⟨Z2077,(R (R Z6901 u16 16) u80 80),Z2077,Z2077⟩⟩,⟨⟨Z177,Z3352,Z7792,Z177⟩,⟨Z1008,Z4745,Z1008,Z1008⟩,⟨Z1527,Z5437,Z1527,Z1527⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7027,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z330,Z3617,Z330,Z330⟩,⟨Z1135,(R Z4913 u78 78),Z1135,Z1135⟩,⟨Z1744,(R (R Z5700 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u49 Z2490 49),Z7263,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨Z1255,(R Z5080 u78 78),Z1255,Z1255⟩,⟨Z1955,(R (R Z6248 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R (R Z7379 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3041 107),Z7607,(R u1 Z39 1)⟩,⟨Z904,Z4489,Z904,Z904⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5298,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6927 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z193,Z3434,Z193,Z193⟩,⟨(R Z1041 u92 92),Z4783,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u23 Z1574 23),(R (R Z5497 u62 62) u126 126),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2307 45),Z7074,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z359,Z3675,Z359,Z359⟩,⟨(R u23 Z1152 23),Z4947,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1782,(R (R Z5766 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4080,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1305,(R Z5128 u78 78),Z1305,Z1305⟩,⟨Z1988,Z6316,Z1988,Z1988⟩,⟨Z2779,Z7407,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3151 109),Z7654,(R u65 Z71 65)⟩,⟨Z934,(R (R Z4548 u62 62) u126 126),Z934,Z934⟩,⟨Z1477,Z5354,Z1477,Z1477⟩,⟨Z2205,Z6960,Z2205,Z2205⟩⟩,⟨⟨Z256,Z3495,Z256,Z256⟩,⟨Z1098,(R (R Z4836 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1591,Z5616,Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z7158,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z389,Z3721,Z389,Z389⟩,⟨(R u23 Z1170 23),Z4996,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1858,(R (R Z5816 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z593,(R Z4160 u78 78),Z593,Z593⟩,⟨(R u28 Z1321 28),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2032,Z6717,Z2032,Z2032⟩,⟨Z2827,Z7431,Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7683,Z141⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1505,Z5384,Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z6983,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z296,Z3575,Z296,Z296⟩,⟨Z1114,Z4870,Z1114,Z1114⟩,⟨(R u28 Z1626 28),Z5658,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7191,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,(R (R Z5049 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1886,Z6042,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4248 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1353,(R (R Z5206 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u56 Z2055 56),Z6779,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7477,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2992,Z7573,(R u65 Z26 65)⟩,⟨(R Z775 u80 80),Z4446,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1409 u92 92),Z5257,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2084,Z6908,Z2084,Z2084⟩⟩,⟨⟨Z181,Z3392,Z7804,Z181⟩,⟨Z1019,(R Z4753 u78 78),Z1019,Z1019⟩,⟨Z1536,Z5455,Z1536,Z1536⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7053 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z341,Z3632,Z341,Z341⟩,⟨Z1139,Z4922,Z1139,Z1139⟩,⟨Z1768,(R (R Z5715 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1279,(R Z5091 u78 78),Z1279,Z1279⟩,⟨Z1967,(R (R Z6262 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3047 u124 124),Z7613,(R u1 Z43 1)⟩,⟨Z920,(R (R Z4505 u62 62) u126 126),Z920,Z920⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5306,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6932,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨Z1578,Z5587,Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z7083,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z366,Z3683,Z366,Z366⟩,⟨(R u23 Z1157 23),(R (R Z4964 u62 62) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z1815 107),Z5782,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4104,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1309 28),(R Z5133 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z1992,Z6458,Z1992,Z1992⟩,⟨(R (R Z2784 u120 120) u126 126),Z7415,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3234 u64 64),Z7658,(R u1 Z91 1)⟩,⟨Z970,(R (R Z4582 u62 62) u126 126),Z970,Z970⟩,⟨Z1490,(R (R Z5361 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2214 43),Z6965,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z263,Z3503,Z263,Z263⟩,⟨Z1102,Z4841,Z1102,Z1102⟩,⟨Z1602,(R (R Z5630 u62 62) u126 126),Z1602,Z1602⟩,⟨Z2329,(R (R Z7175 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z398,Z3758,Z398,Z398⟩,⟨Z1201,(R (R Z5010 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1863,(R (R Z5830 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z4182 u62 62) u78 78) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1325,(R Z5182 u78 78),Z1325,Z1325⟩,⟨Z2041,(R (R Z6764 u16 16) u80 80),Z2041,Z2041⟩,⟨(R (R Z2836 u87 87) u120 120),Z7442,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z161,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z7709,Z161⟩,⟨Z996,(R (R Z4704 u62 62) u126 126),Z996,Z996⟩,⟨Z1510,Z5390,Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z7001,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z300,Z3585,Z300,Z300⟩,⟨Z1123,Z4878,Z1123,Z1123⟩,⟨Z1653,Z5674,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7215,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u56 Z1221 56),(R Z5060 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1890,Z6056,Z1890,Z1890⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7365 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4268,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5220 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u56 Z2059 56),Z6788,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7484,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z2996 u124 124),Z7584,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4461 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u28 Z1414 28),Z5269,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2093,(R (R Z6918 u16 16) u80 80),Z2093,Z2093⟩⟩,⟨⟨Z185,Z3397,Z7818,Z185⟩,⟨Z1027,(R Z4761 u78 78),Z1027,Z1027⟩,⟨Z1547,Z5463,Z1547,Z1547⟩,⟨(R u107 Z2273 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z349 u87 87),Z3639,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1143,Z4936,Z1143,Z1143⟩,⟨Z1772,(R (R Z5736 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4004,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,(R Z5117 u78 78),Z1286,Z1286⟩,⟨Z1980,(R (R Z6278 u16 16) u80 80),Z1980,Z1980⟩,⟨(R u113 Z2720 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3105,Z7624,(R u65 Z63 65)⟩,⟨Z924,Z4511,Z924,Z924⟩,⟨Z1466,Z5341,Z1466,Z1466⟩,⟨Z2177,Z6937,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z231 65),Z3462,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1089 u87 87),(R (R Z4797 u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u23 Z1583 23),Z5592,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2315 109),Z7098,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3707,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1161 23),Z4986,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z1828 107),(R (R Z5794 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4116 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1313,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨Z1996,Z6486,Z1996,Z1996⟩,⟨(R u56 Z2790 56),Z7420,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3238 128),Z7664,(R u65 Z117 65)⟩,⟨(R Z983 u87 87),(R (R Z4616 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1495,Z5367,Z1495,Z1495⟩,⟨(R u43 Z2223 43),Z6971,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z277,Z3527,Z277,Z277⟩,⟨Z1106,Z4848,Z1106,Z1106⟩,⟨Z1610,Z5638,Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R (R Z7180 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3762,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5027 u62 62) u126 126),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1875,(R (R Z5845 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2575,(R (R Z7339 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨Z1339,Z5196,Z1339,Z1339⟩,⟨Z2047,(R (R Z6770 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u56 Z2843 56),Z7457,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨Z165,Z3323,Z7778,Z165⟩,⟨(R u28 Z1000 28),(R (R Z4732 u62 62) u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1516,(R (R Z5401 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2240 107),Z7005,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z309,Z3595,Z309,Z309⟩,⟨Z1127,Z4893,Z1127,Z1127⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z5685 u62 62) u126 126),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R Z2456 u64 64),Z7227,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1244,(R Z5066 u78 78),Z1244,Z1244⟩,⟨(R u109 Z1925 109),Z6158,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),(R (R Z7370 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z697 u16 16),Z4294,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1362 28),Z5239,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u56 Z2063 56),Z6801,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2924 113),Z7504,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2946,Z7557,(R u65 Z19 65)⟩,⟨(R Z749 u16 16),Z4340,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1398,Z5246,Z1398,Z1398⟩,⟨(R u56 Z2068 56),Z6874,(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z174,Z3337,Z7787,Z174⟩,⟨Z1005,Z4739,Z1005,Z1005⟩,⟨Z1522,(R (R Z5410 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7018,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z318,Z3614,Z318,Z318⟩,⟨Z1132,(R Z4908 u78 78),Z1132,Z1132⟩,⟨Z1731,Z5693,Z1731,Z1731⟩,⟨(R u128 Z2475 128),Z7244,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5077 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1944,(R (R Z6238 u16 16) u80 80),Z1944,Z1944⟩,⟨(R Z2677 u120 120),(R (R Z7375 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 (R u43 Z3009 43) 60),Z7602,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1421 28),(R (R Z5290 u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R Z2101 u120 120),(R (R Z6924 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z190,Z3418,Z7843,Z190⟩,⟨(R Z1037 u92 92),Z4772,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5487,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2300 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z354,Z3656,Z354,Z354⟩,⟨(R u23 Z1149 23),Z4943,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1779,Z5746,Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4060,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1301,(R Z5122 u78 78),Z1301,Z1301⟩,⟨Z1985,Z6302,Z1985,Z1985⟩,⟨(R u56 Z2746 56),Z7399,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3145 109),Z7639,(R u65 Z68 65)⟩,⟨Z931,(R (R Z4545 u62 62) u126 126),Z931,Z931⟩,⟨Z1472,Z5351,Z1472,Z1472⟩,⟨Z2202,Z6953,Z2202,Z2202⟩⟩,⟨⟨Z244,Z3488,Z244,Z244⟩,⟨Z1095,Z4826,Z1095,Z1095⟩,⟨Z1588,(R (R Z5606 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2322 109),Z7141,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z383,Z3716,Z383,Z383⟩,⟨(R u23 Z1166 23),Z4993,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1850,Z5806,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4138 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1318 28),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2022,Z6654,Z2022,Z2022⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7428,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z3246 128),Z7678,(R u65 Z128 65)⟩,⟨Z989,Z4656,Z989,Z989⟩,⟨Z1501,(R (R Z5380 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2228 107),Z6978,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z292,Z3555,Z292,Z292⟩,⟨Z1111,(R (R Z4866 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1620 u87 87),(R (R Z5652 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2360 109),(R (R Z7186 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5042,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1883,(R (R Z5868 u62 62) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4245 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1350,Z5201,Z1350,Z1350⟩,⟨(R u56 Z2052 56),(R (R Z6775 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),Z7468,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z2962 60),Z7570,(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4426,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨Z2079,Z6904,Z2079,Z2079⟩⟩,⟨⟨Z178,Z3357,Z7797,Z178⟩,⟨(R u28 Z1009 28),(R (R Z4749 u62 62) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1530,(R (R Z5441 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u43 Z2249 43),Z7029,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z331,Z3618,Z331,Z331⟩,⟨Z1136,(R Z4915 u78 78),Z1136,Z1136⟩,⟨Z1754,Z5701,Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z7281,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨Z1275,(R Z5083 u78 78),Z1275,Z1275⟩,⟨Z1962,(R (R Z6252 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z7380 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3042 107),Z7608,(R u1 Z40 1)⟩,⟨Z905,Z4491,Z905,Z905⟩,⟨(R u28 Z1427 28),(R (R Z5301 u62 62) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6928 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z4786,Z1042,Z1042⟩,⟨Z1575,Z5498,Z1575,Z1575⟩,⟨(R u45 Z2308 45),Z7077,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z360,Z3677,Z360,Z360⟩,⟨(R u23 Z1154 23),(R (R Z4950 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1784,(R (R Z5772 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4084,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1306,(R Z5130 u78 78),Z1306,Z1306⟩,⟨Z1989,Z6390,Z1989,Z1989⟩,⟨(R (R Z2781 u120 120) u126 126),Z7411,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z87,(R Z3153 u126 126),Z7655,Z87⟩,⟨Z936,Z4552,Z936,Z936⟩,⟨Z1487,Z5355,Z1487,Z1487⟩,⟨Z2206,Z6962,Z2206,Z2206⟩⟩,⟨⟨Z258,Z3496,Z258,Z258⟩,⟨Z1099,Z4837,Z1099,Z1099⟩,⟨(R u23 Z1592 23),Z5619,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2326 109),Z7160,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z391,Z3733,Z391,Z391⟩,⟨(R u23 Z1171 23),Z4997,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1859,Z5818,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z606,(R Z4164 u78 78),Z606,Z606⟩,⟨(R u28 Z1322 28),(R Z5177 u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2034,Z6726,Z2034,Z2034⟩,⟨Z2830,Z7432,Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z158,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),Z7685,Z158⟩,⟨Z993,(R (R Z4686 u62 62) u126 126),Z993,Z993⟩,⟨Z1506,Z5385,Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z6986,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3578,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1115,Z4871,Z1115,Z1115⟩,⟨(R u28 Z1630 28),(R (R Z5661 u62 62) u126 126),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7193,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1217 56),Z5050,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1887,Z6044,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1354 u92 92),Z5207,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2056,Z6781,Z2056,Z2056⟩,⟨(R (R u56 Z2862 56) u64 64),Z7479,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2993 u124 124) u126 126),Z7574,(R u65 Z27 65)⟩,⟨Z776,Z4447,Z776,Z776⟩,⟨(R Z1410 u92 92),Z5262,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2086,Z6913,Z2086,Z2086⟩⟩,⟨⟨Z182,Z3393,Z7808,Z182⟩,⟨Z1021,(R Z4755 u78 78),Z1021,Z1021⟩,⟨Z1540,Z5456,Z1540,Z1540⟩,⟨(R u107 Z2269 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z344,Z3633,Z344,Z344⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1769,Z5719,Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,⟨Z1281,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1281,Z1281⟩,⟨Z1972,(R (R Z6266 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 (R u28 Z3056 28) 60),Z7614,(R u1 Z44 1)⟩,⟨Z921,(R (R Z4507 u62 62) u126 126),Z921,Z921⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z5312 u62 62) u126 126),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2155,Z6933,Z2155,Z2155⟩⟩,⟨⟨(R u65 Z225 65),Z3455,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,Z4792,Z1077,Z1077⟩,⟨(R u23 Z1580 23),Z5588,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2312 45),Z7087,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z372,Z3684,Z372,Z372⟩,⟨(R u23 Z1158 23),Z4981,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z1818 107),(R (R Z5788 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4113 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1310 28),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z1993,Z6460,Z1993,Z1993⟩,⟨(R Z2785 u126 126),Z7417,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3235 u64 64),Z7661,(R u1 Z100 1)⟩,⟨Z971,(R (R Z4583 u62 62) u126 126),Z971,Z971⟩,⟨Z1491,Z5362,Z1491,Z1491⟩,⟨(R u43 Z2216 43),Z6966,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z267,Z3505,Z267,Z267⟩,⟨Z1103,Z4843,Z1103,Z1103⟩,⟨Z1604,Z5632,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z400 u80 80),Z3759,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u23 Z1202 23),Z5015,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1867,(R (R Z5837 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1327,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1327,Z1327⟩,⟨Z2043,(R (R Z6765 u16 16) u80 80),Z2043,Z2043⟩,⟨(R (R Z2837 u87 87) u120 120),Z7453,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z162,Z3317,Z7728,Z162⟩,⟨(R u28 Z997 28),Z4706,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1513,(R (R Z5395 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2237 107),Z7002,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u23 Z303 23),Z3586,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1124,(R (R Z4881 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u128 Z1655 128),(R (R Z5678 u62 62) u126 126),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7222,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z465,Z3858,Z465,Z465⟩,⟨Z1238,(R Z5062 u78 78),Z1238,Z1238⟩,⟨(R u45 Z1892 45),Z6066,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7366 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4272,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1359 u92 92),Z5221,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2060,Z6789,Z2060,Z2060⟩,⟨(R (R u56 Z2866 56) u64 64),Z7489,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2997 u126 126),Z7597,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4462 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u28 Z1416 28),Z5271,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2096 u120 120),(R (R Z6919 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z186,Z3399,Z7819,Z186⟩,⟨Z1028,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1028,Z1028⟩,⟨Z1550,(R (R Z5471 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u107 Z2275 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R Z350 u87 87),Z3641,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1144,Z4939,Z1144,Z1144⟩,⟨Z1774,Z5738,Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4016,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1287,(R Z5118 u78 78),Z1287,Z1287⟩,⟨Z1981,(R (R Z6282 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3121 45),Z7625,(R u65 Z64 65)⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨Z1467,Z5343,Z1467,Z1467⟩,⟨Z2178,Z6940,Z2178,Z2178⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),Z4798,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1584,Z5593,Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z7103,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3708,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1162 23),(R (R Z4989 u62 62) u126 126),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1833,Z5797,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4120,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1314,(R Z5147 u78 78),Z1314,Z1314⟩,⟨Z2017,Z6578,Z2017,Z2017⟩,⟨(R u56 (R u23 Z2791 23) 56),Z7421,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3239 128),Z7665,(R u65 Z118 65)⟩,⟨(R Z984 u87 87),Z4620,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1496,Z5368,Z1496,Z1496⟩,⟨(R u43 Z2224 43),Z6973,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z283,Z3533,Z283,Z283⟩,⟨Z1107,Z4851,Z1107,Z1107⟩,⟨Z1611,(R (R Z5641 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u45 Z2336 45),(R (R Z7181 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3763,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u23 Z1206 23),Z5029,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1876,(R (R Z5852 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u45 Z622 45),Z4206,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1340,Z5197,Z1340,Z1340⟩,⟨Z2048,(R (R Z6771 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u56 Z2844 56),Z7458,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨Z166,Z3324,Z7782,Z166⟩,⟨Z1001,(R Z4733 u78 78),Z1001,Z1001⟩,⟨Z1517,Z5402,Z1517,Z1517⟩,⟨(R u107 Z2241 107),Z7007,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u23 Z310 23),Z3598,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1128,(R (R Z4896 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5686,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z7229,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨(R Z1248 u87 87),(R Z5067 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z6170 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R (R Z7371 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨(R u28 Z1365 28),Z5240,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2064,Z6813,Z2064,Z2064⟩,⟨(R u113 Z2928 113),Z7507,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39625 ok39625)
