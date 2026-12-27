import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s39012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 6272631656766815633428) (lf 57349)) (node (lf 10551960982613777367054) (lf 112163273048140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 93696104730989123407855638) (lf 6715398563727063498796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 1062972118746890278) (lf 6510288921) (lf 6510288921))) (node (node (lf 40134926082057) (lf 3391797) (lf 97867272749106) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 9150449830861283524624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058221) (lf 9150449851752004452406) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1071979319612260414) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3211625) (lf 7010609516003201613862) (lf 43432789811215)) (node (lf 7315234829) (lf 756691601501437980) (lf 7315234829) (lf 7315234829)) (node (lf 15503777927) (lf 122604673761288) (lf 15503777927) (lf 15503777927)) (node (lf 16712016041) (lf 1098953083654176776) (lf 16712016041) (lf 16712016041))) (node (node (lf 117110136283269) (lf 109964249595932) (lf 8781532987974186729532) (lf 117110136283269)) (node (lf 1369119578441187344) (lf 7084333437505344225310) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16040714383) (lf 1004406080929234964) (lf 16040714383) (lf 16040714383)) (node (lf 136905641205941) (lf 6936777489418304241676) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1597575) (lf 3375385) (lf 8560054943508725055508) (lf 1597575)) (node (lf 105563922088088) (lf 756683904920027152) (lf 105563922088088) (lf 105563922088088)) (node (lf 66524279136309) (lf 9150503889449974857772) (lf 66524279136309) (lf 66524279136309)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963))) (node (node (lf 6198790635083801870468) (lf 3244351) (lf 6567788577942053109796) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 83571339657240) (lf 2751766537) (lf 2751766537)) (node (lf 12953575599) (lf 918839883542921280) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 720652915320127496) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3482023) (lf 882798990016839722) (lf 113810124955783)) (node (lf 1062944631225090188) (lf 810742494416699420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 950349690724188172) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6051198665889813790732) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 878300894658461736) (lf 12282175639) (lf 12282175639)) (node (lf 16308920467) (lf 954849990877544478) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 116010423418930) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 8781496932788888633356) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 7231970434992514236436) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 711647914417700880) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94300641436780481642561560) (lf 7600923345159537033262) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1663131) (lf 1062972119552196658) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3457357) (lf 7010564478907416199204) (lf 11476787339)) (node (lf 127554691580040) (lf 7822194189957278826520) (lf 127554691580040) (lf 127554691580040)) (node (lf 532541) (lf 954875277631717452) (lf 532541) (lf 532541)) (node (lf 15906676933) (lf 738678308946083848) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956877) (lf 3408255) (lf 846774590507515954) (lf 9731956877)) (node (lf 61026049810471) (lf 98964502642716) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 1004384090293698574) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 846764700271607820) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929301) (lf 819750794189783086) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 810740298346299432) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 950357388916310052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 1071946882005975076) (lf 2617368583)) (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 855787295240175770) (lf 9150449850652492824628) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 134155384815672) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3539287) (lf 7231979450987862016036) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 819738703521300504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 1004379691844468744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 747672308692598792) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074131) (lf 107212584484888) (lf 1044938474622779448) (lf 46730922074131)) (node (lf 855780147877691534) (lf 116554675683356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 1044957718626762766) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 6567788564747913576460) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 107214598307894) (lf 10671579283) (lf 10671579283)) (node (lf 103915996881045) (lf 9150485872852442087464) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023635) (lf 1099000915631702052) (lf 2023635) (lf 2023635)) (node (lf 8523620417) (lf 8560136005003482988558) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 7010501419716539875348) (lf 155655)) (node (lf 105014031999119) (lf 116559172075604) (lf 105014031999119) (lf 105014031999119)) (node (lf 100617327796375) (lf 7527082324569524437036) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 1099000915765919782) (lf 16711885013) (lf 16711885013))) (node (node (lf 79791760605869320014209030) (lf 3359031) (lf 107762877497400) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 918813497277120528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 918834387998048310) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 1099000917779185732) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3342697) (lf 8781496947082539794470) (lf 43433863667727)) (node (lf 103915460059301) (lf 783718697226534940) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166948361) (lf 950367282642059272) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 8707709954294892953608) (lf 1925227) (lf 1925227))) (node (node (lf 7822230218758660702340) (lf 10939531292) (lf 8781713131959281877052) (lf 7822230218758660702340)) (node (lf 1466419) (lf 810734802801426462) (lf 1466419) (lf 1466419)) (node (lf 1695949) (lf 1044951121959649300) (lf 1695949) (lf 1695949)) (node (lf 1117027414004498612) (lf 8707664920497642422284) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1335443) (lf 3490073) (lf 801722101290909716) (lf 1335443)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 66524279136281) (lf 954857685445673004) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 1098994318964588586) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399558) (lf 3547567) (lf 8781397866791225835556) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691307167) (lf 9150512907644345892928) (lf 106115691307167) (lf 106115691307167)) (node (lf 7047258149) (lf 630578718380752904) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7010609518202224869418) (lf 7600842263877932630150)) (node (lf 3154468903) (lf 94566456066076) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 1004396184787566604) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 666609714423037964) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 92369916510248) (lf 12282224791) (lf 12282224791)) (node (lf 31339638579237) (lf 774711501327269928) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 116011094507580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077753) (lf 8781532961585907662860) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 8707745989688981749780) (lf 11074084997)) (node (lf 99517413531813) (lf 7527028265980833103888) (lf 99517413531813) (lf 99517413531813)) (node (lf 16845889725) (lf 918829989951537198) (lf 16845889725) (lf 16845889725)) (node (lf 6510321749) (lf 116011093688376) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3408207) (lf 846766893926121508) (lf 1155085)) (node (lf 10994736874783114616866) (lf 783709904489005080) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12953567420) (lf 1117004866230616140) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 882793497022201864) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3539327) (lf 1098976173398360114) (lf 88520417976457)) (node (lf 61027123585063) (lf 100064014286876) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285601103884) (lf 950350790370050062) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943791) (lf 1071944681640542220) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307817394325) (lf 918841538044854318) (lf 119307817394325) (lf 119307817394325)) (node (lf 64325524299813) (lf 7527091329569755938856) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 950362886474530852) (lf 729111) (lf 729111)) (node (lf 958525) (lf 8781388847497343172622) (lf 958525) (lf 958525)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 91270202982438) (lf 13355786375)) (node (lf 88859811120685952419553314) (lf 9150368766067990708240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126003272882405530) (lf 9150503893848021368884) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778271) (lf 1004410481660166204) (lf 778271) (lf 778271))) (node (node (lf 112711552835717) (lf 3318163) (lf 9003074047650059616292) (lf 112711552835717)) (node (lf 3020251149) (lf 900803494800850968) (lf 3020251149) (lf 3020251149)) (node (lf 117111478853765) (lf 1004384089891045384) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 6567806576947399835656) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 882809985133166648) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 136347898544156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 1071979316391034894) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 8707610877302113878028) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 900827140743299136) (lf 1269899) (lf 1269899)) (node (lf 846776247694688404) (lf 9150503887250951602216) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826967) (lf 91265035599910) (lf 1826967) (lf 1826967)) (node (lf 8120967233) (lf 8560145012202737745934) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 747678905762365460) (lf 1106053)) (node (lf 8191210140627843072142) (lf 10939777120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1107989974220161190) (lf 819749696624312364) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711884953) (lf 950362886877184042) (lf 16711884953) (lf 16711884953))) (node (node (lf 110512261111943) (lf 3211577) (lf 855787294031331388) (lf 110512261111943)) (node (lf 22542605918217) (lf 1116971880478933008) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956063) (lf 1116992771199860790) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 1071984269629177960) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3309933) (lf 9003074048749571244070) (lf 96216999387271)) (node (lf 130304812884139) (lf 900812289282998300) (lf 130304812884139) (lf 130304812884139)) (node (lf 12101532535098123517960) (lf 1062972116733624328) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 756691601501478942) (lf 2080579607) (lf 2080579607)) (node (lf 11289920812058490978322) (lf 7600923336363444011038) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1679505) (lf 1071972719723921428) (lf 1679505) (lf 1679505)) (node (lf 1117027413064843444) (lf 1044912086343680012) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8707664924895688933396) (lf 872488965)) (node (lf 1351843) (lf 79173293146128) (lf 1351843) (lf 1351843)) (node (lf 66524279119897) (lf 94566456492076) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810587) (lf 950362887414054962) (lf 1810587) (lf 1810587))) (node (node (lf 1812045835) (lf 3260741) (lf 6936741473815424745508) (lf 1812045835)) (node (lf 57728185999369) (lf 7527028270378879615000) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015642808479) (lf 1116998268757999680) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852564549) (lf 7010402333927667777544) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3219847) (lf 8781496949281563050026) (lf 1187857)) (node (lf 4228243495) (lf 954858784151683100) (lf 4228243495) (lf 4228243495)) (node (lf 15772262603) (lf 1004410478438940684) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759301641) (lf 918841537910636588) (lf 31337759301641) (lf 31337759301641)) (node (lf 33538661834773) (lf 7527055300772736909352) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 127558315409512) (lf 134704738771141) (lf 134704738771141)) (node (lf 1121531563521933528) (lf 6936642382528994508814) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 765702107344224292) (lf 13221601413)) (node (lf 125906229469349) (lf 9150341744470226436112) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684976283) (lf 954858786970566702) (lf 12684976283) (lf 12684976283)) (node (lf 6241820749) (lf 116011630624824) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3375445) (lf 1071946878650089508) (lf 42334217707533)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 12953551008) (lf 113258154164302) (lf 12953551008) (lf 12953551008)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 720655664502898824) (lf 878294295977984016) (lf 8707746006181656166450) (lf 720655664502898824)) (node (lf 131403384971431) (lf 927851479636181020) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 950357387439915022) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 738667308461096972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972865490711134356) (lf 918841538447507508) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93091568025196665124454420) (lf 7379562412976084877352) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 974871) (lf 950367284521107492) (lf 974871) (lf 974871)) (node (lf 14020074998952721350716) (lf 8560054940210190172174) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 11208417415) (lf 3309873) (lf 801734202898137130) (lf 11208417415)) (node (lf 96218610196615) (lf 810727104206766096) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575901) (lf 954862083492184116) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1062965523153518652) (lf 843877) (lf 843877))) (node (node (lf 918828891648401546) (lf 3473761) (lf 8707628905994274553894) (lf 918828891648401546)) (node (lf 33538124898317) (lf 927825092565123096) (lf 33538124898317) (lf 33538124898317)) (node (lf 7822338331541218279556) (lf 1004392885984198664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016103) (lf 8781415865796572561416) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980840616371454885892) (lf 107212585287704) (lf 1071984262045827128) (lf 83418980840616371454885892)) (node (lf 3154452497) (lf 7822176178857304195102) (lf 3154452497) (lf 3154452497)) (node (lf 12322920488879339945998) (lf 950349691261059092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121131093) (lf 6936741460621285212172) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478164998020038606868) (lf 105559559266368) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1098981675319459988) (lf 9150512894450206359592) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002143725928598) (lf 950362886608748582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227907) (lf 801728704534691860) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 765693304271880212) (lf 1597573)) (node (lf 106113677910161) (lf 6346364587667236257808) (lf 106113677910161) (lf 106113677910161)) (node (lf 9076653868811560468630) (lf 900814489917128748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 950367284923760682) (lf 1007709) (lf 1007709))) (node (node (lf 92919001391241) (lf 3178813) (lf 1071960076145508412) (lf 92919001391241)) (node (lf 31338833174537) (lf 819738698689249304) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216607263) (lf 900825485033406528) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 1099008065611399276) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3244399) (lf 8560090984400371990570) (lf 96217938911371)) (node (lf 130303739076749) (lf 92365419511836) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1099000913752653832) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 7010402336126691033100) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691175943) (lf 954870333990141982) (lf 3691175943) (lf 3691175943)) (node (lf 12148170899) (lf 918821193858514974) (lf 12148170899) (lf 12148170899)) (node (lf 696403) (lf 116009618112550) (lf 696403) (lf 696403)) (node (lf 16712130803) (lf 7010609501709550452748) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 882786895388934164) (lf 1409392645)) (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 94300641436780481776877608) (lf 7084369475098456277038) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728715) (lf 950367285460631602) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3424585) (lf 8707628904894762926116) (lf 9597722763)) (node (lf 128104447385737) (lf 756688308737998872) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592313) (lf 954873080621727816) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 6936642379230459625480) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140957193) (lf 3473789) (lf 8707908131370195288106) (lf 1140957193)) (node (lf 7449600047) (lf 864790088797028380) (lf 7449600047) (lf 7449600047)) (node (lf 15772246155) (lf 1071979316256817164) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 738678309214519308) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 107213927219244) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64324987412501) (lf 9150368779262130241576) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 950350791846445092) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708339416) (lf 765699907113009166) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 855774099891798052) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 7379472327789397770256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16845889715) (lf 7527091336166825705524) (lf 16845889715) (lf 16845889715)) (node (lf 6241755165) (lf 129757338239032) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136196747268) (lf 3490133) (lf 8560136017098110894116) (lf 81000834017453136196747268)) (node (lf 15772000427) (lf 9150395792063801491480) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 1117009264277127252) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 6936714436824497684488) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 8781713126461723738162) (lf 10403094675)) (node (lf 105015105872015) (lf 1117004865827602460) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 950362884998135822) (lf 15906611405) (lf 15906611405)) (node (lf 1941737) (lf 8707601870102859120652) (lf 1941737) (lf 1941737))) (node (node (lf 1269787) (lf 98966986276916) (lf 1269787) (lf 1269787)) (node (lf 134702859460787) (lf 864783495888109608) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777863) (lf 1062972118612672548) (lf 1777863) (lf 1777863)) (node (lf 1040481) (lf 9002812826777043746830) (lf 1040481) (lf 1040481)))) (node (node (node (lf 22541666164743) (lf 3227955) (lf 1044928582776586282) (lf 22541666164743)) (node (lf 100617059360903) (lf 819734305474789392) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 98964503003188) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 1071979319478042684) (lf 942183) (lf 942183))) (node (node (lf 17043571204107) (lf 3195235) (lf 855775192826708006) (lf 17043571204107)) (node (lf 3020201997) (lf 954846692342661144) (lf 3020201997) (lf 3020201997)) (node (lf 1630279) (lf 1004396184519131144) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 846751500763332616) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136283283) (lf 107214061027356) (lf 8707718990081450033212) (lf 117110136283283)) (node (lf 4362444817) (lf 6715389548831227346974) (lf 4362444817) (lf 4362444817)) (node (lf 16040714443) (lf 950357387842568212) (lf 16040714443) (lf 16040714443)) (node (lf 136905641320661) (lf 8707628891700623392780) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 65424767508531) (lf 954855488435683368) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901717) (lf 1004407181648838694) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1044923084413141012) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 6567779561946705330196) (lf 90117)) (node (lf 88521357582479) (lf 112163273293900) (lf 88521357582479) (lf 88521357582479)) (node (lf 93696104730989123407757334) (lf 783720899605282860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 1071972720931880998) (lf 5973286937) (lf 5973286937))) (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 1098976176351641650) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 864770301748576272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115557138605) (lf 864791192469504054) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892581) (lf 1062965523690389572) (lf 1892581) (lf 1892581))) (node (node (lf 43433863553039) (lf 3228009) (lf 7231970444888118886438) (lf 43433863553039)) (node (lf 33538124849165) (lf 900806791724777500) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 950362884595482632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 7010609499510527197192) (lf 15638012073) (lf 15638012073))) (node (node (lf 810731505810817156) (lf 112163272884252) (lf 8707908141265799938108) (lf 810731505810817156)) (node (lf 1369129474180087824) (lf 783713203023888414) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 113813078204559) (lf 950363984912433172) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641074869) (lf 7010564465713276665868) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1204363) (lf 3408153) (lf 8707628896098669903892) (lf 1204363)) (node (lf 105563922088080) (lf 774698303697944592) (lf 105563922088080) (lf 105563922088080)) (node (lf 35737953558553) (lf 918828890439909420) (lf 35737953558553) (lf 35737953558553)) (node (lf 614427) (lf 1062972119015325738) (lf 614427) (lf 614427))) (node (node (lf 7379382255801213173892) (lf 3277119) (lf 747687701855387684) (lf 7379382255801213173892)) (node (lf 7046766629) (lf 711652310450946072) (lf 7046766629) (lf 7046766629)) (node (lf 12953575583) (lf 9150503900445091135552) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 6051162634893771505672) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198828687) (lf 3178869) (lf 1044928579018096682) (lf 113811198828687)) (node (lf 1062952877763674252) (lf 918828887084204060) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638143177) (lf 1004392886252634124) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 6124985642184786214924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 8929043885775664726162) (lf 1116979577060327454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 122607493185586) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 9002857861673805905932) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 8707709960891962720276) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 6420223621556246741008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341491) (lf 864786792409727022) (lf 12819341491) (lf 12819341491)) (node (lf 2056347) (lf 1071972721737187378) (lf 2056347) (lf 2056347))) (node (node (lf 13624270987) (lf 3490125) (lf 8707664933691781955620) (lf 13624270987)) (node (lf 127554691563656) (lf 774702705234247704) (lf 127554691563656) (lf 127554691563656)) (node (lf 532537) (lf 954875279644983372) (lf 532537) (lf 532537)) (node (lf 15906676901) (lf 765699906710355976) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992841) (lf 3441023) (lf 855781789896474674) (lf 88520417992841)) (node (lf 61027123585067) (lf 864791188308672540) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124504285601153092) (lf 122606285078542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584176538449985582) (lf 882793497290637324) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 84122774184073) (lf 878301994572759086) (lf 84122774184073) (lf 84122774184073)) (node (lf 64325255864357) (lf 9150395800859894513704) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1004400584444756004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007725) (lf 6272631653468280750094) (lf 1007725) (lf 1007725)))) (node (node (node (lf 9597689991) (lf 3260715) (lf 1098968479770247204) (lf 9597689991)) (node (lf 30239724216359) (lf 7084333429808762830864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126004373065187498) (lf 864790092957876276) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794719) (lf 950363987596787772) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3359067) (lf 8707718976887310499876) (lf 95117487743109)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 950337595827666952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 6936723444023752441864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 878294296514854936) (lf 1062952873400696888) (lf 46731190509587)) (node (lf 1071961176664260774) (lf 116556688949276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 1062965520066510862) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 747674507715854348) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 1116992771199623222) (lf 10671579275) (lf 10671579275)) (node (lf 134702859460773) (lf 900812292907139112) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728663) (lf 950352991003951142) (lf 1728663) (lf 1728663)) (node (lf 991329) (lf 8707709957593427836942) (lf 991329) (lf 991329))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 7231862348601457147924) (lf 155659)) (node (lf 8191075032088930599054) (lf 116561319559252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015642742935) (lf 7822230229749414133804) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 950357389318963242) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 127554087092280) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 927820694518611984) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 927841587252805686) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 1062977069569114216) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3178861) (lf 9002857875967457067046) (lf 87420906365067)) (node (lf 95119232770189) (lf 810740295393411100) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 1044951121154342920) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8781496930589865377800) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 13087014940) (lf 9003074060844199149628) (lf 954862087049461892)) (node (lf 11289650596080848748562) (lf 819742000042917918) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1695945) (lf 1044957719029415956) (lf 1695945) (lf 1695945)) (node (lf 1117027414004367540) (lf 9002812825677532119052) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1597587) (lf 3522841) (lf 6936777493816350752788) (lf 1597587)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 35737953542185) (lf 9150539918246993887276) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 1099000916034355242) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399556) (lf 3178821) (lf 9002758795676143108132) (lf 7379454317793767399556)) (node (lf 3825541129) (lf 6715371531134182948888) (lf 3825541129) (lf 3825541129)) (node (lf 12819292335) (lf 927847084810944576) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 6936606350433440595976) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574581174410) (lf 3252619) (lf 7231970447087142141994) (lf 7600842271574581174410)) (node (lf 4228243499) (lf 864786790262095900) (lf 4228243499) (lf 4228243499)) (node (lf 5302231115) (lf 122604942196748) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 6936642381429482881036) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159239) (lf 107213659029544) (lf 12282159239) (lf 12282159239)) (node (lf 31339638579221) (lf 774711503340535848) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 122608164274236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121032761) (lf 9003056020057410568204) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 8707908119275567382548) (lf 13221568645)) (node (lf 95119098552453) (lf 7600815242275805528080) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685041835) (lf 927837187193028654) (lf 12685041835) (lf 12685041835)) (node (lf 6510321741) (lf 122608163455032) (lf 6510321741) (lf 6510321741))) (node (node (lf 15944059559941) (lf 3440975) (lf 855774093315080228) (lf 15944059559941)) (node (lf 90068884478223274941366282) (lf 9150368770466037219352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115624304800) (lf 954876377143345230) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 1044923083607834632) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 3277185) (lf 9002857882564526833714) (lf 9731940489)) (node (lf 61026049777679) (lf 954868679756480540) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 1004393985898496014) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 1098966279404814348) (lf 16040911055) (lf 16040911055))) (node (node (lf 119307817394313) (lf 107214061436974) (lf 119307817394313) (lf 119307817394313)) (node (lf 64325524299797) (lf 7822239234749645635624) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 1004406082002976804) (lf 680007) (lf 680007)) (node (lf 892989) (lf 6936723447322287325198) (lf 892989) (lf 892989)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 846768000148668454) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 783705508455759888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126004372394033306) (lf 918833288486420532) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827023) (lf 1044951124644003900) (lf 1827023) (lf 1827023))) (node (node (lf 774698310208405636) (lf 3375457) (lf 9003083054849314373668) (lf 774698310208405636)) (node (lf 7315234859) (lf 900803496814116888) (lf 7315234859) (lf 7315234859)) (node (lf 125908377247941) (lf 116009215262728) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 6936741458422261956616) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801187861) (lf 918841536568459288) (lf 1071961172301299768) (lf 46732801187861)) (node (lf 3154485289) (lf 6420223629252828135454) (lf 3154485289) (lf 3154485289)) (node (lf 61028197556295) (lf 1099000914155307022) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 8781397853597086302220) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537050976269) (lf 918841539252813888) (lf 33537050976269) (lf 33537050976269)) (node (lf 1098981675319574692) (lf 918826691416653864) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023623) (lf 116009617260582) (lf 2023623) (lf 2023623)) (node (lf 1729451534196670528) (lf 8781713106670514438158) (lf 1729451534196670528) (lf 1729451534196670528))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 6936723450620822208532) (lf 1138821)) (node (lf 8191210140077751713934) (lf 13087260768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1107989974220161174) (lf 819749698637578284) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117012018828214424) (lf 1004406082405629994) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 84122371432581) (lf 3227961) (lf 882808891795603516) (lf 84122371432581)) (node (lf 3825541159) (lf 79173293703184) (lf 3825541159) (lf 3825541159)) (node (lf 34638307647519) (lf 100064014630966) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 1099005866588143720) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3342701) (lf 801734195918815274) (lf 96217938927759)) (node (lf 130303739125901) (lf 918826688060915740) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 1071972718918615048) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 6124958620587021942796) (lf 16846266603) (lf 16846266603))) (node (node (lf 1677910023) (lf 878297595452440606) (lf 1677910023) (lf 1677910023)) (node (lf 12282405043) (lf 864777996316704798) (lf 12282405043) (lf 12282405043)) (node (lf 1646737) (lf 1098994317488193556) (lf 1646737) (lf 1646737)) (node (lf 2023543) (lf 1062926485121597452) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 1368227) (lf 6198817656675055681552) (lf 1368227) (lf 1368227)) (node (lf 35737953443865) (lf 1116987274044571692) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1004406082942500914) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3293509) (lf 7010528450110397169700) (lf 2885787659)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 864796144030826654) (lf 105561572769856) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564517) (lf 720657313366704136) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3391869) (lf 9002857878166480322602) (lf 9346855575561)) (node (lf 3154436111) (lf 95663954444316) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 1044957718492545036) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 8707529812508821061644) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759285257) (lf 94564442800163) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325524299827) (lf 7600842277067709333544) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771093) (lf 129757338665068) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905708437736) (lf 8707529813608332689422) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 801730904363253796) (lf 11074183301)) (node (lf 99517413499013) (lf 756683910691487760) (lf 99517413499013) (lf 99517413499013)) (node (lf 16845873323) (lf 1116988373153349678) (lf 16845873323) (lf 16845873323)) (node (lf 761941) (lf 127557509644344) (lf 761941) (lf 761941))) (node (node (lf 42334217805837) (lf 3391829) (lf 1098968476816965668) (lf 42334217805837)) (node (lf 96218878664843) (lf 7527082313574408159256) (lf 96218878664843) (lf 96218878664843)) (node (lf 565315) (lf 1117005965742243918) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 6272631650169745866760) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 8707908135768241799218) (lf 3422724115)) (node (lf 105015105904783) (lf 109957605818396) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871693) (lf 1004400582968360974) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960233) (lf 6936714439023520940044) (lf 16040960233) (lf 16040960233))) (node (node (lf 972861642219094152) (lf 954870335466537012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93091568025198314593222676) (lf 7527136365566029725736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038938879508502) (lf 1044951123033391140) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523735103) (lf 8707628892800135020558) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 93469226237994) (lf 13356032135)) (node (lf 127005338443943) (lf 810727106220032016) (lf 127005338443943) (lf 127005338443943)) (node (lf 33538661785629) (lf 9150539922645040398388) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 1062952873400983612) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3514795) (lf 801731996895559718) (lf 918828891447050372)) (node (lf 59927477723179) (lf 927825094578389016) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412634141899923931268) (lf 950350789967396872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 6936777487219280986120) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371656237060) (lf 107212987154460) (lf 1099005860212703288) (lf 83418980840616371656237060)) (node (lf 4362461201) (lf 756691605259616286) (lf 4362461201) (lf 4362461201)) (node (lf 12322920488879339913230) (lf 950350790772703252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121131061) (lf 7010528436916257636364) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020038606860) (lf 107215269396544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499191) (lf 927833890671411240) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 846767995786592294) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 87970862792724) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 6936741465019331723284) (lf 1138823)) (node (lf 106113677861009) (lf 7084234350616960499728) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737953558581) (lf 900814491930394668) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 1004410480452206634) (lf 761883) (lf 761883))) (node (node (lf 110511187435657) (lf 3244349) (lf 882809991307231294) (lf 110511187435657)) (node (lf 57728185999399) (lf 864774695634042904) (lf 57728185999399) (lf 57728185999399)) (node (lf 11732696719620923899950) (lf 9150485886046581620800) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819))) (node (node (lf 113810124955787) (lf 3260783) (lf 8707664936990316838954) (lf 113810124955787)) (node (lf 130304812884109) (lf 1116985074618007580) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012101) (lf 1004380791624548364) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 7231763265011608305676) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 107212987695134) (lf 10268893331) (lf 10268893331)) (node (lf 16308936883) (lf 927828391100006430) (lf 16308936883) (lf 16308936883)) (node (lf 1745107) (lf 122606687879206) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 7231970430594467725324) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 1062930883168108564) (lf 2483134469)) (node (lf 29140078370853) (lf 7084261372214724771856) (lf 29140078370853) (lf 29140078370853)) (node (lf 94300641436780481776877592) (lf 819750796135940142) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2056403) (lf 1004410480989077554) (lf 2056403) (lf 2056403))) (node (node (lf 10403029131) (lf 3457353) (lf 9002776810074652622884) (lf 10403029131)) (node (lf 92919873962120) (lf 6641602569237720039448) (lf 92919873962120) (lf 92919873962120)) (node (lf 532543) (lf 1117002666804510792) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 7010429355525432049672) (lf 15638241477) (lf 15638241477))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 8781695107665167712298) (lf 1224988445433233416)) (node (lf 7449468943) (lf 927840484519739420) (lf 7449468943) (lf 7449468943)) (node (lf 8634004080183119200394) (lf 1098994316951322636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 765699906978791436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84628054252196339615170568) (lf 94568939765804) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538930286629) (lf 783718702595293224) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 1004393987374891044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905574121688) (lf 846764700405825550) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1105927) (lf 3326247) (lf 882795697656070180) (lf 1105927)) (node (lf 8412490009117514285188) (lf 7600833256674315042832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819194011) (lf 819754094670823476) (lf 12819194011) (lf 12819194011)) (node (lf 761885) (lf 130856044576824) (lf 761885) (lf 761885))) (node (node (lf 81000834017453136398098436) (lf 3539285) (lf 8707709969688055742500) (lf 81000834017453136398098436)) (node (lf 11745452171) (lf 810731504266543128) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 136347898544224) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 107212048171024) (lf 9003074055346641010738) (lf 12013707411)) (node (lf 131404458746023) (lf 112158642372636) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738445) (lf 1004406080526581774) (lf 14832738445) (lf 14832738445)) (node (lf 15973843176) (lf 8781388846397831544844) (lf 15973843176) (lf 15973843176))) (node (node (lf 2080612379) (lf 107214464335924) (lf 2080612379) (lf 2080612379)) (node (lf 99517816152213) (lf 7527172394363048755240) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 1071972720797663268) (lf 2023641) (lf 2023641)) (node (lf 1040449) (lf 846754799298215950) (lf 1040449) (lf 1040449)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 1062942981286101034) (lf 22541666230281)) (node (lf 127005875364007) (lf 7527136352371890192400) (lf 127005875364007) (lf 127005875364007)) (node (lf 11658630518499183001628) (lf 1116991672091082804) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 942187) (lf 1098994320172548156) (lf 942187) (lf 942187))) (node (node (lf 43431850270731) (lf 3228003) (lf 1044926379994841126) (lf 43431850270731)) (node (lf 7315234853) (lf 1116976278525444120) (lf 7315234853) (lf 7315234853)) (node (lf 5302198343) (lf 950357387037261832) (lf 5302198343) (lf 5302198343)) (node (lf 15638241449) (lf 855758700152291336) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516071190661) (lf 98966985670684) (lf 8781505966376422457404) (lf 99516071190661)) (node (lf 4362412049) (lf 774706003769131038) (lf 4362412049) (lf 4362412049)) (node (lf 13893197967) (lf 116008409301012) (lf 13893197967) (lf 13893197967)) (node (lf 136905641320629) (lf 8781415867995595816972) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960965571011592206) (lf 954873085252239432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638441930791) (lf 1116985074618466344) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 950367284655325222) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 1062937482922655764) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 738671706507608084) (lf 155653)) (node (lf 105014166282391) (lf 113262784675918) (lf 105014166282391) (lf 105014166282391)) (node (lf 93696104730988573316399126) (lf 9150368781461153497132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901657) (lf 1071979318001647654) (lf 8120901657) (lf 8120901657))) (node (node (lf 79791760605864921497911300) (lf 3506485) (lf 103364830920760) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 918813495263854608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105565801316524) (lf 900819989488533558) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349))) (node (node (lf 43432789794827) (lf 3260777) (lf 8560136018197622521894) (lf 43432789794827)) (node (lf 59926403915789) (lf 86867861291036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1004406080123928584) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 7231970428395444469768) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954846693886673028) (lf 116559171977244) (lf 8781695117560772362300) (lf 954846693886673028)) (node (lf 1369129474180055056) (lf 783713205037154334) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 131405532684431) (lf 950367283447365652) (lf 131405532684431) (lf 131405532684431)) (node (lf 134705544077493) (lf 7231925394598193938444) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335435) (lf 3424537) (lf 8781415872393642328084) (lf 1335435)) (node (lf 864779649745617040) (lf 783705503086903312) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 66524816023607) (lf 927836087681400876) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007643) (lf 1071972721200316458) (lf 1007643) (lf 1007643))) (node (node (lf 7379454313395251101828) (lf 3326271) (lf 6936723459416915230756) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 711652312464211992) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691372719) (lf 918839885556187200) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852597349) (lf 6272523563778688778248) (lf 7852597349) (lf 7852597349))) (node (node (lf 6420178585566483398790) (lf 3195253) (lf 1062942977796014122) (lf 6420178585566483398790)) (node (lf 1062952877763625100) (lf 954857684640038940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638012041) (lf 1004393985764278284) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 92369916264488) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 86869875097630) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 14161281080) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 8707718963693170966540) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 8781496937186935144468) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 6641584550441164013584) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819341483) (lf 864786794422992942) (lf 12819341483) (lf 12819341483)) (node (lf 9224371956932425629850) (lf 1098994319501459506) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624500363) (lf 3539277) (lf 8781451909986754379812) (lf 13624500363)) (node (lf 1400875) (lf 9150359763266782461976) (lf 1400875) (lf 1400875)) (node (lf 106115691421857) (lf 1117004865827766348) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 87970057486344) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956873) (lf 3473791) (lf 1044932977064607794) (lf 9731956873)) (node (lf 61026049810447) (lf 954863182198259740) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249052438445024641036) (lf 950349690858405902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13503584176538181550126) (lf 1044923083876270092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520954929289) (lf 878307492130979886) (lf 88520954929289) (lf 88520954929289)) (node (lf 64325255864341) (lf 810740300359565352) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 116009483042852) (lf 729159) (lf 729159)) (node (lf 1007677) (lf 6567779558648170446862) (lf 1007677) (lf 1007677)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 765703206855852070) (lf 10134560903)) (node (lf 30239724199943) (lf 7527055287578597376016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1126004373065187482) (lf 900818889976905780) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 778319) (lf 1004407183125233724) (lf 778319) (lf 778319))) (node (node (lf 112709673787525) (lf 3391835) (lf 8781695104366632828964) (lf 112709673787525)) (node (lf 3020251173) (lf 864774697781821464) (lf 3020251173) (lf 3020251173)) (node (lf 117111747322053) (lf 1004380791356112904) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 7010510420318724866056) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 878296495538143256) (lf 1071960072789655608) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 136347495694364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 1062972117136277518) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662515) (lf 6936723446222775697420) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 100066497904694) (lf 1302683) (lf 1302683)) (node (lf 134702859460757) (lf 7822338313941447966760) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827015) (lf 1004396186532397094) (lf 1827015) (lf 1827015)) (node (lf 991297) (lf 8781496933888400261134) (lf 991297) (lf 991297))))) (node (node (node (node (lf 548883) (lf 3293453) (lf 8707601874500905631764) (lf 548883)) (node (lf 8191210140627843104918) (lf 116561319805012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 135802505322663) (lf 810742497369554988) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 116009885696042) (lf 16711885001) (lf 16711885001))) (node (node (lf 84122371432583) (lf 3522871) (lf 129753110380600) (lf 84122371432583)) (node (lf 2751782949) (lf 954842292282884112) (lf 2751782949) (lf 2751782949)) (node (lf 35738356146207) (lf 954863183003811894) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 1062977070374420584) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3195245) (lf 8781695105466144456742) (lf 96216999387275)) (node (lf 130303739125925) (lf 819747494782369820) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098123534404) (lf 1044957718224109576) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742763) (lf 9002857859474782650376) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087250813060) (lf 10939777052) (lf 9003083068043453907004) (lf 954862087250813060)) (node (lf 11289920813158069854242) (lf 819742002056183838) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1695889) (lf 1062965520469164052) (lf 1695889) (lf 1695889)) (node (lf 9150688575524852891828) (lf 846753699786588172) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7010564470111323176980) (lf 7158066364012550996100)) (node (lf 352291) (lf 79171279880208) (lf 352291) (lf 352291)) (node (lf 35737953542169) (lf 954857687458938924) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 116010422566962) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3195205) (lf 6567806592340562624548) (lf 1138699)) (node (lf 7046897705) (lf 7084306412609045069848) (lf 7046897705) (lf 7046897705)) (node (lf 12819292319) (lf 954868680561950784) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 6272532570977943535624) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574581174406) (lf 3449251) (lf 8560136020396645777450) (lf 7600842271574581174406)) (node (lf 3154468879) (lf 900815587817930780) (lf 3154468879) (lf 3154468879)) (node (lf 7181295691) (lf 950362884863918092) (lf 7181295691) (lf 7181295691)) (node (lf 15906726061) (lf 7010429357724455305228) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 878300894926897196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325255864371) (lf 6715398561528040243240) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 116011228725310) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 9003074034455920082956) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 9003074038853966594068) (lf 10000375941)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685041819) (lf 927837189206294574) (lf 12685041819) (lf 12685041819)) (node (lf 794717) (lf 116011227922488) (lf 794717) (lf 794717))) (node (node (lf 24740957921293) (lf 3457359) (lf 1044925280483213348) (lf 24740957921293)) (node (lf 10994736873683535806474) (lf 783709906502271000) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 106115624304800) (lf 954876379156611150) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449944167) (lf 1062937482117349384) (lf 7449944167) (lf 7449944167))) (node (node (lf 10805715085) (lf 878288798419763216) (lf 9002866889763781591090) (lf 10805715085)) (node (lf 105015105904807) (lf 105559559241756) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980237) (lf 950352989393338382) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 6272631652368769122316) (lf 16040911023) (lf 16040911023))) (node (node (lf 720660063086346376) (lf 107214061682734) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 64324987297813) (lf 819747497601056808) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 950363985986175012) (lf 974919) (lf 974919)) (node (lf 761917) (lf 8707610878401625505806) (lf 761917) (lf 761917)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 855775199403425830) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 7084360451406527102992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 927840485727911988) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 1044957721713770556) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3408225) (lf 6936741474914936373286) (lf 918813498284261508)) (node (lf 24741897609229) (lf 918817893310365720) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 122606285029384) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 7010528434717234380808) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 83417800140907063963435012) (lf 107212585041944) (lf 1098982770468175928) (lf 83417800140907063963435012)) (node (lf 3154485265) (lf 6715371534432717832222) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879339946054) (lf 116009215361044) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224480056519836713138) (lf 6567806579146423091212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 105559559241763) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1098981675319574676) (lf 7822347321140702724136) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1630359) (lf 122606687027238) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 738678309751390228) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 7231871355800711905300) (lf 1204357)) (node (lf 88521357598865) (lf 136352529105016) (lf 88521357598865) (lf 88521357598865)) (node (lf 1107986125593821334) (lf 864785692898099244) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761939) (lf 950363986388828202) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3277113) (lf 1044938478381236284) (lf 92919001325701)) (node (lf 2751782921) (lf 1116971880881782800) (lf 2751782921) (lf 2751782921)) (node (lf 69823216672815) (lf 1116992771602710582) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 1099005867393450088) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3162479) (lf 6936777505910978658346) (lf 113810124972175)) (node (lf 103915460010125) (lf 927833887449874460) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 1071979315988381704) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 639588116658765836) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691192343) (lf 900827138461597726) (lf 3691192343) (lf 3691192343)) (node (lf 100617462112403) (lf 864777998329970718) (lf 100617462112403) (lf 100617462112403)) (node (lf 113263389507728) (lf 1099000914557960212) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121147447) (lf 1071933684510556172) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 846758097833099284) (lf 2483101701)) (node (lf 1400995) (lf 6346391609265000529936) (lf 1400995) (lf 1400995)) (node (lf 66524816023577) (lf 810743596881182766) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 950363986925699122) (lf 2056415) (lf 2056415))) (node (node (lf 5033271307) (lf 3342661) (lf 7231889378995314442276) (lf 5033271307)) (node (lf 128104447402149) (lf 756688306724732952) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 1116998269160849472) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 6051198663690790535176) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973581) (lf 3416479) (lf 8560145027595900534826) (lf 1140973581)) (node (lf 7449468967) (lf 95665967710236) (lf 7449468967) (lf 7449468967)) (node (lf 15772278987) (lf 1062965519932293132) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330428896601853558792) (lf 94568939520044) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 7822203205952626606120) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 130856044986478) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437720) (lf 738678309348737038) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 90170691354660) (lf 13221666949)) (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819259563) (lf 95665968119854) (lf 12819259563) (lf 12819259563)) (node (lf 6241820701) (lf 127558314950712) (lf 6241820701) (lf 6241820701))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 7010609514903689986084) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 7822230218754297856024) (lf 129204361732267) (lf 129204361732267)) (node (lf 1614019) (lf 1117009263874277460) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 6567779555349635563528) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422773267) (lf 878307490117713936) (lf 8781695112063214223410) (lf 3422773267)) (node (lf 131404458746027) (lf 109959619084316) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906480325) (lf 116008006647822) (lf 15906480325) (lf 15906480325)) (node (lf 1958125) (lf 7010501415318493364236) (lf 1958125) (lf 1958125))) (node (node (lf 972865490711134344) (lf 98966986031156) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103915996995749) (lf 864783493874843688) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777875) (lf 1044957720103157796) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 6936777490517815869454) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3162419) (lf 846770199171924010) (lf 1122313)) (node (lf 100616656707719) (lf 7084369458605781860368) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074925) (lf 954862085505450036) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1062972120223285308) (lf 942181) (lf 942181))) (node (node (lf 918828891648401540) (lf 3539297) (lf 6936777503711955402790) (lf 918828891648401540)) (node (lf 59926403964941) (lf 954846690329395224) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 1004393985495842824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 8707664918298619166728) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 107213658325020) (lf 1099008059235991608) (lf 99516071190675)) (node (lf 4362444841) (lf 756691607272882206) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644899552838074382) (lf 950352989795991572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 7231889365801174908940) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663780156267462668) (lf 105564056043584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638441930803) (lf 954855486422417448) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288981) (lf 1004406082137194534) (lf 6510288981) (lf 6510288981)) (node (lf 3285391) (lf 855771900063236116) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 7010528441314304147476) (lf 1204359)) (node (lf 864779649745617040) (lf 684626314640162832) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 31339772813353) (lf 7822338316140471222316) (lf 31339772813353) (lf 31339772813353)) (node (lf 778267) (lf 1044951123436044330) (lf 778267) (lf 778267))) (node (node (lf 110512261177481) (lf 3277117) (lf 1071961175657136190) (lf 110512261177481)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 11732696719620923834398) (lf 900825487046672448) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1597603) (lf 1099009165123027054) (lf 1597603) (lf 1597603))) (node (node (lf 113811198697611) (lf 3285391) (lf 9002812842170206535722) (lf 113811198697611)) (node (lf 846771849111306380) (lf 92367432777756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490495625) (lf 1004384090159480844) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 8781289767206029213708) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 107212987940894) (lf 10671562903) (lf 10671562903)) (node (lf 12282388627) (lf 927828393113272350) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 116009886548010) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 8560136003903971360780) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 1071938082557067284) (lf 4630618117)) (node (lf 55528894308389) (lf 7526983229984559317008) (lf 55528894308389) (lf 55528894308389)) (node (lf 94300641405253634983526424) (lf 9150404811357684154414) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728667) (lf 1044951123972915250) (lf 1728667) (lf 1728667))) (node (node (lf 11476770955) (lf 3375437) (lf 801730897383931940) (lf 11476770955)) (node (lf 127554691580068) (lf 6715389545532692463640) (lf 127554691580068) (lf 127554691580068)) (node (lf 4362575929) (lf 109959619280968) (lf 4362575929) (lf 4362575929)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 3539325) (lf 9003074050948594499626) (lf 79724190736521)) (node (lf 34637770743847) (lf 98962489376796) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 1099000914021089292) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 801728703997820940) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560988168) (lf 107213927465004) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33538930286613) (lf 7600869298665473605672) (lf 33538930286613) (lf 33538930286613)) (node (lf 8117540287063797563540) (lf 950352990869733412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 855771899660582926) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1044925284241702948) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 774698307187736592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16845889707) (lf 819754096684089396) (lf 16845889707) (lf 16845889707)) (node (lf 14832804045) (lf 130856849883192) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743115) (lf 3359063) (lf 8781496945983028166692) (lf 95117487743115)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 116009886015530) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 89619862372368) (lf 855787287454646328) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 113256140750876) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 950363984509779982) (lf 15906480269) (lf 15906480269)) (node (lf 7852679219) (lf 9002749775282748817420) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 918841538581725238) (lf 1946378259) (lf 1946378259)) (node (lf 134702322573477) (lf 7822320299542938452008) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 1071979317867429924) (lf 1777815) (lf 1777815)) (node (lf 8523817057) (lf 7010609502809062080526) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 1071950180540858410) (lf 40133852274697)) (node (lf 127005338427527) (lf 7600923328666862616592) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559221) (lf 7379562420672666271798) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 1099000917242314812) (lf 876611) (lf 876611))) (node (node (lf 43431850270727) (lf 3342691) (lf 1062940778772758566) (lf 43431850270727)) (node (lf 4094009357) (lf 83571340214296) (lf 4094009357) (lf 4094009357)) (node (lf 15503794375) (lf 1004400582565707784) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 1044909887320424456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108257235077) (lf 98960543219740) (lf 8560172059089269456956) (lf 117108257235077)) (node (lf 11215908652483279650832) (lf 774706005782396958) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16040714439) (lf 122605479067668) (lf 16040714439) (lf 16040714439)) (node (lf 134706483601589) (lf 9002776796880513089548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 109964249792584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638307680295) (lf 92367433236520) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 1044951123167608870) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 1071944682177413140) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 6936714443421567451156) (lf 90119)) (node (lf 105014166282383) (lf 113262784921678) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015642841255) (lf 783720901618548780) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1098994318696153126) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 104464342564920) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 9150503874056812068880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 918834385984782390) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1071972722945146948) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794823) (lf 3309929) (lf 8707709970787567370278) (lf 43432789794823)) (node (lf 59927477723149) (lf 86869874556956) (lf 59927477723149) (lf 59927477723149)) (node (lf 40136939708425) (lf 950363984107126792) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 8560136001704948105224) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954862087250813074) (lf 116561319460892) (lf 9003056046445689634876) (lf 954862087250813074)) (node (lf 1369129474045837328) (lf 810734800788160542) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 8781650092016033906830) (lf 1004410478975811604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498644) (lf 8560090967907697573900) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1597579) (lf 3473689) (lf 9002776801278559600660) (lf 1597579)) (node (lf 105563922038928) (lf 810727101253779472) (lf 105563922038928) (lf 105563922038928)) (node (lf 31339772715033) (lf 927836089694666796) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 1071979318270083114) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 8560036937906308562980) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 6420223625954293252120) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691372703) (lf 927847082797678656) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 6567671468958578475016) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 1098971775351849002) (lf 7600770206283894702214)) (node (lf 1433647) (lf 94564442800156) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 950352989259120652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315497005) (lf 6567707499954620760076) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546503) (lf 107213658783784) (lf 10671546503) (lf 10671546503)) (node (lf 33538930286643) (lf 1116979577463177246) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 14966587448) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 8707745985290935238668) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 9002857866071852417044) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 7084306408210998558736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819341467) (lf 918829987938271278) (lf 12819341467) (lf 12819341467)) (node (lf 1810525) (lf 1099000916571226162) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 9002812838871671652388) (lf 7453250302387237781643)) (node (lf 10994466657705893576714) (lf 774702707247513624) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 106115624304800) (lf 112158642536524) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547813) (lf 846764700003172360) (lf 16443547813) (lf 16443547813))) (node (node (lf 10805715087) (lf 3506559) (lf 1062947375842525234) (lf 10805715087)) (node (lf 34637770711055) (lf 100062001020956) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153036) (lf 1004392886386851854) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 1062937482385784844) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954912905) (lf 900827139535339566) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 7084369471799921393704) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 122606552809508) (lf 974937) (lf 974937)) (node (lf 958573) (lf 6936714440123032567822) (lf 958573) (lf 958573)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 801732003874881574) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 783705506442493968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004373065121946) (lf 918833286473154612) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1040479) (lf 950367286131720252) (lf 1040479) (lf 1040479))) (node (node (lf 112711552868493) (lf 3539291) (lf 9003056033251550101540) (lf 112711552868493)) (node (lf 4094009387) (lf 864774699795087384) (lf 4094009387) (lf 4094009387)) (node (lf 125908377215173) (lf 950340894362599432) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 8560036922513145774088) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 1098981670956531768) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 8456503324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 1071972719321268238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846348531) (lf 7231871351402665394188) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269907) (lf 107214598553654) (lf 1269907) (lf 1269907)) (node (lf 134702322458773) (lf 918826689403387944) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 950357389050527782) (lf 2023647) (lf 2023647)) (node (lf 794689) (lf 9002857862773317533710) (lf 794689) (lf 794689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 9002749779680795328532) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 136352529055840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 855784546461073558) (lf 810742499382820908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 122606955462698) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001325703) (lf 3178809) (lf 134151156957240) (lf 92919001325703)) (node (lf 31338833174565) (lf 954842294296150032) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956079) (lf 954863185017077814) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 1071984268823871592) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 3244397) (lf 8781713119864653971494) (lf 87420906365063)) (node (lf 103915460059277) (lf 864783491727163420) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101532535098123534344) (lf 1062965519663857672) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449960491) (lf 8781505937789120135176) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 13087260700) (lf 9003083069142965534782) (lf 1237015)) (node (lf 92487031301390908245950482) (lf 7379562407478526738462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679561) (lf 1062972117538930708) (lf 1679561) (lf 1679561)) (node (lf 1103514964915290292) (lf 855760899175546892) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3391773) (lf 7231925398996240449556) (lf 1089541)) (node (lf 417827) (lf 1116971880478375952) (lf 417827) (lf 417827)) (node (lf 31339638497305) (lf 1116987273641721900) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 122607492333618) (lf 2056413) (lf 2056413))) (node (node (lf 1006739467) (lf 3227973) (lf 765702100364902436) (lf 1006739467)) (node (lf 7046766601) (lf 7379454317788934766616) (lf 7046766601) (lf 7046766601)) (node (lf 12819226783) (lf 954868682575216704) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 6936615357632695353352) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 8707709972986590625834) (lf 7600842271574514024582)) (node (lf 7449468971) (lf 918829986595848220) (lf 7449468971) (lf 7449468971)) (node (lf 13893214411) (lf 1004406080392364044) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 7231790286609372577804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 878301994438541356) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 7084333443002902364200) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007239381) (lf 122608298491966) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641238745) (lf 6051198666989325418510) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 747687708834709540) (lf 11074117765)) (node (lf 99517145063557) (lf 756683908678221840) (lf 99517145063557) (lf 99517145063557)) (node (lf 16845873331) (lf 954858784957300782) (lf 16845873331) (lf 16845873331)) (node (lf 6510321693) (lf 122608297689144) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143965709) (lf 3539279) (lf 1062939679261130788) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 7084360455804573614104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12953567392) (lf 1117005965339394126) (lf 12953567392) (lf 12953567392)) (node (lf 7047274535) (lf 1098966279136378888) (lf 7047274535) (lf 7047274535))) (node (node (lf 10805715081) (lf 756683904920084496) (lf 8560172053591711318066) (lf 10805715081)) (node (lf 96218744414351) (lf 105561572507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1004396184921784334) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 6567779557548658819084) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969714099905612644488) (lf 900827139937992756) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93091568025198314593337364) (lf 819747499614322728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 581655) (lf 1004407181514620964) (lf 581655) (lf 581655)) (node (lf 7852630077) (lf 6936741461720796839950) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355835527) (lf 3260721) (lf 1071947981517602854) (lf 13355835527)) (node (lf 100617059377319) (lf 7527082309176361648144) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221977629) (lf 927840487741177908) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457348696) (lf 1062952873400885308) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 8560054953404329705510) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 918817895323631640) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 950349690455752712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757233557544) (lf 7231889363602151653384) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 83418980840614172431630340) (lf 89620399243288) (lf 1044942872669356088) (lf 83418980840614172431630340)) (node (lf 4362461225) (lf 7600815249972386922526) (lf 4362461225) (lf 4362461225)) (node (lf 12322848423038629232654) (lf 122606285127700) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2007157) (lf 765688906225369100) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 105564055797824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1098977826827436180) (lf 927833888658145320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 846767994981285926) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 765699907515662356) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 6567806583544469602324) (lf 1335429)) (node (lf 106113677910169) (lf 6198790635077291409424) (lf 106113677910169) (lf 106113677910169)) (node (lf 1107989974220062870) (lf 864785694911365164) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 1004407181917274154) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3326265) (lf 1062952876890751036) (lf 110511187370117)) (node (lf 7046766631) (lf 756688302966538264) (lf 7046766631) (lf 7046766631)) (node (lf 69823216672799) (lf 7822320312737077985344) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 1071986467847127148) (lf 1925283) (lf 1925283))) (node (node (lf 113811198713999) (lf 3211631) (lf 7231925411090868355114) (lf 113811198713999)) (node (lf 130304812884133) (lf 954855485616750620) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 1098994316682887176) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 6936615359831718608908) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 918841536971112478) (lf 3691241495) (lf 3691241495)) (node (lf 133602945179827) (lf 900806795349000222) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 122606553661476) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1098955282677432332) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 855765297222058004) (lf 4630585349)) (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 94298575369917379513745432) (lf 810743598894448686) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826971) (lf 1004407182454145074) (lf 1826971) (lf 1826971))) (node (node (lf 2885804043) (lf 3408201) (lf 8560054952304818077732) (lf 2885804043)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592317) (lf 954873078608461896) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973577) (lf 3441021) (lf 9002866885365735079978) (lf 1140973577)) (node (lf 4228243471) (lf 819754091852234780) (lf 4228243471) (lf 4228243471)) (node (lf 13893197963) (lf 1062972117002059788) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 9002677717688710758412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573011789929414664) (lf 94564442988588) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64324987412517) (lf 783718700582027304) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 130856850292846) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933528) (lf 747685508603494414) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 846766900637040676) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 6715389541134645952528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819259547) (lf 1116988373556199470) (lf 12819259547) (lf 12819259547)) (node (lf 761933) (lf 129756532932664) (lf 761933) (lf 761933))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 7231970443788607258660) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 810731502253277208) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 116556689047636) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 738665109437841416) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 131403384971407) (lf 112156629106716) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 122605076414478) (lf 13758931085) (lf 13758931085)) (node (lf 1958121) (lf 8560027917512914272268) (lf 1958121) (lf 1958121))) (node (node (lf 972865490711117960) (lf 107214464090164) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 103915996995733) (lf 9150449844055423057960) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827033) (lf 1062965521542905892) (lf 1827033) (lf 1827033)) (node (lf 1040505) (lf 8707664921597154050062) (lf 1040505) (lf 1040505)))) (node (node (node (lf 40133315338247) (lf 3195187) (lf 882798996190953514) (lf 40133315338247)) (node (lf 127005875314855) (lf 819734303461523472) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074909) (lf 1116991671688233012) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1071972722408276028) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3162467) (lf 846767993437749286) (lf 1171471)) (node (lf 4094009381) (lf 9150539907251877609496) (lf 4094009381) (lf 4094009381)) (node (lf 8412670172895966150788) (lf 950352988990685192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 9002812823478508863496) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 107213926793244) (lf 8560145037491505184828) (lf 117108257235091)) (node (lf 3020234769) (lf 6420241643651337650206) (lf 3020234769) (lf 3020234769)) (node (lf 13893198023) (lf 1004396185324437524) (lf 13893198023) (lf 13893198023)) (node (lf 112434528969722038816768052) (lf 8560054939110678544396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038557708) (lf 107215269642304) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 31339772796967) (lf 9150539916047970631720) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 950363986120392742) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 882793497827508244) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 7231889370199221420052) (lf 1335431)) (node (lf 88521290481808) (lf 684626316653428752) (lf 88521290481808) (lf 88521290481808)) (node (lf 31339772813337) (lf 918828888426643500) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 1044957720505810986) (lf 680011) (lf 680011))) (node (node (lf 110512261243017) (lf 3309885) (lf 6272640672762163413028) (lf 110512261243017)) (node (lf 3825541157) (lf 83569326391320) (lf 3825541157) (lf 3825541157)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3342703) (lf 846770192461004842) (lf 96217938911367)) (node (lf 1062952877763674276) (lf 783720896249823260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 122606285062156) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 720657313635139596) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 810740296400142376) (lf 10268893319) (lf 10268893319)) (node (lf 16308953267) (lf 954849988864278558) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 122606956314666) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 8707709956493916209164) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 1098959680723943444) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 711647912404434960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94300641436780481776779288) (lf 819750798149206062) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056395) (lf 1062965522482430002) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3391821) (lf 6936777502612443775012) (lf 13624254603)) (node (lf 1044928033423917192) (lf 7527046284777389129752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362575929) (lf 1117002667207360584) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 8707529810309797806088) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 3383707) (lf 9003083058147849257002) (lf 88520417992845)) (node (lf 25841409253391) (lf 1116991671687872540) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 950340894765252622) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538450182190) (lf 87970325921804) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10330573028832560971784) (lf 878300895061114926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 64325524332597) (lf 7822230227550390878248) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002018649834406036) (lf 1004396186398179364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 1071944681774759950) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 1062939682751217700) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 774698309201002512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12013887643) (lf 864790090944610356) (lf 12013887643) (lf 12013887643)) (node (lf 14832795852) (lf 134154579509304) (lf 14832795852) (lf 14832795852))) (node (node (lf 112709673787531) (lf 3424599) (lf 9002857874867945439268) (lf 112709673787531)) (node (lf 15771984011) (lf 819738701508034584) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 122608163643452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 107212048416784) (lf 882808885621522488) (lf 1220629)) (node (lf 131404458745999) (lf 113258154016796) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 1004407180038225934) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332403) (lf 6272640659568023879692) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946378251) (lf 100066497658934) (lf 1946378251) (lf 1946378251)) (node (lf 134702322573461) (lf 900812290893873192) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 1098994318561935396) (lf 1728711) (lf 1728711)) (node (lf 8523817025) (lf 7231970431693979353102) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 1098971778305130538) (lf 40134926016521)) (node (lf 127005875298439) (lf 864770299735310352) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559213) (lf 864791190456238134) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 1062965523287736382) (lf 942147) (lf 942147))) (node (node (lf 25840603766799) (lf 3178857) (lf 1098969576328593446) (lf 25840603766799)) (node (lf 7315365933) (lf 1116976278928293912) (lf 7315365933) (lf 7315365933)) (node (lf 15503843527) (lf 116007603994632) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 1071931485487300616) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136316053) (lf 107215269134364) (lf 8707746011679214305340) (lf 117110136316053)) (node (lf 1369129474180087848) (lf 6715398556030482104350) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 13893165199) (lf 950362885400789012) (lf 13893165199) (lf 13893165199)) (node (lf 136905641205973) (lf 801717703244398604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399822) (lf 109964250038344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 65425170161703) (lf 1116985075021316136) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 1062965521677123622) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 1098966279941685268) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3a970c26308054b7e0b381f0a5bb196c0b292bb254206e296dc66d03520794109452f8bda17ac20944118a5e1912207c40f0bde104296cc1a10c16074296bc62f0c62119296ac5990ee216b2499c66d12654b4e2c0812aa5a3026c8d952cf8126023401652cd8b3213742d452cb808a03ba444c93f11114b2627d88dd927e23742e94945928a233649088cca58f01f40de52c582ce06e2961c77125014b061c983eca57f167c32252bd8f3a1ed295dc16508ee07c295cc07d036d4ade35e8258a56719b495952b58bfa19ba959c4a3233d210e4548842a56320f4200888b925a222a957c8ef104b24b441252ad8eea4a02949c79b0f321a7a41cd29310714aae0268183004603ca8eac59b23a916fe2cd865d0b7d4aa62cd85be8b7713942dd52a7897a421a952c59b0b754a8e0f892a1905e208a94fc1db032249c40fe40ab928e06e2054c0a9002202aa94ec77b0f021a7a94dc16724fb166493e52998726118294bc39308c94a5630881d0a52724fc47552918cda129c0d4820ca51f184493b41e383c6042c10552818bf61664940488d91522232946c79d2517183437f87b8a5131c5c17052878f3a06a4942c39308254a0e25184caa4f30b7434f4933895a06a48cf48d3926a24ca45bc8d3126a22da5d5c61124f1235649688d497532ea43ec8baaa50316b40dc927f91a624d4411527d8b5a49ee46a892d106207c293cc217033a074293bc1a103a149d62cd877f0e321a7a417c935105d49ce0ed919b24e307c4937c839127e20b2936c5390c8949ae3c192698c121ed2933c6010cdd090e0218242a4cb197427285bca4c71b8436f85f0a4c31a943d286e68ff308cc37087f8a4bf0134079525d8d5e1ca292dc2d50d3d20a64798828a4b302f407549199056211242fc85f126221ac1c1485590aa1f4c49589190e7d495e18d8484a4034804423524787f61b44923524f8db2493a92ac6bf0e6d03d63d586e681e303c400980f4a4a7228c48e8862a4a318440e951d18dba1c748e88288a49f01b4144524d8a821ca2428c70f068a02dc165433f80c20cfc114885104d619c433b82412486492a428c22910a2214c4978931108a217c12086732495227648e889c912308a435487ab048210e442389311121492e05b833f0595492630687050f6d491e114828f069209a2922c4d30a82138a921d1b9108949060088124916723a4459523fa3fa211291ec5530aca191291dc15b247301340c152378daa1a7a91ac4d30b4e1382916c32d016e48b2919c1eb245d48c611486b307920902917c0af026a0352916c22905ca0b1a915c0550b72062a494c72d0d3d1fe603982868e37015438d47bb8ff224a23d9c7b30bb61eea914c37f0dce489e43689039256240a912c1e903ce00b2911c22d096e4772404c9311011488643087f31dd91fb63f6800ea43f0d3c03682e10d1a0a2290ec13506f9486e19c837ea43308ac1fb838c84130824092471f8e3e191290bd1ef070913de26a856309ed485626986b10b4e138a909c23100a60f8412f455f8f521bb22a7c55f0a9e191243ac2e309a61cdc35885a70a7a1fbc271482b925e21d23fdc7fb1055484643c892b10c1482e9058874a41f135427b520d80e617c2905c92f113148261bf8927a40224323fac7170e6d1fbe0a9875d045e22ac45887ef0fea21d440e8927071e1ddc214816ea40f08c4027831504ad47fe386822d016615048ff520580da0a12901c809240324c443551ff9de20b2a489c7f9122547f64978850a3f702cc2a08ef1059947e611880570d9209723f9c7f310a923f634087f911f9161626b806f0b0a1b6c28151f78e1a0b2242ec85d0fde21a41bf51f58e2647ce38a8644a3e30dfc8f7c851125e21a213fc69f005a09fc34f802d0f4206ac20b51ed84621b1c3b2825f002a0e8a8f5c7650f1147a6260837ea3cf02cc17482c6a3cb214c8f1c93110bd47860088013050a1a3417051df82a60e2a43dc7f510f547760f580b305e211ec16391b91131476e8dc8806a3b3135402b86c909e5475e26a80570d9213d28eac6090b8146e6497885c90ef214c4988876853708bc14d83f72371474e42887ef11fe1b9a8dcd1b900120e3a8e8c01b05c1473e2ee8416a39b2444406c8e91019472e40588af925622ba8e4c23100ae1b2412d51c7921e212649588489e1f1abc01f824691f71fcc47d86809de31ca442e892f12153bb61168061067e09aa096c93f107104ae095801b02593b9602f86cf04d53b7e76f832f06563c3a76fcef106723bb2758ceb11dbe0cc47764eb186520cac7724ead9d5a3bb41968eb09d5b0cdc1958eaca38b1b7438887509177248445d51c38e3e0b828e0c469237f1f043df869ea37b468c10991bb83c600b28dcc6cf04d91c6e26a85b90d8a13da38cc71b0e3219128dbc5350c8a1c642c351b58c1e074a8d9c60f03a946c647686ef926a234a376c6ef0ce21bb28d7c1e3018d46b646a892d106146ae417893511d946a629b8586a34f0b441b351a59dc60cc47814947907224fc41048418c220752321c84111e6251a231c7210c89075e2298644839b075c2ee81cc88c3118c3218460a347068c0f08212a3430d74144519b8cd2076c8cd519f83ca08328cec5eb0bb6027c293519b891246660cb81fca32f02ec05f8644a32b056c1d151938452090a8c8c04d01d9) (ReplayFast.packedGroup 6 0x67c92853cf8f321db29e6c05109e14f2e30893c5279317bc0e853c78d8a13d29a0c4fb26814f1630893c38e021ee29e0c213277f046408f802c915301b445453bd907219ba9ddc09903994ee604c81d4a76f0e7c3b653b58bb217b40e953b38dfa1a7a9d8c6c9241d4ebe04f91b4a75b17bc0ea53ab919a23c29d4c19d03a94e969d285aca74f16ac9d2c6ef11da19ba9d1c5cf0add4e8631181faa73f019c15e539da55e4cfa9cdc195083e06ea9ccc05109e54e5e05c80eea72b1bbc2d653938e021eca9a4d3490b594e4632981690eea16b29c7c2770f421b8a9c6c04b01454e2e3fb8870a713151c9c3c8c110654e1603180a2a707028c9c0c01d03054dfe3c187b4a6fb233441f537b8aba03ba497c92f25394de698f8526a6ef01340755375a4fe06d29a3c4b1268d0e5e3cf83970ed94dce0f28212a6b7011c05148b78046060a288c511116e16a20d2c1a526b54dc63f68844a6df13ec2b748e38dce238c480536d809613c29b5c5310c894da605c80f2a3ef06ac8fb53678322076c0fd5365928a15b22a1c4dd0b56150c9b1c8c111ad143632884dd0a1a16aa9b0c1a300594d7e0f2820aa6bb1b943db535b872a05729acc2410f23213c47486e68f171e44343878aa6af464c9aad201070d4d4e311856ea6a3068c0ae534f8dba0a229a6c84923254d2e35d84f2a69349fc0db534784de105a9a2c0bd01e54d0e02b86c904bd4d06295856ca67f193c99c532d8726103a994c7050f654c8697f92a4a63f17ac3dc52ff80aa13ca978c7830f654aee3ce8288a56b09bc207529f8a96191294dc00f101549d63ce87b6a497109c9945245814e488e023804b0b79487e03485f0a3ff13ac95251fb80a617028fbc1a50059479e2a1856d118e22f243ac3ad10e947863bc9274a3bf199499651dd8c164c7a8e8c6ad23f546f632a92fea36f19a494f51a18caa4a6a3f7c3ad0fdd224615388909e1f08b48ee4ee58cda46f24a5c79725e124fe32d92ba926b0bd48ff49318656488a497c66b236d0f2e1e593208cc7198c95a42438d6a090a496c235243d24ae115924a924b1ab49224921846a474248fc22f23bd247614e8ee4922b08b48f3490d845a47da484c23523c123ce1148f0e83ff19a40ff42678456099a454c23323410e3e117838e871b08bc1c64391845e0e421c5c22f071509ae115826a84d308ac13442cb845a0b2a163c22d058d0b3611682cc859308b416442cf845a0b3a26fc4d309bd138626984e089c7134c271424184520902123c229048d15be332856e8b5b16642d645a98b3216a20fdc66903f5080633482008fab199c3ea45758cca15d22b9c6650ae515b6332856c8ae319942b842458452091211fc229047d221e4548886906b23cc41a400f9256003a40dc92b103520064958800912724ac44948e39262238a47cc931124922b649888ac908f24c442348f792622432460c9211181205649088148fe324b43f84883925a220a46fc93511bd22fe49a88be910324d444048e1927e2382453c8a7123d23a64538908916b229c45a480391d2200a473c91d1295228e48e88a2912b247444a481d923a2072340c92f0d011fb649787ec91cb24bc48a468191ee1a02471c8f90d01189e473862691c3238c31348df91ca189a2e9c8e10ba51fc646f85d2801f1fc4007533d8d9e09b6115826ca677065c0fec66903f94ce6300866f8cc619ba2ddc6070cba16ea99bc611261548560209214a49f08cc9274851845a2142902c233240947b61ee91eca38708d48e151a98cd646a212fc23104bd0976118825c89df135427744f589aa13d23b6c59f0ed905762d0815c84b308c412c425b8462096a12bc23104ad0a1e1198286851308cc144428584660a12141c23305050a0611982808b87166c2e145bd8b3616f22e0c59b0b8114ee26c853a89e3135427844f389aa13ca281c4d70a050b8611a82e08b0f19ac2c343a3846e0e8a8cac23723294cd60d08840842319b4108420b8cda082a8cfc66d233d0836336820c841f19b410752db895a4b6a8d1c66d23454cce37287b2842719b41095331890e4c3a997c4fd0be14cb60fd86230add4cae00e8188a6530654933c6010cc606f49579266a64f01140505325829e02a2991c6d50e0d4c861e283cd21914c7e0e881d502ee4b3a0f1c66d03c5146628c85f0a63b12b40d48412a637109c0ca9280a62b1dd498a48c3927623cc461531991b224ea60bc76f0f65305660b8c14a62f06840e94c178fb2305a286c8b70a19042e085810f00594c5632d847725fd4c4e95181b4a6230b7439b530f8cd206440fe52b784624ada45cc92d117120de454883690f324ac43c530d906220940da530b8f3a1ee2072c0e5005916ae2cc85aaa613033c0f953078caa4c160b39280a4fb195493e53038c221ed2980c7b90dae17c297fc16b24f94bf60b581f0a5f70ee41d981f0a5f320f444584028fef003c47487f6a5ef1adc34f52f5832206e28ccc669092e4662979c6690926466246cc8f311b1205e4548816918f24fc4635289808a03aa0dfc235251106d60df85c903694bc624a92e08c33189430c81f0a5df17242e384028b77166c2dd52658b364992976c4fb0a1d4bae2ee85ef0f694ba63cd86f10f614b9e2f887b10dfe140a972c113044d4b162fd92c4a5c706743368215041607540e8810b02ea)) (q (ReplayFast.packedGroup 6 0x48c96d54f58eca0e8aa53c045027a529aa79d4f307820eac86154f3a19e0ed48a354f18a421aec02584f48a9317dc2a454ef8c16024c0be81ce8dfb1bf43db52198eba4862a76c04b0d76148427954eb8616013c07954e984c6125487c54e7a9ce433485382991db5539ea73828f054a3b9aa73cefd052243eaa72c017004a03aaa71c2a3052e0abc7685241a48203b2a13c71d284d5386a7090d905f23e72a70c2fd05ee3d5aa6fc047014d53763d285a717ed536e0098023030953660e380a0a9af535c87182ff21a9535e17b82fb22f1535602494d38d86096a9d2c5f5274953463d58f8ca99f1eac88f54cd86a20a0a3fdc5f50ff5532e3638258a9930b9417582e9217a451ca178f7ea98f465c9bb54c5a35607caa61c8db110e0f4a874d0bb05d643a2a60cf5d060243a2a5fc095011e00b2a5dd4bb05d60b9486154bd8046062aa5dd11b05f642b2a5cd197237603aa819d4b92066431c1e29002a0670f0c1e09032a973452481483cd217952dea5b91570f4e4512a5bc7ab0f4a4522a5ac2e905ca3d3aa59cf6d05f242b2a58c6c304b152be026818a9153196406981f483ef1b7445441ed83da186c0fb54ad8ae2185e30b866ea957048408d802ca9530144a53c0b901d9529605e80eca94716043ad54a180a6170aa4fc05300ae16f230fc47903e515b630f856ca93b1d94a4dc6bf0f11524e95294932551526632e85c2a92f079410f54958f121b142de549380aa060aa48c7d718f1523e4348384a91b0044076548ba4c60a22932c60724c94d96199906e8423125410851bb809a01442de42118e7a13ec29593650fa9042ea3c810a841f460c285917e8217042c088d4790422083c0d391ba821b0434088802ca85f013ca175489817204a2a43c7d918f552169ce92c4a9071ba4a40c8e9109d4a0e10c9282a8ff1d3c2c3547d83ca083aa3dc5dd0bda149aa3cc1e103460832a3bc7d915fd51d69f684dea8e71f5c5b3535183c24d42940c165250151c63549356a8df1ba4042946d9006241a9a6c3870d5e4d34436546b808a03b2a34c52b0ae151660b49458a8cf0b4423052818caa4a029b0c1a726c15196089820ea8c7033c78f546182ce17ec0ed80aaa8bf12a40898210a8bb12a410852c98cca4b22982c655032a4c12a2dc1db261d4b0e0b492c28a93194426e8548a8b3194c94040ab832e02ac99d48d98b5a23641e754578ee61dc46385453a8a60b9417c82f71ee1514ea298f4d05fa42c2a2ac2e505f60bdc897545385d20b9c7a9545185ca0be47be544f82ae06b2995c01126555136029944b8d8e097aa24c19101564c3aa23c055241d511603e9266911b22342e945238ca216b228ac5230a2a17c236ac6d70daa17c2a21c6490b592ba62fa85fb0bee2ba2a17c6c30632097aa14c1150415508e0ca81b88b5713742d5541f99aa4fd63eb8cd6a587194c96153f1816e0cb416352ad862606fa8f1c4a105a2119a619c2d90d3d236646c8884936f478c43540cb819626da600c41f25b926de4db8c28958f0594a1449b78fb230b24d9c497093230023fdc839282d063603d81b4830f063400a8186832701d416140cba846305456380cb0fb22b0a065c0cb1866507a065c7bd27e64ab43ce928b0fb230644db89b302ce195424f9395181a4c549c8877508ee076c0ee81df11b623545bd88870ff620dc49b8219035207dc3e88a5d0826032c03e8389036e06d41e88193085e1abc3fb884d23254e5624f9440a55b059c32a87d918224b0c9568c0ca58706543ba942ea55b11f4a168c03272a2dec617c4a309912b1e5639423182a30bc9568c3318614ab69f98c310f3a4a2c60d8655093e4ab410f91c30cc64fc460752ad84322df426481db08fa4c546074c2fa8464ab40b3865518663044617819508524b0a9cac1670caa076c2499394a55b3054a1193f327ea087c60981670caa065425192ad288311f426454358db20a22956d435255a303a9fac13104324fd45be8c1302ce1954a20876f0f921ecc9e9870110622ea44128427258951060ed81670caa16b48d088d108da04b4998d33109914e5697991b710761f249ca543f906a24faa1ec39f07261e3aa1dc0130145150e2fb854291c3013c075453f8a7e2382a1cc0c1005924b6060892ca86f127c2645435981e107c60954338246161a8e1c4a708fa079496d8393081e1184232834f0182470aa18c71d06a20b82a17c41f250150b623e9418a85712942645429883e06e2a13c0bd05c150964448820a7e34fc44765423964e1f645945421986630c4a0fc7d7185d30ce3f187d91865507608481faa8371f64563540b8932502aa0cc4a10991505e324866ea82b04b44758662a8271bf43d9541184f200b2a07c6d30d721a7aa06c493281703fc10054098bba176c24f9284a80f1b0ca02c04f04bd500e13782bca80309c415d53ff8d7e4ff6388869ea7f709bc16053a182024e842b853f98e0a1ee29fbc10103f54fd60ca819114ae08645bc53f3a7e62b043008c28a7e717ec2fa8ac2a7e31bbc9c853ef80f6492a9f6c8b5109d4fae36084f2a7d3076c8cc53e783b607f29b1c5030be115262d493630a914f96416812d118e4e8e9d181faa7c71a3c3c453e18d8a13ba9efc5330acd4f763b18788a7b7067c05253d9817203aa9ebc1a103a94f560f191dca7a7076c0f853d1811e) (q (ReplayFast.packedGroup 6 0x115472e951f0829001617195271a3a0e94715800506264974a9a8e892a913a161148243047e0904918803f0d521abc742554b9bea12f46f6554985c6549c68e83a51c560014189925d2a6a0dfc33684b52a9212f41118da6aa9319b41118daaaa8f12dc25c8e4aaa6b0c9c19a833b1aca19ac336812b2a3604f467a525d86260e9471582e30cd619b492e8327066a0ceca9a8d65025604c41c34d659aca1f2c6ad5535aa6a356c25e8d56aa6b19ac336812b027e546c6cd525d874a0b8c05e8e2b1d120e9401a823f108a47f4335866d06fe0e0409b84c11ab604ac093834f00b654d268cc70b24b900161d295271a3a03e4171831f000a21148dc8d18aa731c3c16554838eb2149a68cc2e31c563462a23c13d2a55346668c94470e1e0b22a23ce1306fe12f47074005874a08fc00282409d1304c41c04e3b8d521b34a4182409aef1b343744d198cd619b4193832f066a0cec6f28d4f00da02e409740058d661aa435a86750ce61a841d2802f0006001401a803f1aee0cbc165886110f234646c38e8907be0e4471d4d198ac613cca23871b1d2a53b468c544799d214846c54e2b84520b8c4368869109246e4121823f0482000c01a803f0d4219cc35486b30d5e3a141898d77065e0b2a6bbce1b1aee38ac2b185b9288d3a167428e8c9a3b549c1718d2f074a552468e823f108e21ac260837f064e551a68ec6b31a7a1aa469986b51a6200d401f8ce12a723472aa3c66b0cda0dfcaa38386aa9334bc1d2866b0cda0904423886b09820dfc1c383272a8f0cec098812b1a355516030834b2a6d550e6f288511a9555063368105096554fe033802caa7b547c15e4e859a22363c74d8e852a7316e4a785535aa6e37d2a93c0f92a6a54e4a93553ba3e209a2a9cc4810eb20c7aa9bc6d104d5549e07c8dd52a6a36fc69182e3074a19ac33695372a4e06bca9d84b51b8e54f40958d47065a54e2a82c70f2a0954f62f485d70436052c0ea553781f254d469195371bb254f431a86370636478aa9cc7ab2a721102a93c66d2a4e365aa9ec0f91a4654ee3368d97029a088aa9bc7252a6e12046e5553986fe2254437553788da0c7aa9ac0f91a460c4c6ec830f0f96372aa8fc66b2a3d54ce6dd8dd5066653fc15e8b70aa3f1c7436e875097e319ac38e86d30ea103e607c830b2a3e0924335866d17e22fbc5b982d12a662eda5f8c0f90616547c12482d117e219ac33687d917e62eeca99c1091a36051c09551ef8da247ba525c1db0c9e07ba07cc0f92a6634a4a8f82e30cda54d425a9537043e04c40a18d1b016e0cb452555378492547c07c95332a6e54d410d83231a5619ac2f387350eb216549458d330f562ffc3ec8bfaaa6b19b4a9a5537aa66547c33684832a6b053c1115533aa3e17a433685d72a66120c1f0952eaa6703e4a998d3d0f9234baa99c6370c6a54c61ee8468aa5f074c1104bed8c6e18d4234499191d6505a082c6370c6a2fb207cc0f913220412a96c7b90f6a1bc494e54178bea505a4c8c315049218dc31a86290bae54b45fe846908ce0e4c1ed83dd090e2f3c954819713222fe2a96c315049218dc31a85e70bae1f6423483dd0fae1ed45fd55258d3e4e2e3a4872297db0e4c23449918bea505c41c8200820b09245f840f981f2547c1248105029226445f68bf18cda29325f6c66b020228cc5f94b718cd619b45b58101176529365ba87d916e528ce3ec8bee93230c545298a4f13221f84523410581f202dc196951f05c6041425a8a330262292e1be886923720b1a519d51f01f2041425a80b7065a0c5418c824905c6264409b8d110e1a21741654991865a18dc31a91e31485253e09b810794a61f645274105862a19b411086370c6a17a42eb81d301f70f6c23440f9862a0c64a8f952901f2384c71185e90bae54940e940f9aa5206bc124825305c60e94335866d0292071c1118e0f020e038407c952b1a9d03e6335866d129e03e45198105149503e6335866d01f203ec5b7494f896a35dc171866b0cda18a42eb858f014a016c0338de504560ccc4a785571c3616f41bf84d3008221b44c8800f162a058c5f6494f896a0b8c5298a4f06fa21b444987dd0881041e0a480ed294e006c0568d4f014a19b411184b51aee179c31485d72a1214949458e1b0b7a387c269804116e226445198a21129e0e1c526810727152dc6707866b0f562fc24c8c10101fa040c4c88b0116e20dfc9c5c163271554ae0318126aa5319b4a93c14d043d54961f387cf1c55548e05b832d2a0b54141be551f84920b8c68f830b06320c546cf8db31b56369c25e95251b6e548c6d58da7097a1c34171951eaa4b1c34197951eaa470c9c19683291a86366ca90c6dd2409547e1bf886923720b22a8ec03b047d546e335866d018201b4097551989321cf4740518fa31e39541518dc6aa2f18443dc5515877a0f0486f518f853e0ab46ea513fa1a60a8c8b95137a27e463c1979136a27f0cac19c913eaa27183430880a6a89f070ca27551181820d3c170550f806a464aa83c0b32a0d543601d9192aa174764279804b0585542628e91d8aa0f1c3c19783812a0b26dc16554ff80c253faa81c35705c154061c0920301ad53fe36791ef86660e048f7826aa9fb19c433b8728a9f722d440254f981660ca41655029a9f240a41e390bca9f30ec41d79004a8cb12a410c9464a9ef) (ReplayFast.packedGroup 6 0x35a60aa848109a200142408d4f1bca28cc5b7810702862fc4002848102aa353c6f28a3316de12d41718d05070e21b46b588931ad135ae6f28d409ad3392c1d285e70bae1e8c3da844107ce06cc6c04bf19bca33b45198de50bce175c5f883e71ab71ed46a0cdb70fb21f5c5fd4bf1800a07ac5f887c91b292fc600281eb146612041ee86370c6a1f2c6c7830d08d12dbe335866d02622dbc0958b719ab62dc41f38df91a812dc66ad87c91ad52dbe5b78b709467353c0aa84b5000a0b8c335866d146604ac0988387074a21b4424951d028e365a519c481000a032418e83251bca353c0aa84b505c60e946b48a331bba2fc4a8f8e812a65377625a8ddd1d03547409a935494670b8c06483251ad238cc51987d9176d28ce335873d146538ce335866d16ea2fcc0848bba9ad3351ca8e884f11d21d646b087551ad254646ab4de59a9e0554240800501920b8c1d28249064a0c746f28e811c66547442788e923de35a46ab95190eb23582a8cc6a90d9a03d28f7ce332a3a211c43584b51d2304d41c34e339bba351c19d8e329d033594060925d057538ce6ee84b5243a04d443687f32a8a36ec6cb8e331cd31d641614e339b8e179c2eb82b71baa1ee43d5814f14d12f3e099805d01052db65b68b7509262f3a5b6c499092a2db26fcc1eb19d936de5fe87e317fd190e32187d496df19ac336810301fe2dba6a7c48102aa18d431b91e299db2c743ec8b1899bf01848f749c58902132229fd23f2a8905560aa8481000a0324748831d08aa2714aa3853e938b33b46fc81551d22120400280c90cd619b4192831d138a337c7198de50042009c09784551a39337e1c984551b5e353c19883371b6e366c0fb8d42938b120400280c91d220c741928ced1bf2055417183a5138a38cc16b8cde9c671c5c11b866d2a9e088404c82bb05861adc36c839b0d3d34766a78d1c9bcb1d4ca9e4d4f8672353a68ecd69066e3a02676ce910902001406482d10639337e335866d1b2e5474423886b06fa04c409c8d1d2a5633b20aac1551bf205547488481000a0324192831d0e2e08d466f8de5196638cc3eb8cb09c6719ac6538cb313e60fac94e86f7057a09cc13b86dd1886552ca8c4de582aa1f642408e910c9a3794717c7e3196937961f483eb02be1dbc3c193a5195d337e0aa866d0ebf2e543ec8b928cc32d3c3ec8b4c82ab120431b863502aa552c232453f890237920aac53f1d22120400280c90bce17a4209841502aa0d3418e453f890238cc25f8e2e82ab1204aa083f32a9a3a4400282e3074a19842f385e907d20fac20a815f1aca553c09884c11b96337c6ad803b2a3a02bc422884d105620341c6838b01ae03543af81550a7a19640f8871b105a14fc734554f8cda088aaa6c4812a91552e31b86350cda12cc1688468aa9336ac25e8da6aa4f17a433685d70442088c04681d2aa3718dc31a85e70bd219b423284150965511e14280210d3d47a62618e4aa38b050c96782d3018d3a461248e279bf2389c732c7db17f9389e3f38df997b21f645ea4d65869e546a6a9c05f2a6d353e193833b066a357ca8d8df899db19b4098822319d934763368131026a088c6a1448f80ce1b74142433f87ea0e3207cc3fb04d1001624080f9000a0cfc19287551a710cfe07c9527000a0cfc1d282e3006a08fc42291fd2372211c4358d1d0cd619b41898d4f064e123c098813702563592247c2e3000a0cfc1d29527006a08fc42291fd108e21ac07c91b91a3a353c19380750cd619b46a9871d2a3e1d445f886cb057e0e1c25a848f1bca12cc1f9954b1c2f017c1364de589823992247c66d091e12345ba4d5385c6001419f83a52a4e00d411f884710d639e4aa483869a9f0e04335866d026204dc6a7812b06ae0d4c73c8e81096e0dfa6a7d1e91ab5347611482e3063e0c7468e8d4f1aa61d54702805f04d619dc1644d538cd619b46a980b900da049c097813106ba0d641be8e79096e3a026a9c755245a35a26a7c66b1c26389c3a98e1f123a37948e2835b06ba385c6a784b7026e0df268ec66b0cda0c9c6a980b9025e04ac036813f1b360ca46cf433f800a549c07c83a51a3a0c7c19f831c9aa70c9c3358d53238a38ac6a783291a9538ae19683331bc9354e713832d1ad10cfe3aa8e271a2a38ac1718d331ad20cfc702804524623a4435482411aa62112918c0671d130adc742c525014934ce335866d1a65354e8dc922c9a6702e4a234d1d800a549c17183a51a3a0c4c69c8ce10ea634cc3548241108a47f46a98e851a4a0d44a8f4e858cd619b4367826b00b6018468d80c106ae04ba6a9c66b0cda0c9c8e28d250666346c0608e889a3b0014a9380f905c60e9419280bd1d0a211442391fd105621ac68e83272462354c68a925d1ad255241998e050cd619b41c380ff02062dbc15b875aaa9312f472e4d53864e02f4335866d2a3e354c67a833319ca04ac09f8cec9aa70c9c38e866b0ea21b2ca8f925d1aa654d63e58e009aa70e9419983311abe11546a9953504da00241c5553587ee355a92ec66b0cda3a22918c3270cd619b473c8d052a3e37d41998d5b1d13018c0974e8584823a143578e749c5705246db4d1d85c60dfc17183a50cd619b425a954705a2347473a8e791cca1abc38e951f0ea212cc1208df50d960fcc42291fd04d1347633684b50bce17a425e8e4f0966)))) (q (q (ReplayFast.packedGroup 6 0x2f425092ac9b3f355c0aa8b1516de463ca158d4e9a3f004400d80ee98973a6c17b82ff1bb12c560028105182a2c543368c4b044647a2625c005020a305458a8db7029a47a227bc0510d8213da5f6c74d0e921a7a58acc4b1a3e2c547198e2a962b0f6c5f685e70c6a0f6c1f3876d1896094411886370cda119458a87171b3e009c16d869f2a3609dc2594d9f87b618d431b84651a3e312c002871705c20d3471987590581347e0028105182a36ac17f8db31a3e0b9c6cf80bd0aba53aa625c005020a3054625825b009e014c0248e2b1a3f36ac17e8d1e98971b0c3638b1496f30044009812e96ef040462549b3800a19b45bc8b77180e34ac4d94b79800a4d546958b78a6ab001424c84931a56304a5bcc66d16fa2ddc24a8b78a52f17a42eb93b8a4bb02f4956523386b60b028f7c7230d3d47a66d582f71b2d2476115891c923324641c851e380ce02828e2c2e51b953a6e73a82fb1b953a5602794d29d03365c1728d9e9a6f1af4027825a85df3a0469482ef1a6d3a0617683051c4539f66918dbf05ea3762732c3011cb13986921951c9cbb0aec5d44e058db20a0a6ddc75d072136de6db8d2f05ee348a6dbc2f905fa372a082cdb7020a381472a84b50bce17a433685d7044238cc6dd4bfb8fc22fea72ac7e71cc936ee6dd81d29c0b041425a866d1caa08847028e5d16de355c0aa84ab1a9d397600285e90bae0f8470781d29cab179c2eb87b91b6138ce336822301320882707c6bd1c1d38ae2f4866d0bae54ba707c2b91c13012412d4d4f856e353a702c4bb0986393a6f6cded109936ee1f28dba9bdb200c0414dd585d2541a6ddc7b51b6136de2618da69a0b34141508dca99eb33d468682a11ba933d61518cf49b031b741434d01807248ca678d42b050d05560aa82ab053e33c20aacdc705423402002c4810c6a18dc0aa91e300092da65b287d916d135f61a684c89ad728bc51887dd1459359631a8633271506963ec8cb0820b13048f440058902055400286370c6a0b442348237073236ec0828d65034a35f46fc8d812a9d06966b58004820b18d4240863702aa0b442348db707b636ec0828327000a0a2c1d281a5064637b46d58d9f1ade3c3c68f4e01884e51826f6c5e90cda175c6be822303a6050c6f641a59b6e0c6431a84810c6e0554168846907b617a433685d7034a35f4111814903a5069631a84810c6e055416884691b6e09546dd839b046e18cc6fc9525000a1b640d24df993ee1f644f94ded8ea637741b28de58db20a1a6ddc4810cda36ec11095489bbb019c03183649b7718d4240863702aa0b442348399046e0414002828b0bce17a433685d71b6e0f741ed81d103a6088ca9381431b0205243488323050e0d943a987b71b6136de31a84810c6e05541688469073608dc08280050516463c18f8d570d6e1b641438021125136c63f287e70fb6336a6c7c2d32821360631b8633029247126abcd571b760a7c6f64d5785260a346e349358d5a24d26a7c6d91a97019c1434d478e1a0b2a0aac48102a933d61578cf099cb1b741414a338516355c6a382a7054a35846a78ce4834b366c1498da682ab05540d28004891701b4140415582aa00146c0848b1a960a4c6ab448b8cda19ac095848b1b1e00140aa8d8119ea00140aa8d810c6e18d451987c92a6239841498e089b1f050c2684d81851636046c78d610db20a140338d57055633926c7c2ad1aad3606145866b0cda04ac90286d91aca050c6b5cdb1055a369a6b2cdb71b023432245c48b1ad635946c74db7855e0aac72a4d65891635940024d6b800a55046b2c2d71aca49745198cf599ea0a3414a8cf099eb33d41508dba89170554002848b1ad655026afc36f06e234765418c418fb229fa245cd5f096e363c24583311a3a547c6a5448b8cda3114695848a94c731040808a6296ff1c2c394448b9a222e042458b7e9a23124424b8c3882ab05546888d8f8c6e18d42334d81855a0abc6804d7d8cda08826b5ca3316dd35a63f38d5b8fb63152695c6370c6a4a5a692cc430fb231120aac1552a8234465198d109a2b011c0524d1196de00125b8c6d9288d2dbe8c78b6f231e0a2c5b84155800a0a2c0aa918f16de2dc66e38293055636ec6a78cf096df0a2c146829f054237b46a78d009603019c142448f80ce0a020aac00502aa06967258d5b052637d20aac155096a2dbc18c8a33074a069472e8d2b091e383c19d8f0e834b28cc31b80f70c66031c129800505160b8c14982ab055a2c040d28e051a4a550c715813510bd069603381a49603338468a8cf9026a0cec42f8850834b08c431b8281050a1a4436c802d16020f9c0d24b6f946618dc31a9531162928ce002830d16e228cc6ad8b6f05160aac1568d1100ce0a1436c87cb1d1934463e58d109ab70a2c72582ab055a34147368d4f80ce2fc636c8284962b2c5473e87c71ce92dc65b882931c952dc61498b6f8f96396258ac7cb0f923a6a580ce6d0f923a52519d5351be9055600281550f961d541458e5905560ab41498d111d1a380403386d30509123e6be87c907ce39820aac28b1c960a4c1558df5091e3412002c2e3074a00142408155096a353c6f28a3316de35a45b88e3316022fc47258387162a21b41f388931b0235043d187830fb211040b38bf4960319ac3368b00962b179c2eb8d5a96032c0458481091629) (q (ReplayFast.packedGroup 6 0x176498f4991a6a6264230bc4fb0c2d58d637c87b6ac6705a49d256318dfe1eca8efc1010bfa198c27d88eb0c2e231c8ef562f8d8e1e3ab16c3011ea558ae3cd87b8ac531af4b13c05304bd589613982c0ac47110c20b56218d7e1e3a275d44b09d6097ab0fc701058558762d0859f0745586e3ec8cb4ac33109c4a54a5794ae0b0ab0ac07b2c29585e30485bea49702049255615884e06f2b09c6f90f654d4e463812d020208040ff85cf26a5584612483e8ac1f308c1248beaab67092404f95b2ac1b1c9c2a3560b838e0b02b04d18b05d644cab03c59f0f19553e1ce9532916308dcaa74649903a22c22d4c6490b51581603a81d2ac0709ec1b144118cd61042b00c4ed0b7957fe13982bcabfb22b448053a182024e82afdc1371fb54e869d085cf0ae5185e41f812d119a23ac30b856eabf3192c33752bf8d3e46fc95f55f78c3619ba9d1c52b02024e8aafac07d027552b641f812d119a23aca5655f38926076c99d55f188da4f4a9d6c5db275957be0b385acabdb465c07955eba552170c30391d8abd31b0490755e797aa1f745ec55e5806a1abc12255e380a6062a52cc05514b1578636484f4abbf229c42d55dd8956469aaedc05304ad245e47b8916873305d41cc55d985ee38eaa33c39328cd575e129831cabab0a546a95091a54e4242ae9c237046a1182ae8c8bb11e1573e1b195cd86ce572e0368286a5c3065c24992e0ab931b0435f92a4a5f3065c24992f304c64be2ae3c04d03095716392830125590e5e3be8396ab87018c016439983ce0e62ae0c5572799248e3408922ab7f196406981f2a39b035c8e6872889d713ac2e155bd872219d412354678956519aaddc06d0249519e240946680b313a491191bb293e01622fcc6530bf156e634f872b0a620b74391457d8afa17c2adbc3cf110620c29f2c1010a564f940f955b585a20c82ad9c703058556c63d0932eab5f0c2cab155ad8d8213baad5c1a1275d56a6390853aaa8f09bcaa3449184de0aea244c4910912324aad3c37b17f95696248848d18a94ac63fb885881570644055933b07624ac2ad1c68b0d361e22ad0c04f2ac14f8e34193e2878f459c1e390d2a05340a48649141076a40d2acfc6890d321e22acec28909fe1b742c3559b8dba0b02accd263050d565e15d924f058556563488284ab2702e4ac755919926124c62a558f80c60492ac6c51d0a360b0cac5c057276113c627884ef23b2012c35d82c2ab13014c12e558780a65592ac2c24907e1560e05c812481234e7c04882c2ab030a04141807124c513ce28e922309e555fe1188235063955f62eb85bcaaf7092418e534b84920c9296ac51b269517e62fc92d4aaf31b0c12e55778bb6177420955758d0a1a4c3c4557380c60282846d08d1ff606cc766520ba41611eaab8c6c500a2483aab7d4f320764034ab6c3a9206155ae2eb8644aad309bc1b055678eca5542ab2c6c304bd558e05e80eeaac31b1c12e555f85220f4aaaec2d106c54e7e9cf82c2aab72fb41b4555984a60c928e7c5db239d4e7e9cf80a29b1f0da46c78366aaaf1c9c0688546aaab03dc2c3555380ce0292aa8c6c70f11553e11883e8aa9b03fc0ff554b8bb6177452d55498022004c092537d8a5604040fd937d0add551e255932caa872df4613810114bd550689287a9227954f626b859d0be1530e06e80e300590e661cc9532a1d343a417d82e52279148ea618522aa6b1a143468706aa67066c0ae53c98bb64f22a98cf3305f63c824c3c237046610524c2c063008a0292045c985130e00b2044c0890002022aa97c94528d1549e0d093b8aa4b04748d4551f895e51f2a8dc4af233d16ae32885aaa88f08cca234b7184662dc271dc2a31c7553fe14b94fea8b31dd4a2c53098cb24c22563c195158d14362fb850c9a23126468854f985d253e2a6cc04729b148661d69218a74b19249d25515878a5452a06c19728194f4e32793d294b31b1452c54cd8dba5332a27c065289d53ae05e94eaa8bf0864a2f53918bf64e42121c2290485249601e892492430d4449053a78bea19249d352b3833a4acaa26c3e728994ace10b92b2a3cf14ac8f3551987e20fa43b28786a59f08540ce81d503c64b3aa83c52b26dd4a9e25b92a6aa07458c7c6854122bd538e24184d092b3034c4ac54d3a06640fc1d4900ea98b538ca73547ba8f646caa30c7010581504603d9266a767116c322538b87524dfe17282fb22494d567ef832d22554ab67c982eb1edd4a5e32494c5282d47a630485bca38b18442ce84d70f3a06842f847fb8ff607f2719c46f1c65468612482c2a31f18349fc4e9b835a17c2719c16b0caa49ca715d1bf08c9186641788d30c321f426cfc7390dca1d6a52dc26f0956105a52cc5b909e9295e37b93b294ab17ec8d04a3581821c74a8149b38cda26cc0988b1509a2087c0028d9f1c563a6c5d449b3820a001471589b31c66134458a49b3800a367c7158ba9162a26cc52e821b252d26ce0028e2b162a17a42eb89b303aa086c3ec8a5e936700146cf8e2b17522c54335866d00ea027c04c8a5914be296c51a84fb0bfa13440e38a2307d2193c0ed866f11d623bc09688b92332143c52b86e5057a500c20389b314aa04240ff4e9b8bce4f14a104e338bce175c065937f284138ae58a8db7189636cc6d584c89b6736cc70982f71b7d36ce17391c49b57) (ReplayFast.packedGroup 6 0x5ce67a382eb1e75210604c88409dcb4efc7725737a3921702b9ac1a114b52fee5fd8bfea6f318349bc53f98c1a1e749fc57338d6a13849f6d3ed04855cc690f8d14ae4b5c942d554a180ae5282b97c227044606749b946d78b3618242f884170f721b5c3809204ae5b4d842f8457389f615ca977c8c911961bbc44592ef0b595cae2959556ae531f643f38c62ae4f1f644ec572591a2231c9a0410b8226042c8dd922302a157be32a95eea61b059498681ecae471e0cb0b5721895e4dcab8fc01b01d95c7632a816703dd5c6e39e87d4ae3304b49f3420d83ca067410a820cae2f067410a935eae2b18449715713812a074aa2ec19d042e5172b88c07524a14f960ed80cf27c9187e066861eae1f0c04784554d8132074a246c48d2a995c36089951eae17066c94a57098ec61912998c1db26615c1e865828d21f152a62ab94a8ab131b1cac456a1846e08cc207564b8d4e592a776c6d10e1e0d04b50492ba3fa46e477686771255474e8e9826aae0b2a543ec8a90ae071f6451857018f3a184499b87b50d7258da3b5d61d232a1dac32251b3813e46cab7fc19b02ea4a52b7ed453063a3052b7dc06d069e0a02b7cc7d916f95bde3ce9268adeb04cc0db56f3817603b2b78c3a922b55bbe0618128a43f067c90f45178a2e01a4281535d846608d41b245798e3215e429d5287895a4a1a45dc79d24d5209e27d86650c0616640b38655269206dc3b78821104e237445d879326ba4bb230ac195158e059423788211046237441786210c2a07c29d5c8370ba540fe9a085fd0c964eaa1e5d45521b60bac85843c7a07e0f2c1e343c9879242f21d9c3b3075d45068a083ad078642fa8a0d0c9076e4502b76c49f2329144626e8510a5fb195497e56eb8c224fe2375c0330d4a142c2d384e12bfa1baa8f9c6bf0f1e1a7c2db91f2add31abc182950c8e830cd43a0532d8f3a104a715c49f250a0684996879d0726502423e92bd09961ee43c094970db238aab73d28f266a011c0c556e58f3a127c0d084130c224af499b86b928795b8e34186d925c31e3c3db4a8f883a4b82546ca8d0fb22a3ab70c4792b7d5b7e3ca92f8adbb062c0e953aba75619ba491c9230eed5b6e9b5869eadb30c8c1f08320a50b1e7494256d780e60a120dcc195085206e2b6ac7f710c95b4e2f185d503a55b46398869ead9f1adc3d956cd81c203a401652e583524a9e10692e50425424684892a709724212b65c37f10da1fccaa256c989420b82910d22112552466339867b1232091ab63c34f0db248128f7c59d0b3e18e431d91eead8b1aec27a56c38a3613bab60c3f3123d36b66d78dad0be156f6430884910f256f2b5fc70d05991fe63fc828700e217c25dccbb90fc62eda29fc53f04895af69af84b2a6cb5af49b28fbead7b0cec19a8fb6ad77006c00980a4ad732e8c3eb8ba4ad6f2bf43eb8afaad6b1f8ca3b56b38fc61f5c54956b18036004c050464980821922b57d6af007e010c82056afa00e010486b56ad82a605bab55c75d071d5aa635983cd007e0912b53c01b00260a14169825aad4b1aa4122568787ee5a1ab51c28f04895a8613580070595508e2119422a58f180c963569f8c964ce2b4ec06329114dd60b4937527214e8e463812d03b64e8a087c19f042a043c10553db83a24f6c0e6569b862a34da324c16f0c92138a0b6c15302d913f627e8526ad330f7c8ca56978d721eb43c456958a6a161ab49c01d004604a2b48c21b099d5a3e3ec8ba6ad1b086cb44568b846208cc15d4cf5ab020a0c36c8cf4ad1311fc268565f85860af40338288a117422cb2f5687a3fa20ac70b8679071d53ee353850b011253ec26f5685858e4794134568380925a0635e825cacff4eec04c9213057559f62d0859b031559ee72987a71d2559e625384ceab130f9cac4567780ba00c40998084aceb1a9c48e84df115a214ab2dc1391d8d58b646d883703d9452eb2d962ca29317242e7850e80b3181c02c40f9852603e21d7c3af218e452c1dd9148875f0ebc86f83a922cd0ebe1d383af21a559ce08992daace3194c2389646a92b182c32e94950b7d59be2c587d9183559b63c791e90f1159ae01c81eb01a959a62a09667815e035ab32c061066609aab31c0670566029ab30d0cd052e428ab2fd055055a4172b2ed0050772434ab2dc2fb05ee0be47cf562dacb60bfcb16565b9eb20bf486d5501815e0c042a09500a1170a8c14f908aacb3498c9b156578f2e100ab2acbed0eb5594e0b291b6928b05640c145d18b36167c3c745cba77a50322b5c5cb0ad6237a2bac20103fe173c2e886230c4a15d44a287d4aca34d4ca5695f791d657dab27c01500220e8c3478286ac9b00c435185412c97142c26f5649861a559281fd035207e0f2480252e3a5c6078496747218e420b82a93c21b2a4d591e0b391b6930f06843ce8986ac8b1f6464156438fce1f6465756418fb21f9c64e55f7840207fc2e495f6a743231c09693a0a95b20fca5688cd0b8a15cab0dc7e72c3547fe3bf860923fd510e2fa9442aa9f079caa745a98bea16a29dbc79f276d16ae2fb85aa930b04f44c252e7a5d24b9a43ac03d10e952e62cd94b88c33196c30c42118f2e0842600c195180114462fb8510a69317ec9a451d1845a4742b1fc42f282158f62aa875a8c2f17f40808616ac7714c4391563987ba58de3b2878ea63f))) (q (ReplayFast.packedGroup 6 0x306460f84e526f10f3e1e983cf04720e2415e892d08d55d7620f819500f606d4410882311122204b0c83cf18060e2416e846aaeb72b0c608841f032a2974a10928b0f7230643788701258e01f405487f910463bec770888107fa0f3a9f9c47715864fcc0658c29237a4b0c0ed8c1112662deabacc21914bd5d5e0c38ff2a7073b1424790689dff08642674c25808e4e0a2b8ceff026a1d3c2b88c24aeab02e48c8575384361342511c21b1445471e8e38242aea3032c267574f8c96172aba6c64f03b64ef4979564b806e592a9dcc21b27715d062de878303055cf630487b8ae77164439b5739854643eab43c5f70b59591e0fd88eb2bc3172433754638926508a7dcc35b19c9302e0b294629643302c7dc8b20a94318045635449832a5852a08c64d032a5042a11c65b08ee594a9d8c28309160a04348801102214b764a58c02a55f076c98a527f8d721e1c34787068a231944288523580f64c4a605c165181506ee93f81baa0ff1954b234c0b82ce302a83cc1db03224b72839c1db289141c63f387db18613ee60b4816516493d1695794229e770174285808528da1bb2761c447089248f25d7cbaf0fce2eda14dc2eb0535241e2ab92d4900b1eac37647bb8d764e623bbc04f2e7e0f8407880eb0ab6008c0c5818309d7182c9524307a792545a178c7ef2e7a138a14dd073053641dc35683070a0a0bec828872505c61ddc178907f0f7613ac12b825900a6012435e8fef1d8651ec83c83c5056206cc55442f185c63cec36384eb04b6013c17847778f760bec828829b20ee1ab4183850509d60a2c39282e32e765ce4027973f20fe501435e90790f521bb448088ad0d923fbc3bb8ec3013a027cba085bb030d1b26020923489d713ac1f080411fdd0a6e183850505f6414417186c900ae472412f828b074a41cc4028ec31c1e0acc83c90650d461b3c17f86e920ea23fcb9f83d523fa20ac83f90710eba0a6a402d07305f6414402b82e3100a41fcb9f87ba900b0bec828805705c61b248e4828b060e1414392880520ca0ad4b9d90792e720bfc3d490750dda484c4838fef100600cc0d993b0900b0bec828805705c61b2412f83a523920a2c183850500be20147f780330366021c3fe8aaf20e20f543dd4aaf82a65a1a402c2fb20a20b8c36492130f770bfc83a44eb87c20f8c7f7907f09d648d2355c65d294113ae1f1907f0b4e0f5483887ef20e50c1e7dc8ec305f6414439282e32e765ce417f804f20ea0c1cb4d91c904ae41e483b83e10a160abc7f79073039a06cc557430785c60bec82887252e765ce402782ff20ea5cfc83f86ab1f723b0c14584eb24260f8435e86c920f241dc28587771166241c18386ec8eef00dc28584e12c96168c29e818b0046497a275c28b05c60bec82887252e765ce402782ff20ea5cfc83f86ab1f723b0c7f78033100a41dc8ec95e10ac2168c27583a507aa41c483981530eba06cc0b78819103e5a1c3dd90650eee0ad47a2480580660a2c17182fb20a21c94b9d9739009e0bfc83a973f20fe1aac2d3974d116a201483981b30fde4ec4838850b07aa41e435e9404ae9b0b8c17d90510e4a5cecb9c804f05fe41d4b9f907f0e4e48527dcc2fb20a21c9417180491c1e41e4351973b2e720bfc83a973f20fe5d3414582b320ca41cc36787a90dce23fc8fe96651f7204f49ec574d85c60124b9f907f2e765ce48e4825720ee0f541f090711fde41cc02085a70fde485429e814b2e815d2600d80eaae7b14f40784dbb82a636ea9d8c0870112017409893d91f713cee17186c7280a0bceb9d973885e30bc47a08f3b05e63d1a7a4c6cf23a53a862d3803d0fde24925acc04b27d529be3d8879d0f320e8a491c6930f1d23e6aba87368dd73a8406680d116b10c1e3d4907285e30c1c83d82f1212d0c1e18382f520e91a0617197412e8a23e479e86c30d02484c017805700921bac1748fef20ee3b0c09c892320fe169c54685c10c0e182439b868d1d4229bc127870720e63d163d4907894df3d14069877314dd3d163b98a269d432a1c0698a2e92471b0c1f194cb0e6e0a2c34995750f1e1e8c38085a32e9241e2375d7451e7a23e4340804900ae00bcba086c305c63d0c75086eb1e960f8ca65873705161a4caba878f0f461c042d197491e891baeba28f3d11f21a040248ea100ae3d0c17197410d86484c78f876f124652c414587550eb23d247a286cd0f4a1baa79ecf3d1e760b9479c4f3d85f20ba482848f991f20bf4174907491f33d041738f3a8d030b8cba086c304b60a2cab283a52e8a5cfc1ea86811e7e3d2c79e875d124647649d885050b461c0c7a286a50f5223e437649239e960f5479e875d045e1b0c17192131e7e1cdc7a58f430d623c7c2d384d30e223d2438483a50eb23d143d386cd12451a06ba082e32aca1b0c909973f04b60ba483f8fef2e961c4483e86810b46169cb9e574b85c61b0c39b468185d241cc1ea90712e821b0c17192131fde41fc1d281530eba08bc01c86c305c61cdc384974b23b241dc26986b10fde4854069817110321d6434086cd20f15d2e14585050e0641e435286cd0f521ba447cc90111f21ddaba4c6a70a161384afed5fd0dd95d1e34987368b63484c1f1973f0f1e59b42d8949eae8b0b8c078574392062182ba0c2e32e7603c4b9c573f87c6512ab9ed3b120ed5cee18082e920f5) (q (ReplayFast.packedGroup 6 0x50840c98073278a1e74362820127951b160fe8c31137226d4a1087012726064c30885c720e230549e287990bde4ee452e879d18221dbc3c987bd164e085c32d8b7b092e4fa441d884311a625243ea87390eb61c9435f87d10d3e11dc3958c0d183e13e43c180cf183215246144073a842064c30885c720e230543fd86c5125a1bfc039492d834207545808617894a133a039c1fd183241c460a819328421844362879d03421fec37c8ba90b8e26e44da821b042e29745bd807f00e6185c14240739752004413c806d00ce01cc12d8c0301fe28cc67185f08d8b1feca1081930c2207f461885c720e230546088283050e353c0cf806d0d891feea1081930c2207f461885c720e23054a8b93370bde3044141828700da019c362d45d03a62dec593815f0cb6076c9f4883b105e24b40f846178eae1d6437c86110b8e06843ce92bd094a09e420984c90eca0f6434f85d1237e112c1b38d650e4615ecb2c45cb8202185c9a995f68b8f1e6c37887b889cb129458043cf87c6532a100c4cf09420f3a0fed071182a064ca1086110fb219344de89bb09ca2df40fe93c527261c042f7879d0f361e6460982010eb61afc34f872b2772297c27c8c1b0bfa198c2e58c0724f22ca227cc5ef233a027c38d91b484031f642728b7d2842064c0fe93c50f3a304c0cb87990f361c049c989bb137a193410086850d8a1b1c52b919d2cbe026460d874f14be477c61342018e721f644de89bb03fa50840c993c50f361e642728b7d0f3a304c0cb869f17da1d1c6038c2709260424a56820083fb1f642728b7d0c9a41c460a8193284218445d481fd266e4af4372876f09f115c610d850f893e133a27cd28d183617f43ce81a10c2219bc47588ef025a22e42b8821b1652297c0ed807f22924bb428781fb184e13e407b80ff0cd617c4603863928fd15c62fe879d03421844947933502be01d49d292ed0a1e30b461384f90b3619ac2f841fd97521f6460985711652171c0af87d909ca2df40ed876f032e19348388c152842064c9d28c2d0f0616e4607847727a620b4417812d11da07f433784870bfa133c60d81c70dfe4de22e3c7d909ca2df40ed81972842308c603849325e620f4445974d0ff6171c6168a8f0f06303a611c7d909ca2df40cb864d20e2305493c81db282e19bc61685c50bfa306c932966f1846164c613937d14bd49e65be81db032e064c47588ed025a20bc0fe81fb090e5064267846d043607cc52f9543019e162461145718fb213945be8c13032e26ec4de864d20e230540c994210c224c0c3d992e90bd61e6437c86ff0d3e306c2fe85712792086c3378b2914be23ac0ed974d23be04b46038c2703f62fb429a95548ae31f64a1087b30dfe306c2fe84e516fa19348388c1502be15c4594866f11da20bc9e9892d88da50622b8c7d928421ecc37f8c1b0bfa304c2728b7d180e5d3459444e5a0e230549598192879f4f149c987010f365134b2f419389ca41c4a1083cf0fb2506c607864d03261e749468c1b0ae22ea4040926b185a2ca43008167274a1dbc3e4892d2df206449e98ac3a54206da2b8c79d182a1c04a0487b8832730546098195165215c42138ba927261c043b78783019630b4268816707c6064c9a445719652304c0ca857117524e4c3b78783260e30b22b8cc13182a2b0c065942d0ae12b0e3c187b30dfe492c60d45719826301c131828b1b4e4e0c6d29069010256043068c1a879f1394a0d9071182a50841e78ba924f215c45618c13165210bc300907916fa128c77f941114bd2b0e21783a50c0230543ce8b2902ca41e45618b7d0cda129c0d486d725b515c64dd89bd28360f3c5d4842f0c0230542b8879d251a129426780cb0b36182493487b90ef21dfc378869f17da2ca483c82dd16fa0d8c33681a929ee09e49b14571885e18046098b2920f22df4a0897590ae149e63ec84e49e030654b0c4ac381965d5a1e7d3930e021f643b7941b0c0230544de89bb165211dc0b28ac303b2076c5be84a3099e032c304877f0f7217bc3ce879b26e6304c8df94a1083e0f3c77dc88110452b0e98a8c01185a304c304930a92973b841468ed68ae312a426744e598622b0c8388c1528422c9c27287b327261bfc5d48c190102180c7808c0d08ee0594217907916f624b460881952736128c41088231dfe2224463882f14ba02a4600894b03da3bec3118c030fa615c2780cac3284230c427287b30dfe30643019393175202045939071182a3c045bd81db24f2208409691991822502495e5279832206dc0de8167084e30a4b7b8c109e0313948388c1509462b0ca109393175241c44968c11084e1ecc37f8c190102305477f80a91e021f2423e8ef8925b30543ce84a724d25d42272d071182a508427287830196221623e84d089cb1dbc593865b18622b0c4dc89b520e25084606847702ca4fcc30487790efe13945bd819103b646dc0f88487092e12644168c11180604b43ce8bed03f61ee407b86f1106b49e41b344e5964e13946064829894e1322272c66d284241c43b793f30c12166c60a84a309ca1e7494681a925b617c420b86d700e653dcb2c44e5a0e2305461884a31dfe29740f2866d28421dbc9f9877f0ef218242cd8ac302ca11dc4dc89b51822065420f975b0bde1e6c3d693730d3e46fcbae8ba9079e221441a882903da06d496380cf00ea) (ReplayFast.packedGroup 6 0x128c3268601267223b441788bf0dde264c4d189772e561f64501497792ee26b44d789b0935b14ac4d6497792ee26be23f84c8935b033c0b395ef0a8e1f3c0f649a38fb228324c9c64d267223bc41288ed117e128c9598609140e51044c9972b13062774a5089d09327135400c86990056060c1d191e925ae11fc4bb89ad294226ba2bac1090e7a1264a5685748117022c2c89618811728145078591004e008404589a3024e264c4e9943504461f644c793a10e721a44010858f13fe172c8ef8487031e065c4f3879d265a105c9e2828506ce112c26449d3934642ca4c9c993137a59ba4c9ca051346264c0108591004e049c3488d43238a0a247db86950ea23efc879873d069226742e5858f13fd264e080899293474accb37499982be5812045c08b12e71f644b8408b941e163c2c8802112e618045028699004e1a24a1a941b0cde23bc47a88b9102e022c499928725b6089c3c780f7025212d46089657027650643d9847f0dca032c97680cd1301022e502941b2a361804a1a866f11de209447686ef11d6199400c802b004e00840ca8999011626042cc84fb11ba1e5c4c749998c0252844cc816713a61f648694999832a585460189fb134657bc3808c1692e7164450294352836163c300866f11d604b400c802b030a087c01080a312e606449fb91df03b626024b9c99512e6266403e81671d655a0e2f793c4acf3121c9f3566f8fce1f644fb564782ca434c4ed541d8322076ca0e4a1589465102507ca15141d4e8632781db020252b49d09646acbb0e8c2354a158fb2285296fc64f25bd4c163eb93049327040c4c952d1842a067496853898a561964adf80d32711258eb2b8962acb30a24a30565780fa01ec4d1563991d6231c2b953f386ba04a2869c4d502be059c9f98a0ca067434c81983ad076e5972b0dc7d9139558663ec895eabef51fc4c5555f8bfa5d32aabc6ff014942ce3ec899c9ee73dcc85982e91ea9555609c8dd4aa87179c3da43c9875e54f41e49140aa7b0ebc1df9140a77b4ef49f3551b8fb2279aa69c3c1210151fe3ec898ea8bb18449e285ef277150d6326865b131550863ed8a1290830854420541b89aa006401586090cba5d04952541183b64bd695192f4a81318243ce953ca7e718243c185c098471e0c611534b89064d2a611c60b1845434e81994d307560ed486953e585725a0a9e1c2192cf1281e3ce866d035254f2502ca050fb2281a976c5fd25d93dce17c82e51ee5313638b95108e8b040462647438e8619dc3a2537da6fa586c66d53838c0a10c483c537d8fca1f8c6595347a93e5a02982c7e314252a2606980cd15114bee7cb87ab1f554b760a680f0a4a7034432b9417252e23b431188bf2aad439e87387a50f4e433417c8f90a1cf439c3d590d305f23e5a873d0e705f23eaa494c73312510b3e24d9253059d4ae635f869ea4f3014c1f08256a41b1b1cb1c51f3899213440a191e1840e0d4cac741bb8bee06ec2d551b59ea20b947b7519d87c65582766cecd0f8e3b3a89ac701234143fe87f913518a945b620f81651fe544d63eb8c52a1ff1f643f18c56a1e71f644e648fd84561b4447e50939db20a548525071a9e640ea7f4c2bb286a0b0a420c19d10813f4621184251589309e3cf839f0825308e0bf85c0983f05fcb914c1b833a0854a8d4c19917a151a609c19d2a3530460d4879d268d3036216816925e9132e23e84ca980f1e749e14c038c064ae2281c6570a564e8c06793e5117a140a5becb7d065a0cdc89a4b7d9fd20cac7e84b7ba93e512a547c23304620af252fc65525bd2976103812a94974834b2c49b589ba424a362c4232609140e3e5854688c7076c52a43b182d64e92100c1db019e1e5c9f48197092e20ec41e882f1116292c98483b1077a10020fec7992605064e231846a80e7064ca109071182a07f40398201182206843ce849f082d08060c981fd20e23054281821b14ba08045d4837103fa41c460a8c3100e608042818193164e085c5bd8797092e4fa441d882f107a222c3628c0d285a300a362c19703b6196c5d483a5083a2a3c2008c0325f612848b694cb2e0d140e1008ba900e607f48388c150326508430886c50a064c0c95e879927924eb46088e0f136a30348ca841d14be2ca687f90a3076e43ca4dad071110a3052281d071182a140c23e907109a23052281c1fd2842064c281928f182241c460a92950d8a0734707819b04022ea40398c0d29ea10744da89bb14bf098c60189bd8942133a4ddd0a3076a43ca4dad005051a4042281d4210d8a1eb43b781fd18621bfc60c86f904022ea403981930c22171c4dc89b520e230540af944d09a2133c6ab846d07ca121c60685d1093e304420e89bb14ba140c0ea894b031e066c0cf89bd146630a43bc85b702fa1a7c01691bf088e49b2519c6532d0d26f620e88d111b62224443955f2cad140e37c85d10f5a1bfc30881c3243e17c42c685029377355c098807f2e62252a496c7652d311fee31787228d8b064ca109071182a545c9e4815f0f661dbc0fe933718221e643c985e70bc208045d486111862171c3de89b9136a134426783e5090e303420e86c50efe1afc614875b0ca61ce43ea894112861bbc44585ad0b92128496e46c587ca1e3c2db91bf088e47848f9875a840301cca10819327261c0436282bd289a4f2a039d071182a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4401a83c1036637b4b51535d85ce3e7a998c2e305fe0bac7b892131e494ab6ae292ad05d24492984d30905f20c0417490b8a6133d347ac82e51ef13d3617582fb1e994b9e17c83011bad4b368ec9589254948de1e196f0a3ff1afc2e85141acf61eac72f50478042009c0924cb58f461f5c9be45838766110c81943c78bee4b320d2c3c7034a32d21e4c66b0bbe160c32243c78fb64df21d9c3c723fe545480383c3208d0ebe1d99141075d0ece1d983c8a4371ae43c651ff878e54541dd83bf201d479612189e722fd47862a089f885971c3c1a08d5323ca0b2a8efc45d27651e7e3cf9236a36b46d417c82e9215d474682c84b920a92736b0d89cca2d7142c270510f817205042c0806d27e543ee01b9674a1e700dca7d49f9808627e25e7c031179d06e630281b8a1a7195cb9550b38182478284ec64b27dd3d16021973282030404b2842f585ea3d1278ec6b51e3902de17580b69b770ee46dd507d828252a2837c13d2b2541a62fd95ee8d931ac436450678092598a832c7612d2d3a5618c8e94818b0314ad44721818a1c8281fc65d23fd3fae2c6808a9f9b0d3c902868d2a213efe04592e68157107c0554d8fa6ba363a13fd6a104fd024600880909f6f195cb064f6bab1a13c22a1c6510a853d1638691d09e4f0f8402981829e3b010c2714f19a4de4c22272c6d9056e13946a74f138f361b64a8b4ee78d061a3c3cd86f72e7a1e3a759c64f2779350e0ed861e9a2b09ec20b4c17808a4f625e2cadb02ce2d02506c7bf276d281e8a58a05864a01ca500c045017a052c07549ff8976486a4fec1b3010d27ee1e7973693f31ad4a3a824293d30d74a9049e78d5e464a05bc32d016e351a4e9c2fb06023ce24e5c94b1396413a4a5c2950526252a4e8c65d2c01273e17c807293970a7c83449c9a19e0c047a849c7938e272415682ab1dcd27264e38ee1055e43ea4e3c293052a0a5c77e49c393860a3414996609387270c14f97389387428c15690a6937f0ff485e49b98e2e4952491c685124526c6790900d060201ca4d6cf291e6e0eb479349a38d5e543a4d0c5e30c89265e4cb910f06763f324cbc33506663faa4cac3011327264c19a83331e39264e7b5833b1e25260e5e087d9178925d61da94d292e72cf43ec8b4092db0c24a26496ba09e419c1d4906892d325a4837832f20c925a619a832920f9259e04c925092c7184410b93a892c3062c016819f23b925660d0860b2771022e982808a92a303344ac494985d2447a421d2a507ce16f2413c3db07ba170a321c4d5003200ac0c1959f0b81174eb97947c8ad7258c4a8418f83b607fa045c08b1426022c3ed89f3031e266c502898b0ad625b42e9873d13961284a2089d70fa6508a2e9c08b0ad625b40c7899b1316076c3de87db13e6283c502857513c2127c94689fd0c06174c08489cb285a275c49f9315105a282c463941b268228022e9c19103b607ec41d882f127e51044eb456b81161f6c4f98a0f09aa15ac5058c2313161ef40c7899b140a006401380210ba61cf44e584a1283226f423f821b1372049c4ad80eb020203343e98f188ba7184426a80190d321a24010857513c21e7424f91c5257a4a349e286292cda269c12e96911a2a05522bac4970f2e190c9f4456b81161f6c4f98a0f031e266c50285a32dca27843cb8497032e16644c581db286a1ef433293e91076210c46f89490a561f54500856b0b1e174c2fb89fc831f022ca10808b13e6128c4d784a3256615d44b093730bde063c2ee808b131625b44ad8a0f140a4a2c4fe807d0b2a209ca0d8a0a92c3022c2ba895b131626e40668019004e03ac959896d094600ac344802102522584a2089d70306097c0b295311e6a0ddc3a9835d057a269a4b0c98b142625b400c802b2882275c0c1816512cd15d60458a050d2a1a442ba89f303ca4acc2518219252251944b68a1313c2272c3a8873d092a45ac263841f08fa275a2bac7db1426022e5078a050d2a1a4404589730aea258432587d912d2164c4ff85fd12ea1d444b58981926625e60a392da92d7192c2c989ff0bfa25d4348802113ce0a244bc82150cde25c44b5898e92f3192c2c989ff0bfa25d44e6866f11d6231ca8380f726c925d660d967312e2279c4c7933912d7591c7a2496992ca27da4b3c7d31e5925962518efe92c3280c0f28a050d2a1a443f089eb28ca1d444e4873d03ca08642519465126642744e4849513b915d68598a05141e022c4b989812cde164c2ba896913f115d62fe85752bf223ac47688ef025a231c41788b92a0e03dc084896b12c227344bc896727d25a4424f89c292c31284b48836712c2506416881db08da56fc4b2496b8d2a1a244b584a128820d9c16887370eb61b9438092ed010225d44d081db127d25ae0c8897913464f9c4df8487288115d62fe8a030aea25ac4e4496993fe192c2ba8969138d26062c98a050e7226044cb903f132926062c9898113f217f434a869114061f843a889eb12d71284b489441286a260c4b589d10cde23ac476812d105e268a4c0c7390b26281434a86910c9640fc4c9875112d31284b48944112d2273c99c88eb11da04b4417898113470594af8933093271ce481f859313d21f6c4ff497f8fce25fa4b9c08b140a58644b987d9133a280c281947e92e7283c04589732cdd25de306852692e74acc502961912e6) (ReplayFast.packedGroup 6 0x58c70c804b005a031c0a1851d2709058e3548d270076099c14f82f9047e213445980fd0b36138c0a78a8d019e12045924161852235d40d786a90076099c14f82f9047e213c474884d101a211441580fd010e378c0b38161245e35340a18163009638642d38e2907b2382c1478e250d9a1b9c214838a851f17842f181f706ba104c114c2072a91058e01d8267053e0be411f884d101a48bc6a680871bc6019c119859d0b4200b49c280ad0a0a036471d8e250a3a1d5470c85411c4103f613380871bc6166c2f085d5051e35d425f8cf7087a0a7c4cf8e1d01fa38a43db87a918e6059c59f40fd851e35d401f843d1b3a0a7c1338239010e378c25f8cf7133e3874b52884d116621143548163035e019c11982290b3a166c2d091ff1c420bec4fe804527de0524016939f1a9a2c84056850501c203f4ab884e11c3103f60b38161144e162c59d80fd12fa1fb24fed1ff071d267e2cd82b7177e059c585443d897e33dc1478d75007e099c0438de30b3e166c14f899f056e53c46a78bbf1c320fcc35a85a7048a38a442586b9112a10f43c6499f851e0a7c6ba803f04ce3874b52884b112a19e670e84f18f56130c2204163851e35d401f829f04ce3874b528845010e378c25f8cf700ce08cc11c82290b3a166c2d0899f177e19e48ff8e2105f62ea419094c3008a4fbc522802d014a353458580ad0b16058c2788bbc8cf338742f085d51c521edc3d48bc289e303f43f644bf851e35d413380871bc608cc2cf859d0b36178c2ea8075054a06cc0e98aa915aa12fc71496a90b4e213470c88030cf21b6435d89070d3e27f4693813905f2022455d85050e5e13c24fec2391c420bec1908aba920f014448346799c5217842ea8e1d0f6e1ea456c44bf84ce175414785e300ea074c6ba81b3054a2aa401f80871bc608e48ff8e212bca213440184bf1a4e19e46a6805d026e020a33cc075046618ec31c910f0e46167c2ce859b0586295c90d44bfa3fe388411c80c9060a0e3e1908072851f166c2d08303031601541c791ff051e38a21c7ce1904ce349c11c86390c5638842b383050a820c84604428f84ce166c0c381af0bc617542d0818b008e075467b82a500aa386435a83031a4e00ec122884b112a0e3c4268803101a0a3c242438f896a1e9c220428f979e35342cd82e30272020c044800701ae13744fe4267874a0f041e183a91aea38a470582671c3a0a9c1818d270b4248aca0d8e19051e33da181c04d2cf90a3e8ff8e2104ce3874285830523c1099e35c85d0810f385404383bb075238442218e0a810f0a3c2cd9247109a200c04386b50d5e1acc3548e191c4238a470e84f729e2349c67b803b00be04e404280830a0a06cc52c8d74810f0a3c0438d2704ce0fdc705823706064fbc67b8141017238542218e1104c208e42f185d5057612f417b8ba91b3a0c7c103855d01da0134aa48d7503a612840d98aac86070a3c9238d4d1c2a099c1fb8e0b08863844423886b097a0bdc199837e84cf021c6939247108a20ac8fe8e15051e0c0c1c78cf700be385c13386d11c4a12fc1998d4c897f050425f92d2871f0c0c72e826904ce19e40048061071e3534705823727dd39761998d4d20de12fe1038d9c86070c9c13482670da20184712835f1a99021e923884b112a21144158e15051e021c72e83031c524cf41f984bf0f4e10e299ecd9d010e38549238845105639742368239060616842cf933d1c160e8c1f880470b364ee2181ce15248e2114415808710963974181933d1c162274a0d8d75284307ac25f847aa837166c2d0804707be062a99ec46d0c7a18ec1c484689cbb384472e8d9c887b1e8c21e4e5d852235d42218e0b07ee247a2a1c59b0b4e053c54642918b36168402393b8810f491c0438e1900862134401884510560a3c130859b19ee017c09c8291010635d40d78543030e0f941eb8e292432382a2a1c0c904723844181831d1cb903562cd80d501b602bc05a85410a8635344fec1471519021e4268803010e349c4fe884f11d20a3c2cd933d19ee53c428e8e1d278e1b3c9308e28a67b00ec147859b0b42017c09c8291010635d40d7818493fb012c02a8cf71aea017c09c8290810f213c474884d10060a3c2cd8051267a3874a7896c519ee141401a805f010e27f40d793f3a76e35d299ec59b00a21b3c37486e70a0a1ea49e38e28a48f491c147859b2835385614782610b3617842f1841727e638544298847267a506e35a86af1c32388427b8d2705f2547299ece1510a6211c2f085e304c2105c9f99247ad4600bc01a803f19ee35d49de8d9c9c2b17842f18261082e4fcc70a83fb051e166c923882b108a506c99e826d1c3a19c4b518043006a3864a788cf6a8370a3c2cd800100be5a8cb528cf70d6a3874a788e18868f01841a38266a7e70e941d4961d1c15491e70a83fb051e491c1988268a48f4fcc7088e1507f60a3c33c92471c160e3c0049420a48f1b3c70e8e15248e38941fd85e10bc6098420b828f0b3e168411b83a307ae0f646ba8e290ea65aa4710884d1166506ca10c33104cd506e2cd806100be353467b94f127de3864693854124294fce31e863b08da119a9f7c0450b3a168405c95c2a77b166c2d093b9838e06129dbc59b0b42571a9d9cd830366341a9d0cd7f0366340a9beccf3036635ca9b2c5d52ad537b61a98a5c8523)) (q (ReplayFast.packedGroup 6 0x9346104437801636f4120803305e238a470e8e0d0f5217542f087b70082349c0d88e19009218e4315825f04ba0c5c1598e210ace13842a08e0b075a31a2178c59f0b3617842ea86c707c610da148c00b1b7a167c2cd85e10baa0bc41488e290d8e10de3dc878c852306c470c80331b3a0a446ba85a70ede0bc470e859b0bc2175470687b709e10bc601982410082349c6ce82911aea06c470c803d1c3a1a9c0058dbd0b3617842ea83e307aa38a470687b71c16169c15687a90fde2fdc90a824901a230aa020ce1d03623864353800b1b7a00cc0248241062a5cfc71484f507c20f5421b8e0d1aea382c09885a700820bc227ac00b1b7a00cc0248241062a5cfc71481b11c3238742cd85e10baa0c0c6ba8e0d0f6e169c278c3c50f5231ca21bc00b1b7a00cc0248241062a5cfc71481b11c32166c1f08d750b4e052c54641b1801636f4019859b0a3a475a019c0331c19021e2a090f2806733dc120800b1b7a178c2ea84f11aea074c0d980331c3a10dc27a8d27009e0c540d880872e7e2b441e28e2889eb002c6de859b09ea562c2c791d689eb33dc09c8437006638740058dbd048213c46ba81b30baa178c0e982ab0bbe386429390f30a1615045688e21078a47fc71444378066387467b800b1b7a09042788d75036617542f181d30556166c2f083e31c521edc3d48af7156e169c1248e19158a562c8eb81b11a4e15541808e20806733dc0058dbd048213c46ba81b30baa178c0e982ab0b3600cc6938437056a2acc27a83e31c52169c70c85978a36475a27acd270482002c6de86390c564adc8fc83171c32159c7108541156113c62cd85a100a60f840c544379bc6017c0188139055609040d980830ffa10dc2708e0b07562aba270c59f0b4217842f19623074510de1558241001636f41d283d5155e382a019c00b1b7a1af467b82ab048217842f185d5009e0c54b4d825f24260ad41d283d51aea074c6f184151c1600cc0d98aaf00be0fdc3fe888f157a020c1bc8436897f14f4ac54241801636f412083d707ba38a43e48e10887b11e403943f987ea482c48f43d78c7618f4234428f849201ca133c1432ae509060058dbd0b361684af18e110b42167c31d863d08d20e8c1f98467093e101c6f182411a4e383425e8d75077a07ac59c42419c1a12f4149800b1b7a08c4a178e2105fe09049f293ef1c3a353436783332a7509060058dbd009e383425e859b0b4233dc12081891aea06cc1de8ace8483166c2d085e30baa5b720d8c59b0bbe175429385572b15069636796648097012caf4416382960c820b0c3352ba903f636981b0810f166c0b040558b4e150460e4043996a069201fc50b21f5002e7068239010e378c11982670016384425e82f7053e00fc36c80431096211c44a886b01fa0df419381631a9a0cec71280550363167c2ce86b727f9058e36c8e11097a166c927920507e60adc21b8cf7035e06cc6ba8d9d276e0c7406540fd82c635340368e11097a03f4193837e82c704c409a81371a4e33dc022923081fb1b641428289056e0fcc67b8437027206bc0d993f31a4d010e14f800b1c220bdc133823f0482010c3578e20807f002c70882f7047200fc02ac31f00e500fe01f8d9c8087166c021803b1c3213dc693403f807e33dc14f82670016384417b8e1d0d52090442788e91226015428e816280ab00fc67b800b1c220bdc70e82391c320154058c31d00e501560438de300ce0a7c133800b1c220bdc3548241109622540228149277a35d402a8505014606bc2784055853e099c0058e1105ee1aa4120884d1166021c6f182330b3e1674aec86c91c4a38a436e93fe807f387414f800b1c220bdc11c859b00ea0b0c5d480fd063a142c27b8e18801736740058055029200fc17182fb01e21574710403f852235d401f8149010e378c0228067053e099c11f884f11d202c40d88e891c3906c614f880481630a446ba803f04ce0a7c11f884b112a021c6f18067008a052428280a501460adc0d7867880ab002c11c859b19ee02c402a8e1d058603f40b0c5050a16570470c40fd806a099c14f823f109a200c0438de31c76035471289e91a9902c617d80b11c41035602e81370109015607e80551aea0f9471480b10f8e388202accf7010e378c36c80fd0466178c2ea815f0366074c02a81371a9a443c0588e2123de1ae43e38e2881630c6c2ae92dc80ab053450c8483044d002e14f80fd04ce021c6f1859b1a4e00ec17c823f108a2134423882b101a200c4358161051e33dc09c843d0a0a002c70c86bb2d8a13bc02a853d1aea035c0d980070105002e01d8267047e213440188b3101a212c40e8845105603f400581b30106001c00480d709ba05ba005c46d19ba165c6ba80d507ca0f5c7148e0b001624943ac8e208017141c28485a509ba035c003800b0162020cb5581f103620fe49d5443d827259dc04480851a9a06cc0048d7507ca0f5c7148e0b2d560fcc211924f064e0df2147c6d91a4e0be411982390b3e167415b8ba912520c820b0cd270076099c14f82f9047e212c44a8e1d02c213c20b1c04b0b364f1c9b684f51c5214f436087a91c4253f437341619c3a0a7c07e82390b3616842ef85e10baa06bc0b08cf7058606cc6ba83e5030a38a43db80550f523864293850b17c105860d78d27010e378c119863d0c7216742d0806702c2) (q (ReplayFast.packedGroup 6 0x8b614b8dd2801f0954039400d85d202cc006800f045a37146bd8e491bd60f8c1948e5f1b764844163422d801a0ba405983a5007608b40a98d7a801f003417480b3074a003c6bd8dc50072054c116c9192b7a0b32007c00d1af608e4006838905d202cc01c8153001e21ec431829109b6396a007c15300720e2417480b3058a08b406483a51b760e4448f867f0cf60b34430800f00b610dc27a8249049e3924b9f8e5e89eb0b141f9805b0c7a18ec140835908d510de119863d0c7216742d080c7005a0cfe1298072801b0e2417480b3058a08b406483a50c7a18e42ce85a1001a10dc42283e1067e00e40a984db1b760e4448f867f0cf60fcc1fb83f5059a2184007805b07ae08cc36e81f705120a1c063835b005a093c6e644db845a21f443d88632d7e0b3416387090cfa0c9c19487f700b610946f88db91bfe120e18b8072884b167c2ce82330dba0a1434f825107de1afc6eb433f874a0ba4059800d086e21141f0859f0b3a35fc6b8823107c60cfc43d88632d7e0b341638d8d0e120ca43618d73071b1b7434f433f9b261d741d282e9016610dc42283e11ae221a42f085d524320e3419f8d7307e6360c0fb8fb906b634fc14582b504920cb490e87b7084a301221bd1b910560b3416393f10cf60ca41c6839107e6054c69f81f71ae5003600682e901660e946c88e7702a610dc6ed83e1108a46e441582cd0cf60e4221bc2e90166167c2ce823107c63a746dd887f10f623a443196bf059a0b1c74b87090ce619dc19486c30d3e380c36c8e8f03630ab43d486e6801b0ba405982c5074a166c197829110c246e44248869098600340d88d7f07c235c41f18d930066165c6c243e180760a7c11f41b190f2212417480b3045a0e9401c81531b76247c1c883f307ee0fd433a867f048e003c02d81b1051637941ebcdf11c0e0f8c6dc41b1a43a06c46a28db91b9a0d64927400d85d20cbc0598291237221a426182f110c221e4424870f045a0e940068d891cd63a4c01c815307c60e446e98675053e464a178c2ad06fd00363ae8dbb0722362400682ad0d9a1a943d488e2836306c415a8249049e37c4b9f8e0683632ea46f282531be246747034079819218ac26d86390ace166c2d38ac1183a06cc2a08e568083032431584db0c72159c2cd8d0f00aa339a019c04109b6032435e800b0c72166c31582e900f2159c0d882f11a1e1504019825b183a014c2d38ce68067343c2a080c90c56136c31c8567007a002c05983232db20f542418ce7006633ea178c0c900160ba4358859b0bc6175409c82f106465b641ea848303a60f5c15583e11b1a169c0d98ab287c30ba401e80b30a821c348e643d7819218ac26d86390ace00f40598e571af638b42a080338b4e00ca178c0c90c56136c31c85670b36096c5d48053055635ec02a8e568363002c12480fb85d201ca03cc00b05d2010435884d3016608c42cd85e30baa03f403c828b056a09240d880fb02be169c0e98ac103664df46898ceb06521b4414880cb10c2108c3f9826881f70ad4145800b05d202cc07d83e11b22339c1658d7281f70ad4145800b05d202cc07d870f0522219c1788ce719e60f6c47e875d19f50bc617480b302720bc207dc63d0c7603ec6c842f1859613c425e8df0836333fc72d82cb1bd501e611880fd00160ba402086b109a602cc35e822d0b3e167403c82f11af6396c02983db0e1e0a4412d81b11c590bc6020800b05d208c407e807905e202cc21b84e102720f5c1ed8d7f1b2212f427843d7808208c407e800b00f20ba417883d689e30cbca8244e18c7a18ec07d8ce6886f08c435e859f0b3a0aac1498ce719e6014c36c892904b50bc61f083171af6339c1558ba880f30ba43b7803d09a602cc2cd85e30baa057c2d381d305e20f5418b8ac1175201e41558433019633aa03cc22d19fe38b472d807902a65b5414842f18baa178c0af81d305d202cc1d2859b07da0bc40f58931162e2a7421b8cff1cb604e414891db2cd510de2cd82ab27660a4c2138cf3080e2d12178c5d50bc6074c2cd8e491a064e841558ab282e7169c01e800b0166166c0f582f1116a1b2428284372cd6202c403881b237205cc14881af264a36d221bcb1702620dc40528ddd16610bc6059880f103e219c9178173052236d46b38267835e099a020c75900810a461979538848304c409a80a500c634fa0d8c75d10c223ec36589288083010470780c90645010615c8e0f09b6032431c859b0c560f841ea83170906159c0d880411c5a38fc6bc8de70a82169c1498be4808317842f181b1082a032431584db0c72159c15c80410b4e35ec6c685411ae60a4c1fb8bc883630ae435e82310bc2178c36c8b011a9e47bc1ad84128083032431584db0c72159c70782e3057200f400580b30b3601045f28c9f006636341b7893480830ae42cd85e10bc6150472b8041082a37fc14983f71795010615c86bd0462167c2ce86d916021a7c3a491ee80671ac42cd8be5242a327c45587ef2372395c1b78d468017166c0058dbd048200cc0208e0f27ca53c418a831707c60f841ea8e191a4e38847148e0d1aea382c3588ea08083002c6de824100660bc4714829103623864020843707c235d42a18d9c8083002c6de824105e238a470e8e0d0f520ab42ea85e10f6e010469381b11c3218e431586c31c42159c180854117d2) (ReplayFast.packedGroup 6 0x37fc3da87a707ea1b0c6a4833717da30f2178c3ed1be20e4c49040f9801a002400580f9043b0c24039416f8bc2178c10e40f9801a0024005871d046a167c2ce80f90dba1a7c12886c72582533207cc00d0012002c38e82350b3e167407c869f04a2095435e816f175103e60068009001608d41d2859d0b421b4c0b780f91be235cc1ea84bd03d600e444f889d101a21bc9178d49018228d4129802d00c60e1c09c8cf281f31b4c365800d00e605bc004800b046a0e942ce85a1061a092412982d705a200b402d80f900c60bc41f08d7f1b12363467384bd0d4604e4018838710da240c3f988010dce09b4214808287c317542f181d303d6340c9d08da90272051c50b42f18baa178c0e985e116122a5c19893b308aa105458683f71af206cc67d40f987c210dca1081eb1136227c58487f3101a0cc413680f907e6115417844379ab20b2c73543e19a7e0b2c6c442f1961a2c241fb83331aa105be14982ad1bf903e67318d831a023572006c00900161c7411a80c902de0b8c17883f1064a003427a86cb0dba0af44e183e90012002c1d2839308aa03e41f08dc91ae236e46e681eb07f62c3207cc845109647f444e83d501f2398ca108d8281f30cc407c43d59be250846b9439183d611ea178c48102dd0b2e09a94fe858b36342a08d8482df0024005871d046a17842f18a3501f6112c1f7816f043b2484222841282df003410e82bd13860be4973816f1a8a0ccc6dc416f9b72167c2ce85e10bc60f6435f8dc1082a2fb41fb8bac81f70024005871d046a0fa41f883931242003410e80b185f20bf46e4400d8b3e1674a0740098192003400482c502de03ea006c00d0162002210ec2bd13862ea2058c3d5016106c62408c1481630ba416280b082e717542f087b7055a2c6c3d4914082df1d5419140d9807600e46b84033855a3712006c00d1af2002401982e9058a03243aa867480670b1405982e9006602c60648755071d00ce2cd85e10baa0f8c7168e45016238e401985a70f6e38f415687a917ee092461540b18072166cac591d70a7a141405880d71016240c40080d919f60aac0d9808881b314142cd94f11c7a0ab42af40b18272147467d4009801a0ba405983a50b36178c0d880b101b211b41ea83e31c8635e46f38e2d1c8a0cbc387829100721b441498861059648843f9881b19f6354407c95371c6a00246d084c50286081c10e81af02de169c71c91d729e24ebc1c88ba881b306c400682e9016603647218e311bce0cbc14891b910d238b425e829306fd036605881b105d202cc16283a50b360f7407d824904a616941788d7b1cb637ac72f803903d60a4443088650fe620340b080d919fe14f40b9958b1ca10bc60d880b10b4a0e9425e82f11b22380c1948f0e85e306c405885a5097a0f7417480b3058a166c197829110ca46e4406886905e213846b98e071bfa00e40f58033086e0362270c2e9036202c42d284bd065e02cc14891b910d20bc443087f301f6094c12482c5074a0a4c0b084f12a6e04c402d8f0f1b123a1427045a587ba0ba405982c50b3637c473b8e7b1c920a4c33c82cb1cd6340c01994f11ccd119e72f85a71ca102c60d8800d05d20b1406483a50b4a119c05845a585d202cc7218de71b820a441468e6088cf0ba405983a508ce376c6e28db9065e0a4436888610fe603e42218dcc88cf0ba401d8467108a0f842d2823e88cf0ba405991b90522380c19482c68363003417480b3074a119c0d88d7f1af236446bd83d5052219f46b841b1801a119c0d882e901660e94339867b0d4a0f6474e8e5f0cfe377a352c2e9016639dc7248dc90cff0a4433ed24307c119ee1ee83d51cf519ce0068467036208cc162859f0b3a166c339867b07aa39ac36c82b50d7a00cc8f7869f1cce562c39791c88cf71dbc1f882e90cef12040394673807206c417480b3074a19e41ea86731cb6376c15683e1108a213c8dc88e924c219dc16646738d4a0a4443088491206091c3398dc48cf31a9473b8e4905225d0c33941b185d202cc16283a51c8638c414888611092240c71683e11b820f8c72286791c7a1b3435281b08cf30f8c72282330db20ad435e803323de38e418b91c88ce71b340d84467801a119c25e8d7b1c5a12f472d81eb007212dc25e846d05d202cc16280c9074a166c197829110c22194424880d2cd648bc06c813906f614f4a8e867307ba562c67f8e5f1ca20acc02481728ce7373418e8d4506b22c7a233c2e90166119c36c86731b2236241978291237221a41788d7a8ce707ac01c846d05d202cc16283a50c7a18ec23d8f0f1136226444f846907260c9c197832d109246e44068d67059a59ac24586730272091c68982b31bb5119e31e846d058a0e9431d846708d20e4c7878327065e0cb4144806d1acd119e23682e9016636441978291237221a40068d7905d20b1431e863b08ce0e4c33c84a105120a0c036828b243a34fa33cc00d1af20e4c162863d0c76119c17480c9182a5bf41248283050e35ec1ac80671a7e339c155921c801b0b1431e863b0712003423684688ceb0c8c03945a5851a37aa2a1c6dd06b60a2227ac59f0b3a4ffa26dc2b7160110963928711084912fe1598b00886f12fc6fd426985260fdc36882688723095439c8231058a177c2f086e307220c5c8f7439181660ba414891b910d20cbc73584c305e1)))) (q (q (ReplayFast.packedGroup 6 0xce41eac7cb1d050ce62cd807304922c5c51084dd0b262c42169c2fd019218ac3ac863902de159c019800d045607ac6c88d8d04ce3614356804084cf00c409c890b1222244c8fe880d10e6058406b83811ae602bc19382b50db2481469f422b96260924591416d9ce2340c6bf8e771cce0c0409c80310d5a1504020890f122222bc400880d124a035c06d800702ce020a07cc1b307ee2af2019c009001603e40b6822b0065091e1888072806700cc14682931b8905b6019828d0526371407c8033052e0a54149800d0012002c11a80c90c7216742d0862b02da35ec72d8e5719fe394c01c81eb066a0124707816f0ace3944356854100822cbc48882d3101a00b491780631aa905b60198297052a0a4c004800b19fe39241848e0f1ca503e601982930602395c1718033052a0a34149828b1b8a535467f403380660a2c004800b1ae603e411c816d05c60bf418091c91be20f5c6ff8dfb08961c5c3618de710ea37aa0b6c0f90066166c0b691d702de37f428e82af19e505b601982471bfe03e411c8d7300720034701828b01920e9431c862b1bf6159c35685410082243c48888af1036203490a83d71c0e07ac1ee922f01b62c8c6f38d490272094c0b68cf304ce3662123c0f90012002c115c30d00e503e60198db9053e37aa020c70b249900ce145800d0012002c1d2859b01f200e402080332d8e1b6405692e704560a7c1508cff29e2395c4798247109a359c743880d015e04d42a080d6848f166ca7883a50d5e23cc385884f12261ca42a08e5084571b6405692e705165b1c2cd8ddb1a8a091c4888dd70e160ce46e894f104550ce619c838d8d5a1ca2056c2350b3e16740564247826a02bc01c82350b3e167440688b3048e374419c921501ae377c97386bf0e2e1a7a19cc5410eb2375a123c80d026a02bc11a859f0b3a166c35d869f0e2e4b9c06b853d2d8500ce0208032845f37241518e6a806708bc0198dd2845f0a7c1518e52845733bc1558dc481f70ce459540559b920a7c724404181f20a2c004800b046a032431c859b0c5603ec07e822b008212fc033822f069a0a1c16996a723921b1c2b382471ce239ec733830100a9091e2f085e300f3112c20940418456002400580fb01fa0a2c12380791a06343c68b8309060247240208d0880f308ac1238009001603ec07e80f90516178c2ea82ab1c920c248e48e5f03a6395c728830100f1091e1f18d0305563922115c009001603ec07e80f90516003411a80c9074a18e431582fd03d608ac12383dd0d8e5a9c1178d131a1e33ec67f82ad097a342c1fc96c702de341c67185671a120d3419d8541165d091e17e80fd046a003cb53822f1a1e1f3c68b422f8b3a1684024953e845b3a2c3e78e92845703f414582ab055e08ac0f582fd00720f747168e53045e054cb63816f1aaa08b4728422b8456397a116c0af00ba48bc269929a84571f3c72b416f8b36165a07ec2350b3e167438b86c30d3d03ee36c80fb05560abc72940fb8db203ec68582ad19fd03ee145800900161a0c024825b0b3a168411a806705ae00b207cc0f90db236241568d7a81f30e94004800b01f203ec67382ab1af503ee11a859d0b42012425f806705b600b207cc28b046a167c2ce859b01b235c417c82a30542362467396c70db253c469f8d85015e04d435a8247109a203406b82c5015b1c5c97b400d815a00346bd40ad801a002400580f9146a120472480f903d613040568009001608d451a80c909020c9407e800d01b20b8c0b780fb045a0e9423d822b113508b6146822c81f70e9407d8db9047e212c44e84c108f505be36e84f507e103ee14589e907a903e607c846d03d605bc1c680ad0012002c06483e1064a03ea1f0c23501fa0fc427a86dd07ab36e41518dfc871b0bf405680d9001a0e946aa922f101608ae424951d1b8905be00680ad01b20bf4004800b046a08ac14683a5047e211c435816f1aa90d1e17e807284570bf40648d45245e202c3f9822b1ba60bc614b81a4845711b407e8a0482df04d4199838081f303e400684811c9103e6056800d139e3712056c009001608d438e82f1001a0e946bd8e53015a393407c8e490612112c1f18a3502de38b472f8d551bd6054c1fe8297034a21dcb5540f9801a02b47268d7b0012002c2cd846d05fa07ac25b80f9146a30546aa84c7026a288c06540f9846a1c741788e530b3e167412482550d3e1b746f5829706622fb458440ad8012002c11a871d05e200347298d7b0b3e16742d08355088a392417e81eb015a092412a82530d3e1b746f5829716120ccc6aa80c1005a018c67f81391442051c6d240ad888a0d5438e82350b3e167451a8b1f1aaa115419983ed1bd61b1c1c6400d8012002c38e82350bc2178c006823901f20b8c17e8301146a0bc4115835505c2111422a801b015a35fc7388d591cd638c42128039055a08bc0a98df1082a0ccc03081a507ee2704958422b801a18f431d822b07c60f7423242f18b3e167436986bd0d3d08ae2f085e30012002c00680f905c60bf418082f104c2105c14985d509861ed41158e7b1cc613243d383fb190108ae51a844b0eaa17842ea87b50bc6098420b822b1cfe358c6c68e991c7e0fec1a380af00c200e43d3815313c64ac219bc47d00850bc651a8239046a167c2ce85e10bc61754178844b02de104c1eb8de71bee) (q (ReplayFast.packedGroup 6 0xea47c9486185f639041d48e58903f399440f83011bb1207e1d483051c81206e04f87050585206636a87068d9305943644815902a3d441508ea8902b0a7c1558ea29017008c00a80ea900f56fc8d595f8900b4a2c05447fd802652f23fbc0bd24bd1fbe1d68dc08fdb071c3e7c04703051ea60d0932c8f1b0c04867478785d240023b8c3cd05ca40623aec6bd24251b4e0b486c9885e401235dc6c728090c2635d830920591aee1d483ab20111ac615a92b68d4b012412b467f89ba4e9a33ed02305f6400233dcfa505f63d5233cc2d100e519de0c886011d6519d63ec8bba801b2db40068bac8ce7086c04981cc87370e6c3b6463d85560a84866462b9e324fa22f1c7d91639172632e93de8b4b086c04c967f05761af4160459da97e07322afc55f24a1165e0e9855f839a067411141fb9022205409688f12bc207ea27eca4b082913d6170872103d21912278c1a909624f02270c5e10e324a4a265c4a30995134e8d685aa898f0d5c0318581028a04a225fc6ad007a137a094c0c1025112f635482a923250bb614d8f4720f60bb482f44118cba1042104c6090be101ae0358208862f1b0c18b9212896f0bac09b832d016e11ee4db838088cf10bc83c44379e1a1f1c7844435a7b20044a444425905a1724b8c43f980224e021f7c165085e48d21f0c6110b8d08feac4823e87af17d498a43d584ee105a1c8c16b02ca2b8a1c6c013116d0d1e0b48b4a84cf099c95e43398bba099c975430987824302169c01501490b16327866280c30184367833323a5099e35c87b8847f47e4363966c845b014cb4041eb863a05cea29807281fb0c7c1e5807281f7184495e40d989564a12058ca4b082d02be25793c08073081c0a38222806717842f18412801b2eec24b8b6a801303ec00683a5006600e406c80af016208fc423886b108a20ac004800b01fa12d426084bb1afe39dc7318da903d605cc6ac41eb86a6081c22a84b32d8238c207ec3a5006600e406c80af016208fc423886b001a002400580fd1b2227fc1c38e911b0604c409c8d3f19ce42cc6b640fd874a00cc01c80d9015e02c411f884710d6212c44e800d0012002c74883911cee35644ff83871cc604c409c8d03216636a207dc0af0ced03e63788042816302bc0068009001602c403980f906221d6a07cc0af007201cc0068ddb016235c406c80330012002c6e481eb01fa351407c80fb018247cc8d040f9898203e45878db9272a5bea115c51d26d903ee6e483e9057a371422a834f097a03ec6e64173826a05be19d838081fb04d413340b1807202bc058867701f905b62618b0e81fb032450240b1807200346b880af0066002400580ad0db236e41238dc903d602c407ccddb066a2c2458e84c10fa65b2c6e683531a8902c637a80ac815f00e497387590012002c01c92e70e2e003417c8d7105c600cc11a859f0b3a177c2f080af01621a7c07c86e281630be401c8009001600cc17192e7015e02c46e88d710b361afc6ef85a70e622f940698b1681f302c46e88fcd1a8a04d407c8591020d03e66e9859b0bc217544dc8ddf0f625372058c7170d82155439b40af85f200e4004800b25ce02c4171800d08961c5c11a859f0b3a02bc95c83ee815f376c15e8c4d1a8a0cec6e285df04e64e3c23e8445089637346e084b907ea30e201cc00d0012002c2ef85e10baa02bc0b680f9007209240b782fd048239dc07e86e304e63134159822b1ab25b4c9d0833b0b8e2b2a0b7c28f0073003401980af02da03e4004800b00722ea4186875a8073177c2f082e305fa09048e48d7f1cd61b0c07e8e670072096c37180491f9a340c6ac81391e7503e60b680af00660034004800b0c7a18ec2cd85df0bc2175407c816f05c60bf412091c91afe39ac36180fd1cce096c37180491212340c27e834d0a1611945ee85a70cf505be01980f917520954004800b061a1e8c0b680af0b3e166c3c3816f1b12364c3d48d7a82df1e8c2cd859f0f0e05bc0f58b170ee208b40b98e5e81f305b412480f9048201ca133c33b245e480c1c0424185fa0c04738422b9af6396c7248d5503d60bf419d8b1e81f309240b680af001a002400585df0bc2178c2ea80fd0dc64e3c15981d301f20d1c72440f98b3603e417e87ab1cd503e63d180f9182a032c268416f9cd639243d48e7a82db02bc2f085d507c61edc19b40f9886a3f4455e40af80660034004800b01920e9431c85e30c5617543ac816f0ace02bc184844b07c6383c0e9816d06022ea415a80f91b22339c6c282c50e16099c1c640f98bc2178c20a822b1a1238e472880f91bf508ae2cd8541183a2afc2d384670366345a0b6c5d50bc6074c0b7859b1b1a343c7418e3f1d32395c01c85a703665ab45598819056a2abc6ff40af819218ac3ac863902de159c019800d0b3605b415c8e0f05c602bc7388d7f1cee399c35680410a82243c1158be51126059c1208e4884d30cd41344241874a583c26187d7088102be0b682b90eb205bc01980af058a07ac1ea859b162e13742928b10815f383c17182b90092032431587590c7205bc2b38033001a08ac0f58d911b1a36146b686ad008200f44878911115e203426f85050482292406b8143015e34fa0b6c0c90c561d6431c816f0ace00cc006816d05fa0b4c6738d091a1e07ac2a0822a85a70bf43ac816f006604e416982c503d6) (ReplayFast.packedGroup 6 0x2ef25b0cb3f1776076c10d84d1099e11b423f848700e64cec93795be967f5b9459f462b81564acc0728b21173e076c5e78a8d17c231c423b8b61191a18ac66b4be1a5662e7c0ed8b61191a4fd466a861119ae171ca16862b189e11e46148bdd06e22fd25eec7010492597a5e7c0ab01ca2c8410d8b61191a26f466b8c4f0f7a164c65b821117b92d86b72941e9677086c4424b2f89425a42592c19f03a92bd60bd86729417086ca71493588fe5062265c0112e3d0b3e06786590a564e8c60c40ab815607be1678b60815702ac2658af4831b10bc0c640ab81ca2c840f780ab0946259454680cf2d3e23bc47a8825102e24d45dd94a128822eb249acb3f25b64a3407b95f5177902ae0f7860101ca2c8432c893517422eec0ed8a09164a02ac5d64a09a882121c33b4935965e07be0728b2103de128c66b87d719aa259454680cf126a32340ca944118e2059423b841f03da20c44128c03036a32dc03a807b0dfe2fd4161958b26f124d69468cb7286e180c03e8bce83df03945908659173e076c5f08a8d043e033c9fa8cd519ae07bc6468be50c5631c423c8b3a83df282c5048e2b03de26f449a4be1973e2f846468be518e2510466b84a10f7a313c2ba873d17b92f96a11849719ad2f865cf81db01ca2c8424f944118e2132423b847f00e61c9c9c48bdc88cb18fc320846497bb16346654b3ba9c601ca072c53d01ca2cec5b092b3173e076c9fa8cd519ae5b9464684970f7a196c99d8575107620bc5988c4f0e7a16246654b3b8a7a039459d8b6115ea2f745cf8933191a28540c3916d18e12f7666b888518e2508c49a84970c2e323259dcb3b0a7a03942c78cb697af1ecc3cc878e967714f40728af50c062d8459d8b9f09460864546807d19ae1f5c66a84c9179f11b423e847f18e201cc0b280cd03da0db41bb8831189e2fd44128c112736323259dc1f916752f2e252932c978f19b44c391c52e292f0eb1c82c48abf027c2af4bbf843e13425dec7d919712e863ec8ba097771f646474bad8fb231d2072c0e5059d2db6091808b095e12045b695d3277d2ea639596d096db120439a80e92ab12d8eb80841281cb0394b214b458b0e022a072cb2101ca2cfcb7292b30c9e1f646478ba1032e2d149598ba103b612845989691105a2a3409693f70b1233325a2cc512be604b447586630b1e32e2598c4a128325a44236847f151a07cc066807281cb0394167c7d916c50396b2184cb01ca127c5a282cf138a470a167c1870fb22cc44998219151a4b6c0d4849f096a193c1f9879d082e31d40b2847716da3144608834f06ba2fe421783ef206e406481e81df0e1e0b3a5b6d43708fe0db46164b4b8e6a1d6a5a2c0e509962cbe24f9441165d2cfe3ec8b30965f1f645d08c7503b624fc57cc82f11da4cfa265c7d915f103962658b2081bf037c07244cbac861f645978a1509962cee2c8821e965f2be46478b6318ea4e74a504b23a5264a2a265d643165e132c3ec818716452ce606681ec965f2cbcb214b318fc63362597c7d9110a2c9657c8c8f17422d8c63a860103b63002591caf9191e2d8c8b68c7481571e5c24b80ab2ca52c8666187d919812c6e1ac920487932c6c1e44b1f818a477a58dd1d910852c5e0be86729627114c22880c50c890f26a4f92cd2ac257aa037c06f0bbe19141e496ee96234fb478e4b0b851a43da1c8c04f2d010d1e1c8834715352bde3d98042955b1f6c5b34aab955a10b420d8aaa955b2f1c20f8aac937726ec8084ae395ce1f645724ad9ac8632b256ad03721960ed48a147df8fbe2fea567c70100851fa6af38bd68fbf1fa43ef8bfc95972b2c17b82f91f452b2e86f82fd1eb92b165608abf05f648da560c3a9075a53023c3c7871e412afe7a7830121852ade55b94ba957b086c9dd4abba96a52ca558d0e9156252ea55bc86f075619f2559d1b507520eb443a4ab1875a21ba0d2c29706660692557c14d20ad069690b81a49553004400d80f2953b017c367946e952f05242684a59a2620cec7e74a57806e3cea522d2270709289e7759131144705848764a199d563e840b08f64942f0ad436c95ca940b25f41b149fd829a13424f1c07307970f2ca2a82e705fe42e248cc91900e5274e4e982fd05fe3e4a4e9cf8d0602458a4e7c75b12420af24e0c355099126de4598072933f064483488d1099204b4b3c43c78ca20f1a4bec74f01162fb249acc4f0932335a0f7d45b03b620ec417971d03de059463848399072063a498c9311f460ba4899493185fa0b9c7be491f923e384c17e8d28923f0ba41738d2e9233246448f82e926b9247e48c912f05fa3de248cc2ff06020bac7b848fba85e23ecab2486180460054079467d8cfa0b944304911866643b2484c3c520c523f679e807291f701240a848f3803a00440c548f1853602f445948e3a17a0bec8a34111a77e044245bc04d009e40ca45ac25724f219ca14dc29b116a0a6c83d48b585ca417a459c9d320be0be47a348ab884e53a244fc0491c1e512c3d9489d82d6059457c489b9136406489383b92225226e44d90270756447244dc3c5075a405a44cc3ad10ff3df4180913c90fb0ba41758f3290f75594956487996f64a9243bc79d25d6105a437d37f10dd21d67ae82e9217521be85782eb219d218633e82eb2019207e40f88611a45219617d94f32ada41c2431c2fb1f12))) (q (ReplayFast.packedGroup 6 0x10b66668ccb19ae1f9c3ed847103b631e457e8bfd02ca10b432d93130102187266bc609180d333666587e709121f6c63c942315f9332e3f38c9e9983300445d83748c2b1e0c30a43758fce043c6008471193e1e0c9c986090cb61f6c1ba4c9f8fb62e9263ac17d13a11856975861498030414600432184aa0c82618d29d2725300625a8bc58fb6332a588c3510ea12666b4991a2821f1f6c08748cf978e022c304879d033a12b4209839d082e166c33685f125b607945e384f109da292c04b93b48c2b1e0c30a46c5a9da1eda087c471021d185660f817f18464944a7687b286f3498c0d3c59b207e19748df96da821f041408787e706f22a4c30a88cf034e327a2afc7832725069e07b819d1526284450981a70c1212d45e384ed19a21b1465e855f2b4d233e30a862b193e2a4a30aca93096a089c30a8c9f17f2048c2f7928b0a7a165230ac61515251b1629580cf26de2324467882f102e07b44cc813a86f31f9c1bc44ed82ee05f49df4379834e166c0f2866d14262844663903f0cba13a41bc93c52b4e2a4a1bcc1a7152612d41138615193e284c5088cc70cba182425a84af17f204649b084ed293e12ec1bc837b21362c4482c4615aa3e327a274c79b252646fc9b5427789d217020d3c4b51995043e3ed8591020a12d466587e703ca18242cd866d142628442388981034e06744208215183608340878bc52b0233020d3c6c51872331c2388a11142612d461e81a718e631e430482770ede185430ec5931979185638081650c062b1c4108823118e1864392875b0e7216349a08cd084ef1c0463c96310f6232f43c986031802187430a84fb04ed069e3048113095e2fe42f781a718624bac3dc83390ef23794aad4c318c121c043d887790efe2fb48d3836726221d6a362c78318621f9c9c984b517fa1b1463a4ccbac86335a661c987238a4772660c1e329de41ac0168443191f05dca994c87988e321c1318be69863067410a817f252930669a191fa89cf139c2e04c03846608d41b04b3f8caa300a37ec73500e513be045810c88671504543403387264a64207957700660b64931944686e7130c8ae41059b621f6c2198373020901e62228078820b041460c84ef0dfa1f9c2388c790eea31e4ad28b3e8dfb06843ce81db180a12ac20983890fce11c463c8bfd02d61dd497e842b2b6d09d63ac8a06820b306408291c5096a09d406c8c7284ef1634668427583421e741c984150732261c308870102f609d413b8c8f0f6e489401686fd07ca1e0416f91c0983330c43f38c1899734a4ca964c3189de184432a847119721f9c1bac1db142628446498bfd233620ec41781f306de0dd40648c551862120416883230e5a3234a964cb9987a11c432a84b524e6057c65bd683191f1844aa68223252932363cd8799125113be3f38ba488df4f84b0984ee88670dcc23787db0fce19545fe8ba515fa10cc0ed847102ce17ec97a446f8fce0dcc3ed8c8d08de30e2646cc8f174a56946464c8faa8e2e942448c8d974a59c457e4c81819e134a27cc7010b1e13e2608c97d09b250cc045492f8a82440a211c0d315090dce21185a306e64a1c2568b6286e73204211892f0fb61f9c549837318aa569c38085a30c564f149c987990f1e1b1c35f82bd03ee1d6a497c4230fb6168c6468c8f0fce197c1cc861103f23044ad38a1114260e640ce861102f652ac3088a130e0228440f293c50b8e4e4c98f85e1125d323e3f3808b073218440fc8c11196e323cad34cb7873218440fc8cb6991b32340fc87e70732184465bcc11193f0dcc62a4c8d873207e43158b6d0fce3232647c39903ca0674308870102f62a3c0574c8d8c2230441bc8c309903108c60d88410fb631ca63ac36f18a9313e3ed87e7198d0226376946d01112f166498bfd04c6315246cc7d31e69134e26981ec8d8b4bac5fc44238d8a108c3ed8bc50caa11c461c85fb187a1f9c3ce8c790eea10b446c83892639108e36287db1872065421187e728b231e2362d287187a313c3ed8c390d8a1dbc9c98c738fce3154628c36f17f930f63ed8c3c989f1f6c25a8bf925d61dbc9438c390d8a30f63f38c9298731f9c57e4c2d98620dd45fe4c2b8a9a03c2614c2d90645045608a971689fb06743368611042a4b3c27e81e12851308600d828888df31e42378ba4983b2fa420a4c1998f22e947198c9298232a4c5088a13259e2e92606c4b10826105c1ca82791dc930260cf808d03a930163ce973481b3068406c4be98be2498cb6b4bc7824618aa5e2c16b178913f60ce86110f3a2f1c94796e725a216840ad84fc88df076c2fd846f17d1300e93d85aa97f709dc15e4b638f3a06845b14bf983ca12bc9534bf78d061becb2f450d89f61432548c7e7152105ee0bd971297d3303495092fc97cb0b84009825a97c30114b5d80ec979f1a9c0304bbd8a9a156c3224bbb803a066c9b14bad898642125d0c31f2b420c8a4f1c31f13c52e7e984838e96c31b2c9ac4b3f83b64bf421291bc8dfb4a7450686fd0d3d24363868ef112192cc608185728c570674b9045038fb6335a100c4ad25c907be240961081cb14d439140ab83de039431580ab25662e82072c62b03b602ac0728b210cb22cfc5dd8b61151a2f3c5d68201177a140c5988ccd105e23b43318b9e979f2c84a1687d9177b2eec62885032e9e33342fe8b9f8b16) (q (ReplayFast.packedGroup 6 0x43748c089a3108e21ac70191091b7237466e88fe49c0739dc73c8e0323be45ea6dcca0701fa36e4b634e1785c603f470b8e199b96372486d90d70e161ab4394891310e627fc8ef90d49c2f0b8c07e803523ca213c423891310d627fc68c8e711cea477c8bc40d58a160352703c34f2b752abe3ad8aaf140d37de09f84d09b77462417d90dc9aa7241c6f58df6955f36ec7038aae90ab1b4419383531aa62154a6b4dff846a46fa557cdff00e60bec5574e1580e603f470a918902c20cd46c8885b0e12229c170874306a61f4ca6b4e1585f64374708c70b1b21381e4838deb85c63834703816f1fca43741998deb006a48048f2416f82c2214c8fe884710d2268c0b78fc69c1b462486d8161006a48fc8f24e0785c6381c86e870b0da2058419a885b23fa229c4348e0b8e7e1f6c1bf4e0785c603f401a91e5108a211c8fe886b02c2380c8bd8de32131380e25d833106fd376e6ed90a49b7736ec7018aaf955e03c2701cdbb00e60bec6ffc0f11bfb053484b4dfb85f63f8a6fbc14101e1376e17d91069b770b8c6ed8de71b763736852910722123f2c4d1920102dd36ee171890701fa02f46e6834d1b76374a6f5c137070136ee6f58dd11b7537ae7ef8fe51fba090c90089fe9b9b373486e8fc706762c226e6c2e30db20a144838dbb1b9a0044a5280fc9bcf0b8c07e96c7214a441c88489a3108e21ac4ff910120d6378e1a98141017a081c9204ddb80ea0aec38086f505c6241c07e80bd1b72374c1688dbc9ba7435c86e90c91f8e04dc01b816f00ba21b440080830366401c82b804d029a03b26dec2e31b7636f46e6c131029a37347dd4dd1826e37326ddc03522fe457c7ef86af098636ea6e6c243108e21ac35a803502de4d5c6e0c4c322c936f607e80bd0086132424f948d051136ee09b93569b731c0407e80bd069e0504036924f024a20a40214db58d8e25f26c2c0631b09364e03382b71b2536c6194826a9b531b7438e85810ea1368618c814b01e136768dc82909b33146c8ec40d5806e1a9c06a946d1aed364e022814b1d0936460b095df0e8105be09b816e9b1b47f41344d89807a0c042a084bf2396036a6c2c1450149360e05982908d831b049cc4d7f98fe310c1318bd49af71aa49ac4b918dde0f1a5c0cca1195a137464c4489891232cc24b8c7e94fb01ec6bd4a63808a55ca51dca3b14c603fc0848a7c947728ec5c88103170135ee03e8bde9af32d6c26e8b549aeb28c40688b5a9ae71a8c7a444658a625b242324d7185f2415a6b3c045273d358e2db91f48f1b0be43c646a58d4a095c02981cc9833532c60c82569abb2dbc5f44d598d0e5d1a5bdc60b26862dec2754d5582b652ba6a8d27126cd043663a810c9a9b15048be474581fe1d126a4c447089a104a6a2d65b1e812f4603e807b17a1350e2db810e9a7f10bc20f8bcc86f3166c1bc4c8182ce3202697c47f286d349e08195069a2b1e8468a4d1785f243221eac7a107a9344e84c834120e9068e0d181e1254d343e1268bf6872b0264160417582ea0e549a84d0b83ca02ba684c70f00be1b441a0826b2bbe1cfa683c2e305ca0ba482b94071e81340ea688f9c9a0326e405c88e10575108e066842299ff03c432e94b884cb16fc8ec419984ca06642014cfb8caa19645904cf782ce2cfa679d5ab149533be240892904920b5c18f47418da21d022bcc6390af133ae1808f4c84cf1e741334c178d4e45aa4fdd27913f5123626b848c8fef0c3c3fb44bd806a12f225fc541097d0e6e3df839a937304f460b43398bde0ce2188c311137133661ee956698eb182c63a46d78f3a1b5a666c68f2dc5332e06091f299830cccb6545798c5a15e22d8c6c70b611dde18a8776996f08cc9d848f98d7e23e2639c65b1a85314693283e50b752fb68df8bed2b710e5e3df8396985b498c502410b8226300c0854c1182ee553a602c2d90e452cc639e8b30980306749ea46c58e8e0b640724105820a36c2281d2c7197512363448699182111c6340807286431ccc190437589ae13645a2410fa37e064c34f410da44a069a082c10f020a04341ba87e70d8a12d41118503193e18740ed84710cb63004947815f03e220b4096848d180a1f6cad34c05980a356a600c609180e196c0ed84710fb631e457e83ef17f91b163f388bb0a050dd6086810f06ea1f9c6658ccd08e230f430e84b50cb61f6c939815f196e569a30ec7db152510b6308878302fe307c61181cd27921b12086c10f1802330430e87db021a1f9c62a8cd718a104362168c050fce1e7466e81a119c6261c3048c7917fa10ac08684ab19b2421a086c1a1090e104c66c839d29de0434675461d8c3a043c6008cc1085a30b467b87db08e231cc2f78cef19e6259a67bc7db185a31cc0878c0119824f142164cf39926057c32d9272985b1f6c6164cef8bde193c4b3815f24e630f2616c10f18023304216861d0fce11c40ed8609096a324c5098a112336196c41d9273105e057c0f98cb7019230b46778799191a56d48fc85c10efe1eb4b2a4cef9422284c168860919ba545c2e39303237e1de44be869f125256d4391862d268d33ae20b841304f60e7c41a4ce78e4658ec3169321255133660d084ab082e104c13d8cd899c7022c335940899b306841ce839f19b220d266ec6090efe58d241ac97d106933660a1810d02fa074a30ec10f1995) (ReplayFast.packedGroup 6 0x458ca81915f0062036c356880f1226010248bcca50fb2328239dc73b03662cb239dd0431e561504820470b8e0205b22d7c73b22120ccc7f2416d96d21f8ca39406b82da146c035436f8b5e3aac7848f0b1b823c14771870b0d5a1d0448b804082db05c48ec806b80ee2464035816d099213441b78a2114930d3424f8e0486df09a4b63836e944328846c782ab17a5291e5288a530fba293a1b7c2691bda0d4c2b485af1a123aac7848f0b1e0a3b8c2a08335176105b65f086ff02e24764035807712320dbc8ec82692d8e05b45a2436f86de3aac7848ef91e0a130c2a08a7a86df291c26183732a062f4c1a68a4906de29925f0c06b02e201dc48c8be10a0a146c6b582692d8e2d1409c8f651f1a0a5426187e89ad735ac2618a289ad73e348b18d8922bd291e5238a7b0556540a5f0c6bd23b21c1c36c8b4502da2f4c15584c3148d2f4e87b9503052a29220b6c1391eca3e3414a816c968b3aac7848ee31df23c1414984c30a822f4a035c70100d52cb67558f090a823c12517c4c32a0501ae0b880771232010c03584c88b5f04e47d08f9f1c223d92134cdbb1d5604d4757406b8e0647646f184c3056a0a2c35e85950ad228bc66c806b049235ac039826906da0d4c87f406ba0ca1e2c2e8806b1ad609a66dd8dc104d101ae33580c10afe0d4c5f0806b0b5e17c2517cb450f4e2cb45174de39f1a3be4a8181391455246619189189b835c3c7554993ad665c12134c99306fe21b43f982691b7704dc09c8f169327264c39d8d9182723c2a5f0c66b0af6477a5a2d18b231a1c2c786918d1b22442a596c4370f8e04e47cf45d9824608921b9c4bb06e501de03b875a8a5b1ee42ec86e280ef01dc0a5807702e20ae42928be086f702940548611243d01de3ad807702e253ac0b8804f029a05041bd96811a6e538c5d6866086f7242c15a836509a22eb4595407782e2013cad7837b01e203b417180b906ca242c512875b1a122c243818b2d168a2ecc1bf813700ee21b47f28fcb0fe614b26dcc2af052a4412684cd091b1f3b8c68cc2931df1342614a8c4b855643da5f1c207044929f65da8a7d00fa1f645f14bb5956a1f6455c4bb39dd63c2c771832906fe21b443487f323723bb2134cf0b1df23b8c1348ef295f751dc57d4b4589863be48b290f7223e1f6c6844aaf82c20cd48f8437b82e2013c55780f101da5bcc00d8023004e02e4585828b02e208c436c8de5050a13c46c784a5168a0dec3ed8a30968b28a45a282231d8d2a4609b8ec68fcb1f945484b6b95021f8c53f4b45855657ea585cb0b1e0e0aac8b04b0b855e0ab477c4aaf82e2013cad780ed003602e44858aaf16121d6c1b38de5094a05b44d14aaf82e2296615a875a94873bac78480b71d5d27fe5b58a43176e2ecc4c88bb493f30cbc29f49a39df23f6c8b184b7223d242e52c832f065a3f9242dd12d1e0e460c25b8fe090af0bec8c1417182e2281c42b885b1197232c85282932191232e14f8b0a90b7364c3ad485782e2215c76c82ab2191215e0b882a110ab0a7c77c484ba1260a841468ee287ff27fc880417187fe281c0b8853d0aae21548c490dd1b763c2c8c086af048627e44278505122623a4a7e884b1fca137c8c286e70f564592425ca0701fa212c3ad4855940e0ffc07e885505c6215c5008ed890af0b8c50380fd05f628047844855940e05c42ad854d0aae14f407e8e1902e20ffc271481d9a32242c48791fd1092090c4f39103000214b619a953689c714f45038557103a03f43ad858f1b26212c39d85090a5a1b4468c84e31216090c8fe95451fbd212e4c287011996010a40ecf091e0a471c68c417187fe03f450380bd02e23c2c022814b01d9137e4838d93230244241218333108e21ac6e0837e82e30ffc5038171029a052c763417187fe03f450380bd10aa0b8c076802f009a01140288ed91e123ae478291e50e161abc422884b109e211c472881d122623a44358d1913fe3c0c26f8ee308aa3bcc1da815302e213746bb8f070a0e378c763485580e6558c02287f19db20bec784473b866a0cec7e5471f8d9a1b44882453f8d9a1eac26192288a5b3f8c8bf9545247e090a284d1031f96090c19d884710d60dfc26190f68a0f241c6c98f051d5e090c19d884710d60dfc2618ef889c71c2c422884711ca21ac70544df8da20cd4705443589ae2d121ffcaaf140e156c2a685570a7a10d426f807307fe36ec27190d921ae03547e344e385f637ec8c180d522fd137e503855b0a9a155c29e82e31c2e461486e91810a1627e221acaaf140e156c2a685570a7a268c0398dbb07fe137c86d8fc70e1604dc19d8435214a1b440b0885b23fa229c434873f0fb60e1221acfc70676164421a44df80e6281c2ab853d006a0bec6fd917f00ba04dc35a84df220e058429f885310b20e94456880309c6020c2d181af02d2061c82144df940e01cc17d8dfd067604dc21ac07301fa28941a694d7099212ec51443ff80e636ec62580fd140e02f40a083ff1b92436c38f870b214a215470a856908690ffe0398dbb189603f450380bd006a0bec7388e731cde45fc35a871f220e058470a88530ad222b426f85070a1210d40b0885711460cd407b807306a62154a6b852d0e7612ec9b788cb093a126c0cb83ff0fe11c7ea888e0703ca1c7a4d1caaf140e156c2a685570a7a03f41718e172312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34664658041020a34646448e75052e0a4c8b080490dfe02940318f8d1fb604d468e4e759a32232c6448101052e0a4c8b080491a6e1af41c886ff0616261405480a5122218440108cb91a4a1d241b24d199196322414b829322c2012435e8e0f27ca149400280a9014a4c8c0348e4910964212644c2951a31021602f8084853b0a748354c879eca3e3414c8eaa988f311c64387d917d6098c6444e738c1218348eb4e6f833a084a14ed095053a3b1a735c6ff00ed399e32a85f503da46b42d646758cea2eda402d5171009356e6ad8c429ccb1494b5d4e638f721834054479180be3d22094c06d025101de3c880769a273bac6898f0a9cc317843dc4e5d90a23f1a72dd18510a23f82728ce511e15395e72b86cf097a3aaa5b0c6a90f460e945b0929c98931b3c25e42b1854e42fc1d59006854f0ea41e0902a854b0a9486c8ed905624322152cc49054a0a9c7834c49a2c20aa477c4c4798921f646234e5985060a04341801104b52f167d08f6506823dc256ccbc515b107260e48be89caf1b3c35486e729025432729d28d263e161c2ca4cbd8b8e0a223c8d6410fb632f225ec6a905521e4425e4e519dd621447574d699dd63c2c1a28eae9a4b35a46924d1386823b8a104c59b04110d0e689906a867b39441a19109067a44c2728d12922f60d048804349930a162cb4e434386920d0c8764e3d8b0e25dc2ca4e399c2213745e24e299c7a1322672ce130b161d425b5d18f0b16022c9494b1f96d64fe458f4c2185662f82527caa100fa2d524d1c85b0f56268a4e0c4a3043d212e0e581c50be10406118823501f901ae0a694e2808305b4020810102623084035832713a612d4676884b138224640278e3105c60e0c43491b9149e05340a58141099a290c1ad8db8949f010442589c11232013c718839129c613240a4835b1a11212e07e8e2901fa281c1a88e3880d7212c08089d3184201042c9858d0b22476403589fd123101ae6768d6b162216445279503052601aa425c10113a630840208a0719da132424f8ce5152e212a71dc77924d13086080816d0b1a01044e984d1029a053c48c8bbb962251825d0c919028224425a8c2310e9e022c3a4874d09920d5448c8de30f6630843da410180822d444e9810102da2d14676837700e62eec118874f01161d243a684c909a20d542548ba1043e1ecc9818c218df24a4a5ddc9c101f92d460808b451c820dc46764101808205b438089d3099238f49c984d1020236d42548799278a087a080c16d0e02274c2688e4d0082132471e9393168a39041b6807304960924712810112321c743a885890b16528c52791d904d237ec1598bba82031b1c24384d10e020a2c39c8d6b1842163c2c485570ab61d4452e869312224d54b3682b30512216c5d883f90a16085c5a88b0302022d4a610c0ed184238ea726c8291c874cdc10f4e41966a38fe3ec8b329c7b03f41aa849f163d38ee0278d6b01da02e44884e398292212a71ac2c109921344103958e9c6738cc146829721b138ce85282a3220936d61188db49c6334dc12b825b0f021eca714c3550999389677387b29c4329ac3ec8a669c3b425483594ff1f75386663f8c5f258632b270ac7d918d52eee5dd8fe30a823c5a39dc73b2a05287e50f8a1d8fb22872709c60d0b8d384603b84dd15b129d653a917c9c170d5c9694e07994e380e3ec8caa94eb3f7ca7f910294db29b453a92c3143537f63639292945f281c8ec89190e3a145c2ca94a30e9608c46c487b30d8e1a7c3bc8a2f00ee2b6468e84dd1bf73e6c09a8fde9bf3347430ec7e70c39378e118929d2b41269e118825b0f662c2c5d089a70fb226aa4dacad9136a01da6c7c66d2e592e8694e8ba09b1359bc6c2ca130fb637e26b5c30b284d359e9b0821299bf1abc0304b6b922e4cdc58f485790ae43623f2c7e516d524464888fcf06523f2a627ce7505d6384a5f0d23309912f4e3ec8cc8977704d41998f6492230cb44884bb19d5e0cb47754b699ce20bac00543b59f8e3f541da8fb0963f0af436e965e95232a447dd4b118e3a1b7458849179ace0b0a3f4c04923c51f7e8fb84148a2f313c48b41718fbe1fa2020c0410b221d6c0b8858902da1bc45a289d30e02163c26884c9163e24646f682690092383c9f280a90e16145c0e381cb000a2da43d680090be12da622a83ec968b5c0c5164b1f8eb605c411880410b12022c0b686bd0de2274c26484d10e0216442c7804f072234dc00280e1061647bc251821f0c222c7c3d69589177600b40cf921f24a12c7e0b8875b008216240b682310d7a022c37889d3099213443808d370616128c2c8821f0a9a4c0c94991bf0e45015e02780570acd0106020875a810b00c40424aad9f420cd47b24a538f721ecc30486c707ce1e3a497c0c11c0d1c2e03280a1038a1342020c1710082383c9f280050572012435e823113a61c2c0a794e28e1714946c28375014a02a4268806900ca072c2ca96950b0e18e490f9293103101deb208c9880d73d944979106808301ac4e9817100ee1af438582311fd624642c991d902da293cba98a210b1a04c402084c90e76014cac4968104b60014529865f030a168458f4a53a4d20b649494a4f96ae1f645ad4a21953e1f645504009801234b24e9c661101f1f9c55640db9f364604782917f1fbe0c0414a8cde80833e344e98ef922ca) (ReplayFast.packedGroup 6 0x17c1bf886d10d61fcc47b891d04d653f48c14649809e12f4488864910b51ad61ab8671009e1d6c080803501d64f6401380bd12221a8469287490e9a010c618889e8d430b0401a4671857a00d225ecf091dd60ca41bf886d10d221ac3f991b911ee290c6a380b9000e03b4135853d29f90d5e567803484db0aec01a4245a4a217bca8b418f8a1657f4b254069826e548a01ac0350d6a12fc35a818f0eb6253c01a80690202091413680490cea0d5c38e8ce501520294a8b80211bfa1eca1abc91906922442136c75b140e03f405e946b0e3a163c2c480a90ea21e6ca8b4245848a02a4b58858f0c1a51ac5a88a06831f1d5c0c74245899218445a8835501f9063e4a7803500d2389c25f86ff1cca02a42688217283219d4ac785ae81d30124ab04035831e00d40348041020a091409885930b220d5c33a826d1742441c771910501d235ac8ec8f652206142c2a08bda84db01a401a818f129e091409885930b220d5c35a97530b1a01040828bb50cea0ca419984bd23b219c402f8ba10e3a35ac3a886830d1e1b2c3cd8be514a60b8c1c3886d0fe609b41f9873b188d19c68d28eeb1ad62cb424f8c46897b281c0a0814d1f750d5e01a82450b1a022c2c88593026201a40c7894f0f46010408283270e921d341c2886d12060d5c771910501d21bb48ec850b22050d5e1938041020a0e1443687f310921e8c439891d00be460c1358671097a4764350917d06ae53ac01b8fe12a023e7225ed0d910ae543a122c6b500d200d40c7894f0f46041c4d38675048a3b8c09c81371eca3f2ca51812b2912258c265858f14f909161948331097a291c09c8a9d1ad609144298f98953b244483a881d2251291e1998329234a3bac757881d048912f6198836d01fa291c38e8245294620743a891a521aa45dc36584bc934f01a401a818f129e041c3d1874f0e921d340458a9d134e441c77181391eca378c68c49a7864e1e8c020810510e6017c09b86a106ae3f846b98fe28d431e8c48c8de3009e269c3508f4923061f1c8c34873864e3c2478386cf0d461b9c03088e91d5e21cc1ab837f05d63baa54ec0fd06ae291c77181371f95291e52381371f8e3f847f182fb1891291e7848ed91e0e337c75749ff8d46142c01b8a9c929f01a46a04853923209a4a518dec903b528c52e46d1a9460d7c52e4649a3e22472122ca91099a128c705418f8eb600d63ab803481d3441c6ed8deb214900d603486b501d201a401a8ee30da2063c03480351dc61b44122910700d243dc3e3910b19b2562487a9013075606cc52395892026336487a8153026e04e47e58f65017241f4027910301da1ab429e858f0c92168c93f46d1a212441c5038ddb214a241c0398dcd103a14f46f346b580d2389a01ac75700d200d4271ce2701d3134426481470b5e128433a4035806a03a40c7c0690082040471384d10992041c0c7891904d20d4c1038ded2a9215a42c492d506dd063e264848709a20414064804f1a6e0e4435a830b026e128c10f86150156138c0af81ed105a20bc09688ed031e505c5b944e3a4a24ed40cf819b10a600b4114c0ed02df1624045403580d2281c01a814d09a2389a01ac0691c4e281c07e80bd09a21324114803509c6253c0b744e381fa281c6a985891bd905be7e38fe505f605ba114ca0701fa02f402081051e121fc4271822901d903a60748757048b01a40b884d1028e16bc12240e98eae1b4403480e9123205c426484d113fe0d4c1038ded2a9215a42c492d506de291a4ffcdbb148d03a60748069009e34dc1858171099213444ff80b901da1624a0c8a5c93ff24441b28bb890a702e48d4891106ca27fa368c0e900d201040828ef90eae3c2c19a86d10d6a24646e0953b07f60fdc78184551de51ad669b82e306162eca122d419177100d686d803500824624483816122fe383442986b505c6211c45680f126ee091429e904302d63c72074ca0700d203a44fe817081d332247848069140e03f405e817109921d5c07480ed1ba203aa644c069140e05c4268814d191137ae01a934c991305c426884c90082041464482290eae03a650380fd017a03a407896c90b1e54d2114c02f1db21fc43579193108e21ac1bf8327066608a47574c8982e2281c07e80bd01da03ac64487571ba30b8c29e84d1099203f450389070a9a156c2c48e171bda43746e891809913281c07e80bd01d60b8c076875709c73b642718f0a81d3281c02880e91bd5146688282ad21ed0a5e14b829322c10dee3d687af0a320dea625c2e301d5206614b82951e0d01a603488191896053c8354c4b9032312c7714819991201a4149814f210912fe0a784d080d3232c25f88191dc601246fa8df1220e43dc156910500d21bfc1bd87ad1a3101a646584bf10323b8c87b82ad00d2441268cc7c7221501a635e80491bea37c429280a9014a4c8c83580691095206662584bf9196346425f8c89052e0a4c02484d11c92392c8b093e50dfe02a41bd8615038e1eb405594f1206a459c2d3915e897f34644658c891cea0a5c14991611232012438586bd1c1e4f941718005097d14867d181351fcd12fe0208105099213447c691631c92332c7ed8333026a128c1c1821f10da072c45788190a0a148425f915e9ceb346464488cb052e0a4c8b080490e1634dc35e8391000a13242688e490946087c0e585251031)) (q (ReplayFast.packedGroup 6 0xb4093854d0ab625f40f09708816b1a84042c0070e0200d2003c03f220e010408280350516021406d8919140e3d941808007220a1a8c05a90f719961eac7e58e9100c321b4435890311ee1bb4373850500c253f205ac03f006a036c1608007a20e3d941808a071bde37cc020810505160ae477190f702720e1c436886b10022024003854100c2146c88140078062035c00381df016a196c3e180830c4e06cc41b81f084d7052425e90ed016e0bac05c8e35064e0d7c29f910881b7021401f91070082041401a828b01b609ac3ad814b057a12f426480b729460d7cb4e40b7a1da0bac7e5891110ba02da135c03f006a0a2c15c80fd214a376c6658fcb120e1d5c28484de81b700d4160803f1dc6021401a82bb09a2053401a804f007e441c0208105051612f487682eb096e3f2c05c80ed0a7a241c3ab910322121ab45bf832f2411021601f91070082041401a86b5010a24645038f65057244143ad90f7098e1eac7e581351502164c2c880611945021635a803f220e0104082803506ae44140a58671010a43dc87687ab05d601cc124906b18c2089cb059013078a0eac8858cd921e90216a7585910979018629e854123b2440a01fc061007e12fc01a82c1007e0214503803509a2018402081050516051c09885910eae366439d85af01b624ac1c2886b101209ac7578aaf1fc909ae01e8cc12cce15048c44061807e00d41358085140e2464080828b04da0ae466587b30d8e01842688e4d19961324020875b0e3a0d545b584a3043e072c9e284550b8e4a4c3a889cd0b120d4c19980cf1fb63f541fb89dc86a7254c4ad894d2abe255a136c03528c209ae1358085123200d43ad835304d609b42c4808512321d6c38e803f008200d414584c906aa01844c98135019a3f8c039934b0ea24f8c3e3852084db021448c826b0eb600d41368353898e0b02136c26b0eb602145038919007e010401a828b05825424264835500c209b46fd80cf026a03347f08fe31fb601cc36787ab0d464d2c66286e718d2240445689250f8e0ec2136c30b066609b2185cfe11fc63f6c7ef87ab086509b65348a670fba29aa135c03f010a1324268891904d637b42c48085123209ac01f8a07006a1344264820706a637b42b480f70e06121c15c804123b20dbc13683350eae0104082803505161cec8c491810a820c2a1b7c75706dd09b65328a6914ce28dc32c85ff04d90c2e5438a85147a17fc327826d907219ba135c035010a281c15c80e184d2264a042c03504da0c2c15c803f09a20524264875b0da200d41458041020a09b418582b9007e03842688149010a1624045855b0eb61ecc36384bd0992040413582e3189e128c470821f017613849e2430b806a0384178c701057909b601a946101c300fc1368a9704da00d417882bd01c20c2c50040e1807e00d41368041020a0bc43ad82bd09920a2c042858505c60384135835f1c6916162c4855b0eb601cc4dc88e1122202ec5b48c4f0e32161434194190ea11616a02942d21fd0bc6022803f0082041401a828b057203f426884c9017a332c07582e30eae241c2d784a306fe087c43681c710925abc8f28fc719824372136c035058216142c8826d05e212f605e830b11c10bc601a826d009e161429e8041020a0a2c17882e3097a241c1718041020a00d41458757155e46248c091310d5a0ca4386837f124e1ca2178c0351a020bc22c2c041020a00d41458585057e53ac3248131028224441c2885b10da21a43f991b9123a290a324d4eb009e03c407682e3017219222c2c03f09a205342c248af8bfa3aca2c2c26d29d6013c07680b905e324443ab820f86ca43fa042c0f129d6529c171826a807f010401a828b05e2246450385850262164c02187a30e021d6c2c891d9007e053c0a28061010a460c7f18bcf22fd02161808e1c807f04c4082894f007e051c51a82e3070e21b448188af1002269c042820f13d645f436786a30dcd27aeb269094934f3c1c78289558d9e0b2e35386e6807f253c082803f14ea0e1c01e886d10d6200440482cb010a142c8c196691fc10b2e78382cb1d5d00fe6e0830101a6460c7f1917f066600fa4a7cf9d1f3e3aac4ff8f9a92570c04495918923fa0cd4a47473b955a485c39d492b8e763704180816123111cee75581611f4116161788a0712320404020803505160d5c3ad871d0d6a131c39d93930ede1b1c2c2858901164a4c3dc93c50c12089c030885710e704d47dd4857820a29fc50d8a8d10a7059c9d24585940e0a2c39d93930d8e1d6c48c84c70e3a0104082810100c216149498955019e27aa2c2d28b0b091f969e282268e771d6c48c84c70e720104082873b0b1e16243f28061026a3f847ed87ab1962326c5e18ca880c33e747cf8f1729a21a8c030473b940e010408295090e7637ec3b38135019e3f847ed87ab19451d9e7ce8f1729a22f3a39dca7b1502540c3d591831a9a3e7235ac3570d411616517875a85e30bc41ab814b0d410bc60208105020200d414583570eb619c402786b505c60c2c126873b04d6528c05c8063294e5a7469993ef011600b4093858f0ab615341af897d034607842c294790c8a1d9c425426b92220dfc43688690fe646e4178892b1fc63f846a386cf000e09aa178d12d05e23f3a39dc04f0082041425e8649017203b429e873b064e0cc41948a9c8e77) (q (ReplayFast.packedGroup 6 0xc2e46582b906150d0e07e8736861719d4039836d020d0ae605b810189420d8a07ec6bf2d9d02de4658e26816b244409f8342807b04fc01e406b80060a42034c7612aa1017619d83b480ab1b6436f8f130083463c48b403d80da081cac14007800e015401e8041123216345884041807a27f405a403d800e0154034891900d603f405b8007016a01542648069123209b41268101007a542c2c58b10807b001c05a805501fa02dc2648069123209b417182b302023084268881d04d20a2c0208105070e21ac404805d1d563abc7828b2d007a599a02ec041020a02dc14580fd000e0acc08080b50992015461084d1103a01a4134891904da0b8c1c3886d10021b7415c805d0512016c04182d5894606bc10f405d857213444148e4d043e06bc041805d06163c5a15cc03700623e6a136c49f124101a605a943701fa12f408080b5000e02dc26480551842134440e82b305161b740208105051200d426582e3049214f42c4855710b61d44384826d0f460ae40c78fdf00d244aa15ccf0914863c143568ef084db43fcaba9355086e216c4d1818e816f001c02a86dd016e0a0ca1b80b484d70d6c264410181fa001c15a8055016a13442648fb909ca0d6c253840d0816087c12e92512b124c0a07ec00700aa02d450380fd0eae38a41a886dd050a132c035c5891621015605a80070eb6015415a826b020201ac48c8007056a2924264406b9a6e01ac1c8426b856a1b6458d84c88203001c3ad8055020202d413584bd04d21af415a86d909a213241a68bf11c0a01c4414821f04da1c1c07d958924a109b637f899284d701543ad8007056a246469b8391000a1af411986d923de02d426884c9016e2fc47028071099620a42068407183a163c10f86110e0d02dea0c80b480ab02d450389fd01fa02d4003805509a2132405b80d7840e24ba05bc75b0db2281c07e84c904d60d3414580b701ad09ae1a6803501b7127c14440b7940e1d6c17180b681af1d6c380828b01fa281c05e89070db2036c07840558eb6001c07e96c7140e02d406b8bf11c0a01c401a84cb05c60974268879d1052087c3088055016f374405b405580aa357212ecd41024f264c1b890fe81af001c07e8d7d016b001c05a812701ae16345888919221e05346928fbb065a41d206bc12701ae09ac05a8041020a001c12e8da90086347413682b3097a09a2136cb1f140d097609380d704d602d40208105000e08cc07e89190566443c0218d891a3a4e4c54886c7044e088c01f86112a2e19b42658e612526156c0f28718824f035c05a8041020a001c1a880fd1232049c2c98591029a47640218517272636d43bc89b4824f001c06b80b506a203f4159874f01161d241ae826b0082041411980431a3a4e4c54886c7044e4a4ca8b40d7800e02d44f486dd0082041406b891906a22c44580858d024d035e00380b50dba035c1a88b11050a16242c684ca81af001c05a89e90dba03f402780d70b1a164c2c891d904da0a0c3a8868504ba010c69280770a2e22ec71c935484db02d43a4800701ae3fac135826d01f9035e07e8007016a27a436e8041020a0ae458082850996035c5d88d24857302d43a7808b0e92001c135826d8dba010c6f187b284d71d5c05a41758f5e010a05ac0070eb602d450382b502ea164c2c88d991c4e09ac28b950305562cb2135c2b50db21af43838d4f27ca053c833928f07ce03ea0f0c6bd056a096c0088053262e37920bac0071232281c15a96c700820414080812784d23472080c2b50a4a0124aa940db85c602dc6de8dd2816f364c76c85071e1502d63ad8acf000e1d6c05b8e27016a1644a75814d1b26415c1508ec6816f1d6c567875b020202d40038041020a02dc06b80db09962fc2080c6f90085036e05a8007008204143ad80b72d8e0dd405e8d930db208cc06b80f1099603b416a8de5009a1e7c34f859f1a3a2a441138223034219b428a92510e0d035e2c78e2701ae347205bd6c7097a364c3f88ed91e16215428340b5800e1d6c6c986d90082041411980fd056a013c69b86bd2d020b8c8f78b15016a04c42c9814d02821c1c713807701b62b8c0408bb1016d036e99a8611275a1fe205bc85f148502d63ad800701fa0ad402796811b261b6411980b71e1202d406d8a17240a0d6424693bf02ea068a06dc041020a3f8c09b8d1c816f1d6c07e8007056a364c36c8041020a02dc5f89205099634742c78d251c4e01dc03f8d68816f1d6c00380fd056a013cb408233016e285c03680b901da16240218d89024e1e748fb8c0c816f1d6c00380fd056a34dc171804f1b26241c020810506ce02dc68e8a91044612c46f284cb0b1e389c06bc07f00ed02de1ba83270466290c7858f0510ce46e4356891310d22dfc1c1853d1522132c07696f30446379401184f0816b088c84b4085aa261ee2030c37b01f500fe99b8f13051100d60089748800f00d41458041020a00fc88380070f4602d4042910505820af405b89191eca332c1808fcb00c23a4205bd1050d460af416084c909a243dc145826a816b001c3d1803f220e01040828035051602d448c8a071eca0c04042910500c23a441c38fcb02723b8c83584c700720ffc88440618d46018205ac0b5008a0214003803f220e37d46f88041020a040401a828b0eb6052c33884bd016e1ecca5180b900c6529c363808b2d3a) (ReplayFast.packedGroup 6 0x545c58587b920ce2d643048e3909e10426a0c809d000e132426884870eb2086410d858d029e2c2c5da8a4d0cea35046768391021219dc5f745098e2e0c343618be489e345f415190d689bf0414407409d813a052c003809d019202dc16185910b2650bc0a684d100861c949c987830ede145c03b854915b1027604e8073076a018c00384df09e20acca2987170b22141e39b80fd008513c600383b5013a01cc14581310b221d642c982c323b21b0c3fa833d92160cf414e84f10f56130c52284a689bf13440a784b500e60a2c09885910eb2164c16191d90d861cdc38b890b067a0e144368903053a129ca6887ab1291129e35386ed0dce142c3668f0a853b137c7cd409d9fd60a2c09880630466001c1718735053a0acc15b809d16b2052c0a784d1175a129c272c7350086145c646973d1c21129e7cd90d7094e45f214ec007076a018c14e831906260b0c38080431216139487f429d8e6a0b8c14581310eb20b0c186829d098613c68b28f8d1baa447a272c73505c612d426484d1069a053414e44e390da21a442491b909c6090c8c08fdf10a244aa271d0dd1cba42c214ec28b026207ac15a859323b20e1c4368869120620048dc829d1ca2131c26f86a70a1635dcb3b8fe489bf46046ea912a898f396c89644bf95b61f6456b44b1806e305a253c03b28e110de00980230f060612060c0c1131110d65d68a6c8867184c74d40a586260292205d4970c89018e03183b58eaa001a1d8cf5304863e6a1c8c21919da196c526936703b620ec41781f102ca059c4c192f101550dbe4d487d913490d7e4c9834386da43fa19ed12d05d23e72165c2bf1c4d083e30487790f61030608289ee80c7001c031871701821b0c186973b016e018c00380c1061a1b0c38b8235041e1cdc2c4808b059602dc00380630e2e030418686c3041e0d0c39b855d2c7a0a2c03989930582332c1da833c8687083c05b8063000e030418686c30e2e08d40218d8905974a4c16080490596097a19ecf650ece3e6a107c063000e030418686c30e2e2f94a0c80b70182018c003830d0d86096c024820f1c4d0b2e2968c30818302dc15e80c08573006ca1d40c1800e0b2c39a8073016e1574a7085890116163c2c88e330e62018c38b82351a82041c3d192932a2e02a413480c1037e0c9c67680cd1ea61aa415c42cb816e0af416580b71c66138a165c0070596018c18982e3016e38cc6a087a31c4e12d4083833d046a332c402837519190cf67198353067a04e45578f64867b3b647718e571e0d0b2e05b8e331a82001c031871706850ae67b287911d550a5e2bd80c481eb2fac3ec8be6816b1f8c66340a5817a4b2a034cdc905f234b2032d517231e028a031c0b7016a001c14b804900c612d403486c30462029414584d12726132498f814f01ea0b8c18c87350e5a0924a848b6b0b2a19ac03289c1278a4cdc5d58c8d0056136421a904729ea0c9c20582ca80cb582c051802100ca4cac646820881eb0a5c05a800700d2018c05b80a5272601cc44f878306de03d42aa804a81eb0f7414582cb05d203d48769131223e0ae488a42cb9f423d947c682cb1f020ae66c688fe814b0124361823104b613440a78805191a0084045858b01490a5e00380b500c601a4a308e95096a0cf4098829705c602dc15c4297a8c23a5425a80731a120a5a19ec007016a018c03494611d2a02dc107810702020e4433a408580920212031c0b5076201a4003835f067a05140318d89009208c41ff840d0866323494593c5270910ce024806307fe1ecc039944d00724f2c9c2858f0d01103602486c30462096ca898c8d0f710ffe3809556876302dc10782c11c4d0cf61b1833d1a490d7e48883651a490d5668390748573083c15c8354841f206410743539b223e8214ecfa11ee2214478b420f9b723b8a034c043096a01a4098820f016e05040a28147053a0a2c1aa829705730e1c5d9886d0fe60ae48849131230a0ca448e429d853a3502185cf2b1f36169c7d142b99baa288a14bc353070a21b43f98a1905d2289a034c043096a02d4003835f052e0a2c05b83b1009213442648993041e081c1ff82e304921cd4a84840d08160c9c185812b0cd6162c2bf93851096071c0e5806902da0ae42e080cf164205ac70a8c6688170dfc4368869120646e4205910922ca46148c087ab12a9102e2198d832256102c88f4433a25a441438794f8881b3e845e28f9b1f3a3e34205c6a70a7d0ffe021835f052e0a2c05b83b109a21324107820701ee264c243807500e60d4c205963d01ea23fc472816d019a3e847b8870f07fd102e05a80070d8601cc1a980430992121c03a87372a121c2407a88ff11ca0ffc17480d1226244b488f871f0e7e1eac3ec8cc487ff3e847b2813b1f3a1c7c39f8741102253443ec935317450f9e4c983b5819a05b207ac2cb05d244c4895912d223e1c7c35380f485973e847cd8f9d0e3e534416543b1816e0b0414b4391978a04e46894297816e350414b851886df15746d0435f800e02d418c804f27b2083a1abc04f063202e49bd4353978a0ba41a943558e763d921a9d0ed066a44c215cd013066a4112107c911041d02d605a82bd016f1d6400340b5857202dc46581eb06a602d433a435383d637dc1b2430b9be20cd473b42b983d6232c15c830b000e1cd433a8911067a25a410384cb2b05)))) (q (q (ReplayFast.packedGroup 6 0x162c2c491d921fe264c1b680b701b502b63ec8cbe813b00fc0568042807f0104031805500da1c0404e82b3007e04243068135027a245a09ac00700c6015404e939300da010408486090c1a1dbc380803f05660294145823303d61c5c62682e30e6a012c09a938526b6006428b807715b203bc1e3917d22be435c82086ef09862d841e088ed15c65a7c62f4135828a0152077c37d0a2d027607787010082018c02a806d000e0b0c11781091ce604d41da820706ae027209ac055028204d2084cc0719790276380813527261dbc031805500da010401f80ef17c602740844207a6f2018c02a806d007e349403b8edf06e6347403e8ae2826b001c03180550e020b0c11780fd01de0104145806d046604c41da8feb0b22164c0a3950b175a0a7409a82070e6e18243468c07051108be1868c4c840f384428b41358e021392084cd45175a215c51440ef8e020104031805500da134401f84c9040e02b410f40b786a604e47b88f9d1f3602dc7c640db9e0e3bac7858ef91e0a02de35389f8815b01540a384d0814b132466584d1007a07aa04ec7b30c121e0c9858e250511010602a80630466001c1a7835904e6027405282b7056607ac26480450172010c02087990aba362449480ee814b028c021961f013a0154003835700c601541ac80a3013a02946a290911a3902960318055000e08cc15a8d890f660294a268227278a17bc92840a58e5a323439a84f7278a17642ca40a380c6017402a409d80c601541a780a3013a017402140a3827a0acc0f5409d80c601541ac835d00ba045c0458131069e0a2c11980070e020b0c3d985910b2605040a3851723b2424414e84e51c2201cc3c1835480bb0d64264405580c602b40528055013a097458086df00ce2fc401f8e6280ab01540218055076a0294003805d24ba242c87f405d815a018c26482b303d6115400384d1096a015415b83b5014a027487f8993016e0b8c05183f31052103410f81c701b60cec02e8fc711223f6a06dcfe5026a3e82051c73508aa0acc15b828b00ce597c5fb868f0d961b8436f80a3013e07140e585950cd6161c31c9262816f0d7c03940a385c61cd405185050a3a10346fd86a70dd2240442383b10486138a051c0a326b64e342ca801507d219ac2c38789094618b431c85c3086501561da8375015a018c052809d000e015405b890b1a4902de0038063013a029405683b506ea015403382b7007e03f4119871709ee4a4c9c682b90f7206fc304873515b2349403b851709ba3f7c19d918080ab0acc15b8067099202dc0f580552576010205bc067056e00fc15982330e2e115427b935b07d2389406d40ad800e027405283b5015a43fc05b899281c31a0c27840ad876a018c003809d014a0384056826924ba1d64485833d0ce902b61ba8233020e388448587170a12341415286d90d6e2fc47028b71015a1e7c0388be90f5e2832070c0a5000e038492e83b5121643fc052800701c20ed404e80630e021574161831906fe347c34687151ca60a22070c09d04d2264c1da837504d2029404e80630466001c71087011216129c38b80fd09920b0c949830d0f721c8439b85d50bae15648ef40b784d2497448540a584e2010c1ad8271016e0274031800701c2019c0848e95008a4c9caa9870b04d6183c2ae80a506ce12946a08507045e5662084c06301c20d6c04e800708160422271c1351f8d10367ce81351fc1102e03386c30fd2012470495530e1655e430794e3000a50aca6c80092b3103861ad8271016e001c0708e95054a3502070c271013a03821adc27106b6010a1bfc6c306321cda1adc063016e0c9c04e8007096a102c15984c906b60d340f5855d01e207ac2ae828b05c61ccc1bf851d2a15102e13880b7013a001c4c982c304d2157418c80f086ff138c1bf4271816e027403182710816019c26393270819131e03393370c22171c143440d800e018c205806704e2027405b84c706ea10340f58717046613dc05445079cda0a8c6e544f781fa2c8a263c06706a2360499b93270fd207aa205c271016e001c263840b1d2a0a9471344c7813a001c205855d098e0c4c07844c7876a10d62508366881709c405b809d04d22c2c083433d84d23a541524271816e02740318233000e0cf4159875506ea09c42ae8041191a03c2020d3c5008109c600380630466027405b833d0eaa0dd413984c70f6603f4159826f04e207ac38b869f18624a4c2cf87630ef24f1494587b900ee2b649c685d709ee137428b854b0ab2102c7a08873086913de6fd8df8898f0acc138823309a213241ad834d06ea07ac2ae804500ca323496e43918e6603c21bece3900ed0cf61be8007013a15740788063067a0ed40038233013a0e445488375191a1f92253c2691bf10df61348391067b018c05b8327013a08cc0038be101fa1ecc98f84c905860d3419e855d063250bc39b87830e2a13dc71e433d85861ecc145826906fa01cc19e85551ed61e0c9a1437d84d20b0c07e84b505161e8c171872d0e6a092c5b593eb053a0df44368869120646e425384c6872302746fc41099afa07aa04ec007013a0e4474a80b702960a940848e2689e31a3439b4391821202740038391016e164427881eb0e2e141a278c0070d86096c0248b0b1c4d0e4608483b506ea02740318233000e1cd40218e270a2e32349458077016e) (q (ReplayFast.packedGroup 6 0x104b22453f82ce164428b867f0b2601da299c7d913e914b650a8525820a2b8a290c143044d147601e843c8a3700f494140cb820a02ac06581670953033423c81ec82170864254945f0216519221ec43d000d119629984648a33013c71845158dee3892279c987119d0dfe180837e845713cc11543bb807a495a0f0ce0f03c10a9e1dd82a681ab0abc06a45098f821b12283c03d2b0913f601e957a89e300f447c44e98c6615e2107c799041d139e3cc8e3a89cb00f494c44e3807a34aa1f6c03d07d90fc601e83f087d700f41f543e9807a0fa2242c03d090913862b186c0891b1a7424644db807a47fa181c03d0605130e01e88b0894f00f490344a5807a26ca240c03d162900ce2408032891725840c14489980620d223ec5e109d110ce3428ce6881b0684661440b930e13f21f2c03d1169064e3e0819287c7179c27043d987861dc21bfd33119d50dd63cd930086e71e6c666433d807a5462037c5e500dd0cdea288874854b3b9c9f1429d8cb6187a0d8c26112950426091808b277d036601e8828815f11e4003403d807a0364057810516cd0366057803d08fa32ca057c33701b200f423e81b1054a02bc1b987db13a6076c0848d1d02f70a748cc410988fa1f6c01e80af06e6274c0ed81b101b20a948cc883b105e5b8419e40af821211f401e81b1073203046c2861103ca067497187db1a3a0dd4057817b06ee2f521bac47d007a04240d887db0c2203046c292e31a3a0db46ad40d981b20422152cc7f020a2d1a135c83b11a60d22084c47d13a6041423e81091a3a00f4572846d03620334135876f0f060dfc56c426ba7260ddc7134109820a00f423e8ae5021231fc32d846d054a2e4c0ed8489261e09ac8db883b195a057c417972303e6328406981b0854b041401e847d15ca042463f81950cb60a943b7878307c62b640b3931b26920dd45ea42a5807a11f408281b113e627bc9c98e27054a2fe425781130bba17bc97487b107361be441a42a586d6356a084c105007a11f4572846d11764a3456c8c99054a347403e8109250e2e4a1dac0a91d990a96082928d19322b94236928717260a9419e437f82ce58b4834437580ea587a030c79324d500f63f3847d00861f64240847d169e305401e837f00c219341ba8a8318e646ac1d843758c2a32bc5a781db08da164465280d3252d03660d080d906e90dfe23e80a480c31f9c23e80430fb211f45738b4f007a029423680610ede1e0c2318cae80c311f43ec846d007a02945a78ae7090230541bf8c830c02076c326939317b2109c0309411195e057cb0b880719490dfe45d8caf08c641fc3b7848725d64a12052cb07020a2e5204bc1a1250900f63f3803d08fa12043ec846d169e02945418043182a03344fb89f5073206740f2864d076223ac476837f118e20bc622861f03da18ac5e384af2782188c0af80f7195649449b7809719390ec630a8caf0bea19ba1bfc36d1829029623e89f713ea5c54717403d8fce11f402187d908fa2b9c1bf82271266320c0ca8b4f09023054541864d08da0294657878327262f64213909d288a00f465240a59506033492980a5194a01f42c78c9c86ff1f9c23e804308fa1f644fb89f506fe32bc304878325d20ec45fc84af022617bc66e839b10690ec623e87d90f064e4c5ec8481182a0dac622437f8fb211f45739287190606545a788530ede4e4c5ec842729090df697695d126710dce64f8b92836306c41b9437581f64cdc3ce83e507b2494420a8f1309b50dce2408b2686bb1e04a09435b8b3618245f4410b8c6217740854357898a0a6a1aad2c525424b7a1a9c5990ca6237a1a4c7270cae1f4219ec591194109de30382768677181c27343198bee4aba0d8c105036106ee26e865103750c3606981ed270e3eda152c1db19ed0a769378c7284e3076c6a841f591ae236c46088370a8a188c0fa426b892e41fa134c8c30a8d06f621380811e0250940de425d8e4e4e22117d1ad1151081e3e89319272106ee27d91e6836f1e7409ec1a1082904d631287d0822313ec0884129832a107c94041118cca06543cb8ac71042231c2b688dc8213076c0c8809c81b712cc23540d790f646d205bc8cd166102962fd8167158607b2051c5fb02ce06da04ec5fb14be059c5614085971e0414581406d810206ea031cec502723cfa030cae7007e2e5202ec12d2be50156a3c8110807f06440ed865502ce4a8c962403d98a23272004c3a108d5001e031805500da001c01f803d00ba122c5f8800900c205141a481eb008604a499b858b0151018690286df00da2fc4042804280134814245806d09a2050ca6c80a50d063a540248e090fd255e4aa9870b0396001400495b080bb00f40318055007e0d3c02e809d03d6010c09e8a6304664fbc0228d33014606840309336814704f45318f132b9502760318055007e00f402e80070d86382439680492af201b411980431b12544c65c403d807a00fc71380070eb22c2a01ec06300aa134405184c9007a018c02a803f09a227a403680a317e2051c24580d714ba2c2c0f585890b1619d40838d4123b20db499b8a7d01b50106325924a807f018c02a8041007e027415980a50085027604e803f0082015402194372b2d027602a8007013a0c6405c814111c1027601f8043013a001c0318055045e0ad401f8041051613442648a5d0eaa) (ReplayFast.packedGroup 6 0x16b400388db08fe20dc08f807283ff127c5b140978162025c2c281db013a02ac3ec81ff094250644d7846d181e033494b41ff861a025c0ff80b10b0a02ac2fa8c372e9a31720ffd6e50a89025ea16803d012e1f6421e89c5093e02ac04e89c5090e26440ed85f50c9e07fc0cb8eb283ff30fc64580ff0b1607fca0a8c84812f0c3401e809d01621f6421e8403170a184404b85c717ba0dc45ba430d813a02ac2fa8355061a12fc99f88ef104a23b441788eb025a076c0b3819126ce5bd4b8e435581621614186c09d007a02c40988bbe813b0c340ed809d09f20ec4055430d813a02c42b9409d8b321f6405884f90b0a076c055864f0a8a027425f821b061a5d4c3088b2f2d2214d4236847f0b8e111441d85c3105e0f940f980c911f902762a280b10b0a027462e852b032215140ed83550ada118a04ec19103b6127c9468c65099211b404e8463010215522c2c7d9171114d64de8c5d25e630da27cc535132614d401e80ab2ea600f4b5a8007016213e42014535815614d40588573007a50643ec8a6b12ba257c7158a790bea5d322b9c7d9148114d601e94192882127c29a87d9000e5d4c05585f50f92267c570974d159914d601e80ab2ea6001c058864f0fb22a945c68167032a10f43e4931b26922dd403a9134812f127c04b452b88da13e63e4899e88071f8cb4743d7a82e46c41e343b187ae122a1b9d58901d2073219dc3c31fd90c36308821b1812549c0d089872dce1e749478023002a00ac0ad8bcb0fbe0dcc14242d1857a270c0b8424d92521424126412189f25baa058c541020a14cc058411f82d61792058c54100861504058819d0cda041430882d12cde5ca43ec8477000e12141d88a83024218ac08f84ed0b36100c03b86ff061a083c49496550efe0cea201c1050a820b440588121178e380cb3787d907622a0c08f862b01ee079433682c511d6231ca83852a82431f642a0810507622a0c692840315b214d40908e028a6b150469287d9020a0ec454180b10a6a01dc1b88e270adf5bac27c93928a6b1f642a0810507622a0c2018ad91a4a0794b37866d058a23ac4638d270a5715ec28b44038a820b442c297288763150408282d12e521f64b3780b10c9e085442081e32e2e083408a8c1b180216447138c8301ee121c7018d252c86145c20e826302d61dd4295944325de23442b788890b9e1734201411f820a15040588bc71c0618ac08f80f7095e5ca4308964316c605aca0b93a511d623b43b788c7105e4e4c97485e5050e01ccaae87390ae651a403b858f0a2d0486090854105a259bc0f285890a2e033c2cd80b1033a19b416288f5102e0dc471387012726145498f84e70efe46fc34f87470a6a5a5432280f70b6e5c4409d41218b1601da08dc611033a19b496d879d095a3044090811b082e00b41ad817d2e250b462a080b1033a193c082803d2cde16bc00396430fb20ec41cc843d0f9223b4377944302be49442e2862b1a160b445b694a72bad171601e87d90b8a10f42a09287016218442ea85c717b917560828c4506e22f622e2c1050162150468e86111fd64b8a2d7c61500851436b928d9f0a1915fe0bf84c2881b05fc3c18c23183e47641f8440b846e08c41f541e3833a08540f1866d081a47142054541a56602c2245c7d914e50f463f187d919290ed6008801d09150c363cd932e816302c41da830d07a2193c2a043d1820a02c4571430d8afe02c4065c227126502c6186864f0196059423b800708fe01cc1e880b10afe0c343ec80cb08ee001c23f807302ca0794300866d132625744af8a79158e4b0c41180ab105e07b42bd8a88816315fc18687d9019611dc003847f00e6059432780b113260f462f28305905e23b499c40b1a5b606a4251830d0cda4cb41c483050b36182405886d6860b11dc0b2864f015616bc9c8877507ae236c46a8625110e24dc3e8830507a1032e3ec84a303ca0c342bf83b50cda193c2a28a7313b6276426784c908da11fc03980cd267e23b441788bf03e6032c311857b1f6e31aa2e1d3930e02597c363825f113e0044b2c424d849a1a7a166c70d1de20b32186d6b50baa18242e1848d0afe287c1da84bf0946079433687d908ee25bc003847f00e615ec577830d15e6048c9b9833909ce171c244430d8c12434c29588bd118a22fc460830d118e20dc476893902be0a7416295f90c4a2bac2e283490dfe15bc3b7820f01ee4ba419d84888163128c33681a90f3a4a34a7b80b08bab15fc50f83b5097e128c055816b0bb217542f2c4731671176641888d50eea510a2eac9af00e5170e2bf8a1f076a12fc3ec8477159a001c23f836d00e516be23b80ab113a1dd47334599815616160b58775274910462cd84108af7182427385c7034d15062bd86010fb215022bfc105076a259457186011302193c3ec85410af7209447793388af311cc003456d884e15563b78547a726260a2a2c7e3290d15060828c63158e320a29fc797092a5c6a296d5810506166c1b9451d88ee2b6a1daca150a3a14b40218105044e2b8c68e83b50a2e5a7c06788ed0dde14fc83496430f064e4c7a58e2709964c9c03d8ece8a7f00f43e48006876b04145718d1d044e1cd429f96430f064e4c2dd8bd1076914fe0b3803d000e1f249d2452d8a5a2854021452d8a5a2854082853f2c861e0c45d93931c4e164428b859300ee))) (q (ReplayFast.packedGroup 6 0x119e2b9835b153e0d6c23f846689c7139c055435b88fe30bc2b9827f06b61c0428a8a8f06461f642718097064a139c4ce8928864711fc02e84d10e0205343ad814f0b1a2eec19144e380ba34bc13f851508fe5064380965f27261b1c54784d10ae6263c28380ab09ce24a434f814d185109fe49a8d2f0ae6138c02e827f15ae30d45e08c5b18f21ef4780888b128614fc2aac58d18d909fe2b984e304fe2ad458c8bb7179a518c2948b7284ff11fc2b984e30b5209fc54f898b13122d1c2d680070aaa4b0c3e580ab0c12139c2e38929050643f22e2cb0716aa0644040926689c724d427180b10ae60c942c284e308fe09fa271c05d12ca34bc2b984e28b5b10bc20e8a988b5324d4697857306b605b402e89652d7214d487f96b728c613e22b9d68d00b90d6e0b6847f06b50f1e3b78775078d157e11895a32065147632e84ea87630ec44e144ef822e13ba283cb4915424b0c5a044ff95fa324c7008bfc877b1bdcb1242a7a0520a9c1de83a72005109607f8b76859f2d040588c78849b0b3c126440d945602c454244058c1647e4a4f956109d50e5e57e854115410e4e7898282867b28c404b8a92863f139c638431da8ae31dc3ba8cd483971a3c37b879b25c1049e37b962a82432f5c3dc40b7811e2c9202ecd2f00ba049c23f80b704921c0429484d1285a4684b2f821f0396171a05bc12100ba11fc05b8127081a001c3de847718b627544eb87010a5213445c3821f0aea4f1439c8c8d0eb5048602e80b7024e025c2af80b70162017423f812709a224d49c9821f02421f6400384770baa319461b955f18b90b3e2e28a37092a1472126ca791482124c535405d8a5234bc126803d177e049c1268249007a02dc1cb848709420e4c02e8c9119b62e8c62987972b66343c3de93e9032e32ec2ba8007107620f43e486ef11160b3c0bf83e907120cd420242cf815615cc19e405d824e02dc126839707261284124803d0ada343c02e817f0a0e0fa43be8455063e0c7439287350fae132c5498a13059e3fa4ac189290e9651ac27f91a880bb17d402e4393874a00ca167cba5198e0b3c668405d81560e4c3eb85f918aa16b402e88d0872f2714126435d8cb605ac3ba9686849b02dc23f839708fe0d6c05b40d983b6109205bc127016e00f4124816d0e0227149c984d106ba468415e87830ef6019c055824d0a860364721424d89a24e4c3b78701057a15b43ad87350e5a2dac126898b12523c4c2e7424da82e23b437785a90fb235e205bc529024e05b428a8701151e4e4c23f89af1a5e24d426884872cbe087c9e281210f32172c5a38b05131628b45b38b3316a60934a068b5d016e20fa2e5c7d91462263c5838b55049a172c5af461387e2056c1f541279a5e049a1e3d2690155049e2949689024e33b410f847f126a001c6a081070cea1f1423b87c913061854055809716e62f345fe8197281615d441d873d0dde2fbc2c58bdf078e16245f345ff842e150455a45fb933e1f2483f4127ad12049c2e7c21f0a5311fc61741279a5e049a1a9c7b3138e03a44e1412788fe001c49a9689042e17fc09385cf06a628fc1b88b8286a717fc23f80070ada049c49a86110b8e0a0c2e787c908ee1f143e584c9090e184c30f861501560d4c1b88c3a86a7076c33486110b8e4cec41d83530a520dc44e68c550bf615d43c0877b253a1ce48df89291809187e1b88c348c2718442e3895b1526388453b8a710bf615d494e873d0e5a142454545cf88ee24d404b87d90c2a173c1b88c36824f24d40934033880600cc2a245ff88fe50645a283711c8115562aa82631c7d17ee9818c8d052745d4149911088cf119c00345f582be0cf22f1d5911749176630883730f661ed49f293ac8bab11dc5c445cf88ee29ca2e6c263092643e22e2c4970a3916b65d28097160d16663ec8c5c8ae7057c5194425a62a109497e456d804a005c11882352afe03b439a831e8aab2cd41318b488a6b524463b452b81665a12150c2a11d820abc82e43ef8cb611dc1f7451d94c2126451c4397872e001a27cc393192110362068006872f0e5c20644e38bc6138c272c7d9160d138e51087d916922cd42718b450b222d6c020859316a9138e300940d128e51221cbc7d7072d130e0ed8c9318aa5b7c66d446788ee2b5a206c47718f10f96a398b648763123c67a439788ee31da150c2a305423b2a1c9c7d719250d6e13f8544864b11fc12980b1135e1344243821f0fb2001c28e847703220c9216cc3a3075d09fe23b800684cb1e741ad841684a700f421e803384a6025c0bf84c30c1600f42cd8005285a282c01982650a0e09240f7877d138a115418e831f0e6a132c7f4946b004e33bc37a82bd29160714a714265812e094ca16861514161f8c3ec8c57152a0dc45ff4033893e0e4c0f7803284ab05fc3058783081a05e49d785ef249105e61f8817907d9094e01e843d14124e5401e80970b360014a1687d92d6a001c3e487cb12de2b344b88ae10c121e0c9c9926b2b022ae46468263222106061ed82650b8105e61ed973680670e4c207803300425652019c4e505b20b5c1c9839700660fa41f5818102f21e1413f403389ca0b5c271803d2ba6094c12a91f700650d563008466864b164c4578c64861b414c1d5905485a70c94191825524b5027600e82d2812f02ac04b816b013a17d4327877508ee) (q (ReplayFast.packedGroup 6 0x21bc9c580f1078252ec33e84432d224aaa176c44b04650ac62db865e854f19f487483c510dd095e6df82eb1bb108ce43287f705f2218a0b9d2e71a4103ae56288e30f1a3e5c1db8f5081af00140399033255603065598aba802f035c06080170a65035e3f380c1802e0302014c2a70561009611a82312afe05ca00bc0172e4e275200bc2ed06aa095c00282310052005c0128233046e0af406b80eb0b4a060c380855e81af08c411982bd000a01cc34d8235002e1a2c11b8abb01ae0ea41fb83ad0e021e2485542ed86aa0014039837905da0dba1bcc35504ae0014039836f0d2e08d411882330d1608ec20e8d5710de46d46e28ec30e6d0d561aa849f2d420d564ef87d913c90bb61188233046e08ec20e90cb137e428a12bc257050300140398475000d095e002843d12f508a600c8235287105bea588257009e2462046c23301160a0200fc01f011a009c0e6408b8436001455e8099004e00847f482890d06589a015cc5f020a2cf2013c01900360ed2010c2c12c520aea00cd305141e3fac00c8d852cde00660028019004e03ac039802b0d2a1a24010816f091a087c34096c928821cdc12f89b68043001400c802701d6022c26c869509ae0b84010904705da161a010c695000a009c170801901d6128c1148695000a009c170802b00321a44344944104be008438085c327f24e7a010c9cd0056022c00c8691004202841428eb10b161d64a62856a85db1d54114c00500e600643448919261200f412f402b9b12001403995f708f2001c6c4800500e600ac11480190d2a009c344803d04be26f40b782e10e6e0bb2015c02b042e3614058897e8057088c114808b0cd647141aa816f00550d5600284d5007a308c1aa80972bed0d5621e898a80571a2400286950e6e01cc00c869900560e8c12f8379098a4c24afb89510cf60d544cd89e1092e284a1aac695004e0b8434487370116136426b951b0fb2280c393874f06aa3e241fe8f6886f3452c03942298032009c114431386264d120a8c4ef02a10d562c3858d125d0d2e289851f0be10d1611a8c3286770cec84f83451f810cee1a583411f850c963d08323882e110c20a431f88aa36ca177c2ef1cf90c1619d8ff285e70b9c79285a71ee90a4e77d83d284ff193c05884030a8a5ad46a0860102ca10bca084271876e4152124c2f705fe417a0f0c49f06b6133a0c0d4b10301045e7a082f71e7102b69ca80ad093e4f0c08b897302da1e7426783c7043628840f09633015507860b6928d0fb219343048c07163a10bc2e24117815a4f0c3f187d90c9a045c5d38c7b03b615c457f8305127d045e002843d012e4f0c24f87d900e619343ce928d099e1824b488c070f7227ec372811715b631944c1808106fa163463741178c12171c3ce8cdd09ce11e43ec864d022e2ed45ba89ab02ca09c49e980f7105a12240968675283a16345f941178c12171c3ce8cdd09ce5a8408b836b159a0d545c2411788f23fac2c8869f09120b7409f8117236a10bc5528aef15e6076c12e40ad8fb20014056803d087a05b4a3f898d1c5502b63ec864d015a07844b9816d144228c43ce928d149e0f1c5aa866311de58cc45c80ab0c12301c3dc8b1d0dca4524b1f41e1815a02c410f850e815b1f640028073015a05b4518879d278a0ddc58e40ad8fb24acc3f1800500e6025c21e81e1152a2e9c6398833105e230447682c5015a163c66490d30b16334a0f0c60b0b36127c0d08c272d4206bc002807307e61e74671928d266e4f142e38267082e01e40f082491aba041c1b6867484931a7c00284b5064e1d245f680f115123dcc8da849b1142229444988a7087e10ec11d8d231eb6292c2b487428287256424f954b256a500c2488643073e1bec37a8143091106f68a592590795060625382f280c30f740c0405da68621e2020ccd929364c22019c66d0c1207941bc40059a5e09fc02e82492882121c28d81bd0066001401e89350082001c3e587c50f920c7c030832313c2277c5c58bcd0bf602ac2cd878324d61824646958105250c8e13f803d000e1f243e287cb00ba146c0de8033032a0c8c213867516e615d439e858d17dd0c8e13f805d260e02ac3c1860909ce102c97491751fd624a2030c04104fe00f402e9441090e146cba98033174a324c62a84ff17fa076c21380ab00c24be218fc27f007a017428d975300662b7c5648aa315fa15d439e858d15e109260de803304fe0174294893504920c7c3de87d71746314c64885750e7a1634667431f974a324c66d85e3032e516c3ca84290c0a20f483984c31116057c5fe8401071207ba124c0330ae65ada0dec27f272a09fc02e851b00662c140b68935006609fc01e805d2ea62a7c18f8b530c062d1c0cb8b3300822c640de8b66808309fc01e805d04921342019c27f00ba146c13f9441093e1f6413f803d00ba00ccba98323012e0c943c1859127260c7c02043238fb21934019827f007a0174268975314420c7c5aa8323049309241adc701029e0b0a191cb49249633b218fc59300b901065c68aa517322dd40208b96806709fc1d2803302d909fe2948d2f08ce0d6c5c38c5b18f2125c4eb8b3d13aa09fc23f85a90a2a141c1918ad7125217ec18f4507a8ba0172271cb67174a4e0c66d446788ce0d6c13f847f0b521c0428a83231a5e2a3c003847713162d1c49492c309c5) (ReplayFast.packedGroup 6 0xb22aad37706061ff432e919685e70f741ed82f28937002c17382e51b910176421805c88e30014238443985fa0b9c7b6438b87160f4617e82e71d490e2e17e82e71ede06cc792436f85ce0bfc89c430b86de0bf417f8fa71f5a169c79942f392620bcc18582e92036169c89542f385fa0bca1bcc49b215a42ec1d690ae86df0c2c180904322fe169c8c54361801a0ddc12642ed970e31e424b8c5a8493092484b82fb20ad02d605a800500e60d5c0028073016a054c9844143815605a40b58a20816b111407880b50286054e0a684ce8287112c222803d000a01cc0a182ed05f60014039803d02860df40a9836f06c20be47c9436187ea0d821b7c2f91f490d8601e84b50716316c415888f0fc60a7c21c414393922afc1d581431eb2438c1fa837882870dbc3938c58816b1114056814301690d564c18bb502ca33b213fc7790efe1222119c16d02ca05ceb5a96b681e30014039808b007a03c4225814302e625cc5108ced046610bc4e492ab200905ce236803d000a01cc04580f1088a050c05a8173043209fc2c9865b012e18242e3814d06aa16149e9882f11da4cfc33785fd15a10d562258451088a00f4002807304660d544e4427f811609fc0b6417381160014039803d0b5203c20a1c1730896111401e808b000a01cc267814d02da11fc0a18233015a5ad44e4841f07a105ce00281728287111400280b5028605ce38081e1139d050e01e808b08fe5adc0028073011600f40b280f1089608cc2298451088a02d4267814d103e0d840b989c913620ac415281930862107c1aa818709ea050c64840f1a6124aac33e40b5816a00f4045800500e62f9c58c8ab51782034c39380f102ca3d64955900c816b00f4236808b000a01cc05a84cf043215545768ad701a61c9c11d8f59219e05241558edc8aab0014039808b016a16946338b8703b609742aa45a5847610bc36492ab139102d65ab8a9f167a1c9c217823b219d00ce3eb80b480330064019434580320d12169c01905a5046e00c811a8b3b0064b66410b8032042a2bdc0190af5015600c805489ef006427b4575803237fa2b9c0191acd15c600c8cb8821b0064086448980321222087c019021d15ae00c8bec89db006427644f98032323223ec01908f9069e00c81a681bf006406f44e380322ea2266c0192525124600c859c87c700641f1443d8032342a21ac0190f3d10b600c892886bb0064b2a433b80324afa199c019298508be00c92ce8437006491241d180324a720c0c019237d03d600c91c081e7006434f402d803200b205ac7a30fc62d9c0458afd000a10f401e8c7912ca138a046c7d70169022e04680992d16086c268803d011502362c880f30156164c04692b32ea633b401e846d000a01cc04b898301ea2f7c5b9816b06ba076c117417f888a110c55b40f383a203cc305821b000a1a9457a817f02f21e1412d40f38436001403988f11166060407941d1843600142c9860b011a0ccc33981cd03a24b649f5819b0b821afc704833b085a350219dc0051ab20e8c1868982866700146ac817f0ae2465400c860b02fe005c00295db02fa3564070821b181202340398287244a5a442508435099a16dc27c93691306350433a87b30ea60ccc172856b0922449a199c33b21520ccc7e4456b87860ea4172911c89f30014039843f130513362cd800500e6572439b8e8123e910d6222975281e7001403988f101e622ca1a6c34d05090d86984844b158a2722046c571167602320b7c3d109f10236002816f0b22023405c93690303497c339408d8aea05bc2b9800500e613341458591011a0d842b5408d800a2aa40a0808d1b0210d20b7c16f099a16920b7c4cd0516086c0028073030205ba266c5ad0aea086c2668573894215ca2d6c21b0b53111426745a5800a01cc10d8f3c8aeb086c14588850bb2184460485c7050e15d44e54587800a23f22bad7532d221114145821b110a1764002814b11f915ce00280730ad70dac87f455f95561074215842f15b90f360028736840700642f88d8f040646ba182c223060a0f341e08908879b423c1e69054861b157c4ba830c8abf3fc47f983a91fd90c161828ffe8a8b1afcb1b43b185160ec220dc41b161e10745a1441b8856106c586453f853e0aac76845358a52371472f83b71c5914a629487ef1bbd14a61d483c31c89146e01e84db1ac6588226cc2e91a45135e30887b689ab226c26c84d6863b00f418e443fa36a0cdc06083c50786465421f84d48a27573c006450f8516270cae682828a0f141c7cb83b71efd141e1d483c31f1513fe2f085e7247913be55d91b507520eac3c344d9878a0ee4a6444d785d226b21b1c6b106c513568ca83a32032409c00a83c32aca4002261c5d72a85126e248912707524472248c3c3076e444a246c0190b8e24a223fc5450a6911d669482f91b7d119e19b83d9078a1e1a21fc2e91e410dfe175843b07560dfa21dc3011ed910a61808f28880310a495643b5a55a10041d583b487130e2421d9147077245d221dc389078a0eac8ad442988020eb47d682e9227910067c482e922350f2e1d58f88876b21f48114389a09a40c41d6903a86fb2afc17c8f8886f32cdc0698c5886df0fd4180867a86ab006400b800500e605cc40f8abf07562b044d8818709ce1dfc6a1408b8a1e2cbc04540f1807a001403982ed2612))))) (q (q (q (ReplayFast.packedGroup 6 0x10b4143811311e5051678980428233164c3aa80050eb2091c2418ddd028a053c1b281190132048e8458e26823300f400b8005030e537c139842d0227139c021404b807a1d540028055064e091c241831b0226011c6ee967d023204c42c9858d028a053c32b8365289e3ce42d3804b0eb21d541238483007a005c002905b1b2e41848288dd5008603bc14584f90c12131c7df85b7248904661118f390a2e137c4e980cf1a39012e97f851f009616d411541138eb21d542d3824709060c6c00281190b264bfc089411984463b0483090511e720a84aaa4113800a1d643aa824709060c6c0988593022604648dc886909be0e0a08cc91505921c3c7ad41139da642dc85a850b00ed04265678e26818710b43df876c80b30abc31e405580aa12bc12380590eaa0d9a02cc1130246165202ac1f30c0e166c0f284af0cda091c01e801700aa18ac0ce84ed023218bc23580c3073e0e8402c40c38b4e30b42164059802e10f4a7a827680ab169c2e286070b3600140f284af0cda091c18d803d002e4a9c10081a30bda17bc06180590c5e11aca7a810904ee080c02a41098c0e060c2da80472905016630381e5095e19b400b949306764f8c379874d06ce0424911852700b107ce00281e5095e19b401e80170cbe17142d381190402068c0c380c306761a3cb1081f28187162c25780050a76030c2c985d283e7120c01e802b074640ca08cc58b0b4e17140f284af0cda091c01e80170c56067430781190a760cec347874d140a07cc931863b2c3a11aa135c4df17a909a6380839484bb05dc0164151813205420cbc365088a0da20bdc7170b5900ae01e819702f600aa0f9c03d002e091cb01842c83774d040dd88c90f8e2e420bdc197007a05ec2c281f325662b5a0f9c03d032e2cf4002817b0b0a07cc0ec825d28ca29c4066847f0c4a188c30d866d002e11b413593930ede0a74638857b18ce1c9c1348348853b059c83491ad095109ae01e8197000a09ac538425d800a00f40bd8585032e30d412e821906da29c212ec03d032e30d4002817b0b0a11fc16784a303e607649488c5b0e7e2f0465b88aa83e700f423f8197007a2cf40bd8585032e00f4002846d059e1ef40f98831106e235449e825d18ce0d243b7854702f616142518005032e00f477f82c484bb05ec2c28197007a00144b28a7104ba09ae1bb8bc084bb05ec2c281e50cda065c01e8017272615ec3b7906918e107ce0cb803d000a11b414e848a82f7065c01e8005002e11b40fc81f3167a31e40ed87bd04ba260c380851527261dbc0bd8ad714aa31c466b87790efe0bb439f856b28b609ac633417b83b6065c01e800501164cdc538817b18b5097601e8197000a097456b808b058b0ddc538425d807a065c59e8005035e064412e8c6d058a20ec4178c730b1a29c2162c03d032e2cf463c81f927ce12641768c350c2e163410f425d8322076c0cb803d000a11b425f812d27ee29c412e82c4897f065c01e800503b611b44168c73091756fc53882c58b22319a0f9c03d08fd065e01e9729007a00143ec87410b0a07cc0ed8197011612fc1628c6b15f25b82162c591032d07ce01e8972832f00f44b98599007a122c3a0858503b6193c0cb8005007a11b406681f3105a20bc09688ed27d24fdc1628c6f0b1631922ccc0ad007a16623a0c03d016225ca39fc5150b85149e30487b70b72149a2c2c03d0b0a2e1a39dc2152751064e0c984f48e6f13341044705890a1c1239ac6c304b61bf2382c0af13a5155637a959a80130874004417983224d22030c6090f0605e41f683f10e0a0182171c2e30aa90176171805c887f0b8c21f448d85c63562039c48d00e50d8e171836280430b8c010473385c630621a2c34500e506f617181bc8e5f343c039456d8ada01ca12ac2e304a916762ce807282f30b8c0bc4005800a01ca070c2e301c11cb617193968b870b8c2e1472185c64a2238fc2e329c900d617180348e170b8c704470985c63962136c2e304d9119617184648e070b8c61546fb85c6576a37bc2e32c4d1ba61718b7a8a330b8c28c46e185c64dda36fc2e319fd142628480728daf2d2c03941ef83de01ca190c32100e51b46ada80728d8b2f7403944fd89fa01ca27cc4f900e506fe17181be8d830b8caf646bb85c64da235ac2e310c11ac61718aa88d5b0b8c4e746a585c623ea350c2e3298d1a7e171875c8d3b0b8c35d469b85c6238227ac2e309e91a6617189b88d2b0b8c44f469185c6202a0b1c16300e510b621680728d170b8c93c468985c64ada33fc2e325b919ee1718c4c8cef0b8cb9f45b185c616c21e7c2e3079d13c617184f08ce70b8c92a467185c64d0a337c2e3299519a617194048ccb0b8cb644663aaba01ca32cc2e30e41195eaee80728cab519c039465185c65592325c2e32b0d0cce19980728c930b8c707464385c634da31cc2e32a2118ce1718a348c4f0b8ca18461f85c64f6230ac2e329611816171944c8c030b8c95545fb85c6484a2fcc2e324bd17d617189208bc70b8c8e445d585c647b22e7d1a700e5172e39780728497092c039425f85c6097a18dc31b00e50c5618a8072861f0c3c039425985c6096212dc2e304b5171639680728b5b0b8c39b42e185c60b822d3c73300e51216171848481bb037403940e381c601ca16bc2d700e5039e073807285a70b4c03945a585be) (ReplayFast.packedGroup 6 0x14dc08e85cf2a4a031c2c484490bda177c8cb82b1252900de0048611016e00f400b802d000a0b5c10d872f096611ac1528180806346cc04f819b245651ea004c701000a088499b800504425a0c01e80050442088c04c87010586092c928967d125a1b1c18a821d04d204c430881af0516012c00b80092456062c2d1877902121d6c1ae81f70966522c02d803700623492044c50b011100c600284b31d5a00c4041880310e2137c1c340379a4a3ab409e803701061ffc45684b116f904f67d38f1b096e3dd2084c6350c6e11ac25983bd010f35940794009807a026438082c304964944b3e86c7062a087413481310c2206bc145804b003a079c0bb878f03961d8c3b080090512150c19383590b22163438d8593149604240438d1b1a7234c406a8ce082133a3470f8d61096e3432043c087016611ec16340879c46386c0438cf880970004025803d028903e60d0841707aa3574713404b8096001457b406b8c1613ac97f92a88097000401e801700d610b43b287690dfa012c1238005058a4a2c273930308de03e4692810901de01cc8b4832b224101ce039802a81f3110c0004073885610bc571406b800a03e202acf4f075a3d72000c0010eaa04f2000c0050906012c000806b00aa169c2e2803d051605c402c8175008e019c24780730086544c93a41759db60ab476b4171851600f400b8b7117e238142cf8071086a28340d58d5c827b00f40158483048e04f41bc820700aa00140b8413d80020154241802b007a001409e90c521a20eb4875820702e3389c02181090f7216cc15f413d8096001416540c3838e089a035c06b0002120c061875920b9030e0028483048e012c02a800100d6030c0e382bb0eb2429c85b89c304ed030e00280550b4e091c01e8017030e089c110813103ca04f406185ed040a11ac0c087550eb21b8a09ec03d002e001427c80428187091c336806b0002120c18d803d000a010c2d385c5002e1cdc09e842d0ef2030a09ec6f10db63d5c85b89c31baa4392035c03d002e0014035817109f204f40ba8221035212b420c417580d61b94000824709060c6c4e183f320a2413c79c86cf065214aa0b8c6e509060014168406b8dca120c00289c300d60af40b8406b8dca001424189c30002012c123802b00d6184415e855f215e09dc851406b807a005c27c87b8800300040ba80052666010a000c0010522015437e871b02ea1aa4123831b007a090c16786cb27c61b743d186e711fe24048dc88472a1a464c7ba806b1f510b3e000803d040e05d437280550096005c21682c50ef20afc1428283266e4caa15fc055007a4f140c34243800a32d41488243109e23a40ba86a9000a010c01e80170dce1b2c21686ed0a0a1bf4002877901dd0006148803d040e015437e871b02ea1aa43728247063600041679517057d0b3e24181750dca0af4002829102e1000635488ff120247f442382432a1a464c7b38f7500021b3c6d842bf8f4600f400b86e70d9610b43bc818685230a8c0bac0550096120c01e82bf02ea0a4414582ed09b62dbc16780730c7a0a7c77e4073802e011c580868f27c6544c03942ed80560d2489f83b722890a4615f817500560a441a482ed076e45ca176c291057e05d4123831b22ae3e1c88c86b3007602cc176919286930ea41e1915685230afc0ba80550dfa091c18d802b0e360a441d48f87229e4464059824305db1d544228d9d22a90a468b78f912246090c059884523721d541489170840f005c27c8206859f005c0388067058606ac9318be90ec210b20d5c01d002216cc3c58611031105d62d385c50096120c01e8017000a1b6421681090b3e1b6401e801705160a0c1428435035628345b7817518390afe3ac8247059e0a3415f804b0906001415e8bae859f012c123800521de1d5488682cb865e349215fc329066a1d5489d427786522eba089c2bf0225015601e8055002e0b1427c86fd09060014015928b01de11bc4e98ad902d640e480583a9205d0156162803d002e09dc3bc80548593591463f42c5800a010a157c58d194d06c60d8853f13750a760158223061909de002804304ee184401e801709f24ba40614277807a005c27c800501861bf439292e9005611b4306860913a6145c56c84df00ee05ac59f8ae30c4a080a139c02b15ca4dd46564271861a00aa115d08f04e24202103c7612935080e015846d0eea194c10342018cd615f20f9c559253d012e37e804a83471d94b36404b8eb2012a0a2c5a7002e58dc3b291eb00ab1824039404b800a00f402580430b4e005c27c87b90f661824b1b404b80961d643aa8055048e120c18d803d002e00ac00280430a2e137c4e984f9028a08845718c0b02ca3fbc78f8fed1ffa3fe41518dd4828b010c3ac951682275314713404b8eb21d5402a8247007a005c002804b0446044c6ee81a30cae0d940a28273085a010c27c93c5041e061a0a2c0470142051414341a3807a005c0028755048e0154025822302263774023821b0b4e1d642418123057a0d641398119830211aa089c03d002e00143ac84830542044c0218e2709f24f141398187041e10b2089c2a10595012e2d3859325fe04c402580050eb21d5402a8327048e120c18d8119034608840a3811283470a841c0886d10d221248dc824320ee24547a14113807a005c00282470906195c1b282c3028a)) (q (ReplayFast.packedGroup 6 0x42c4c9816d0a820334b5b81651e5104ce10f803302da05bc57d8ac702ca0a4a097c0a100c603e42d88763007a19c408e86c70c0a068c33b8013037e11ac2628042823b0f3c050806301f216c43b184db091a1d84084c7010f72175c0f940f9879e18bc24284c50ab213c4188865f08d6335c2ea40638cee012400883cf00c6030e2ac803d09e2121424680e128c258844de8cd70511018e01e869d014218142428677009216c424685910ec61a3c363867103460f3c061846b0942127c03185c31325030e2d48484814319dc0248015002600f434e83cf0c0a18c405084510b6212342c880f1292e121401e86710462030c26740f18b621d841e7803d0dd24f143c540c3805613140318491143e264c8f48a8d02d23ca417490188143114401e869d255900e63ce84d6804f0b8cba2400398fe02c45a14001818640cc1d2802700721f3c0ab8003030e1824a9e8001008e2514050815f0a52005c2738375034e03c406b80fd02f5028601c80032066009c02383a507f2309499480a08073009c00090332a7a022c0e39033074a00e42d480c08007009c001903301f2071c82940f9804e000400190c72a7a40cc1d29053098a0e343b980f9043e05240608abf037e2bec20f842f02de4ad46a040f9874a40cc023953d128a0e340c384c50fda005c10c85730d224e1402a85bb0dd5037e20f816e80731b84ba287fd071a02f42dd851d09c252ea013c0031daa00e47e283a52a7a14a48198001004e015409980df1daa2afc155875905861ecca5b8a5081bf16441d2953d0a5240cc000802700063b5455d8abf05561c5c2d6875901fa0b0c6a040c381f20002013c0170186053401380df0fee1804a5d808b0775037e2ad854d0aba037ca5d815903ad030e37097450ffa0e342ab851c8073000401c88b70282187a01cc0031daa0aac00080390a5254f402a8ac50cf6114485082bb08a611140f990c1081e0fec5e480d3161900e606094bb116e157435d4001aa7a000c00090c30f8e431a001c00300aa54f40848001246e0ea41e1903300761abc002829f2a1a2134406811d01864d5c01c8105245e3f62061c1392106030c77b40398d5e0a7c01d800526ae12e4841803922990476357829f2a1a2134406803b02624d5c082922f2106051c7ec4003aa7a04240009237000a0ea41e19033074a0c3c45b8379053e000c08e8131025e3f6409f9082825f0cb423d922c823b5d548c896f3023a3f641c6819d096e082c0e38ef680070424a9e853d000248dc18783790e1a0a7c3578729059a243c001884913cd0476111908282130ea41e185292a7a031c45b82fb05ca456c88e831308a2114c91e40f9890a54f2076c0ed07860ea472340ed9bc20eb46e140558a0e0152063c2f90a0d02fe6e78e370752393a04fc30915a9016e01e80090c220684059879d00560c8c04f93d7251e016c02384132cfa12ac01b8be8813f012c0d0879d00f200f40048611016600141118087013e0554713409f8342012c03c808703a60e3c1818323013e2fa42f8815b095614ba059d58901d2074a04fc1a1064601e4025803d002e021c0e9838f06660c0c13c8be8810f05241c7405b889e110c1ce87650f3a06846a4832300f200140048611007a005c9eb928f06e65b9c03380470b6e506c3bf802d00b6021c13d80f8810f019c3b28009009600f400b80870509016e32292630a7203ca018d4f5125a5c2a004c05b04961b1c18a821d000a00c43808009009600ac01e809f180e18240c384df068e3fbc7fc8ffb1e3e1a8c05982f5059a3fdc29e920e813f00f402d86c70ba20014025800900621c043ad80c7049608743b7802b0966274c26f8d25017e2b8c3048165013e03b47f7409f8c121b1c01e80171e4e25142db83e3013d03b601e832906563fd46d7906d1e4e0fe40ab948a818f1dbc01e801712fa1de405fc02b007a137c56c8ae3068e4e9470c409f8b420054011801d000a00f400b815b030e25140ab87790efe08044be812f2d7a4d3c04c86db0be236b46cd83311a4902660c0834508d5016e0188701001200ac01e82c300b61f3c18694f50f3a026202dc70100961d6c15e8023002a016c2c9858f0b1603b4588838e8133001416182bd00ce0a2c025803d002e00ac3e7830d29ea112c221844f280610241c7906f06661674022891701da162c04f80991ade0f046d34099805602fc282834b232e02642d1865e817f36941e08d6c813f3ed48e88a3a81333d147fb83c12111016e3808031002a4e7c04c82bd0586012c3dc875b0296177436e805a81330af4161804b0f3a1e6c3ad965f06a2058a018c00900560014018819b23664a540bb84df00ee2b644e985f7255e1d7a02dc04b071e1b4403c965e806f365c6d383a91b4500c60048611016e1c0401e80170062027c04c824b006e00b410d805a8133184405b804b007a005c04c409f807a005c2c6866b0c2202dc02583150b3a0bc416194a7012a51acb7980bf00b6567428492772dce2fec158877f067500c60048611016e00f400b8031062a0ccc2ce881b0b2900c60048611016e1c04025803d002e00c401b809985860e3c04a82d7005900de0048611049600dc3ce81a127ae0acc1914037807a53d401b403180121c04025803d0da2092c9e5801702a2184405b802d006248ac0c585c90b29016e16b866b0e9e) (q (ReplayFast.packedGroup 6 0x1fb440a91f50fa6197c66d8cd717f905d635f86b70d861a1c06380df01ae00148da81eb066e00f401583c500aa10fc1e180fd073a3c843f6817480ab01542838f50818f1c5c06b80050486091c0158311089616b436186b701fa439c06386eb00aa3d42123c717000a5d2c123426186da314a123c0050e2e19cc123424b85ee3482123c4c9000a035c003824b15960efc0d5845507d5090e38b83cd048e090a125c24b05fa345a125cf8d05ee3d42123c71701fa0f32121c0df01ae1afc35b86c30d06091c2649419093e090c5fb8282848f0014015844b018e053c0bac2c302ea3502121c2bd1386350211bc20b0c26056c1d781aa83c342f46e1800081bf07842d481e10e2e00142d686c301ae037a0f0c1e109a1023600280d3011a33120f0c1e101ae161a0f0c03d000a19440f086810d4a163426784a116f10786002803d0ca20054361848d0b5a1c4c25181e51266597206bc00501ae19fc268413f956a080c5fa40d7807a50bc025802b2e8a022c30080d708960c4481940d7807a012cba2808b0c021ad4246942f0056090c06b85830746133c09f824703c255a407c90ff046e3ebc1969000848f012cba286b5091a00ac01e808b0c0250bc1218583099e04fc06b83a30d62038412380fd10ee12241424247809600f4ba2808b005650bc300816d01f205cc6a082370d91090e025848d2e8a00f40458601285e00ac0a286bf0e26164c270966d0c62090c23584c50619090e02584430cfe133a11bc04b005608ec24697450d6a00f40458601285e0f6411981452aea1c441729019204a0ea480b8443074640740f080ad0fa62ff2119c2e5204d088635f949b27ba48f4246420b87e20ecc0d5420788b2115c91e4103884a2e0c0818b9a840b1b0c029825a84031d145ce8103170907de32c91de83cf079c7d587a71f21079e3d292fa83af3dbc1738f8c8397075c17e81ca83af340c17494cf2259072e0e582e71edd072e17387ab1eed06fe38b813c835f06fc0099648835706ac0d7972918bd06be002802b015e25ca0d5c1050fce2cf20d4c4ab2ad1068e96d8521126505d602c8174831f0d5c002417b88ca00120b8c519000905a6242804a82c71714284415984da00120a8c4f100950516339804a827b199400241398afe005a09bc40b002d04ce11b876501e504be1458d5c8243179c23e411dab5a562c9e68a06822f060493680f282172464325945281e303c46eb82ff1b9103c617b82fb1ce1037e08b82fd1ae1035663a878a811302c45874063843611a202ec6f52c49010630286c7007a19dc34e80490082174406f812f2c5e1d8c031805d1d7e33a409e811c80bb018c01e812f2c5e1a4c90680c30f46010402e83cf051619dc02486710d3a00ac30287010582022429e848d01e20ed4824904b027218e452b8fb28113030c1e7870100c61e8c020828b007a19c430280892092063c825408981860f3c3808063007a04bcb17876301be1b1c2e887a3051619c434e86050112063c6c38f2f05d204f480f408980c600f4097962f0ec6037c36385d10d3a18140858d8b0279018e30283cf007a19c402080c3025e4834b17802b00ba0eac0a281b30f460a2c34e870100c61234078915322a204e40444063879e19dc024805d01861c04160803d0ce20104097920d2c5e00ac1d581450ec61a4c06f87a30516004c34e86c70a7a04dc174813308a2189c31c80d500c64d940904145828a04be061803d0ce218148f4863100c6182402086770092004c34e83cf00561c041608c070baa04bc1da414581be00f436385d1008219dc024869d241a58bc77a8cfd1d4e1d8c1748ee9027b1144031864481bf18b42d880df0a96123209bcf87031e3e12099d119031e445a08eceb705d23a7a085d02105d23cc206fc62d0d8e181401e86710346030c02086770092004c34e83cf0056037c1da40d5a2a63bd48a8915901aa3f5a06fc12f28c1030e020805d007a1a741e786770c0a33643c59575090a030c2788c7513a2037c24f957681871214009802b076a0b8433292b501e2030c24280df18ea2c5c37540f187963cca020c0410d8e0174015803d0d3a0dfc2ea83cf19b2335cb1b40418cee01241e7804128c219dc00987250c4e29641e740418cee004c39283cf025e19dc009803d2aea0b8422583cf00ba111495a878b00821a740158605090a03c406f808b18ea1bac79183ab1ec103c601580c3884205ba020c05d0cee004c01e802b04c2010422580c30f46108424295750cca103c0b7404180ba00f434e802b0d8e0dfc3b280410cee042c1e740c38cee0f3c024826128c2030c130805d0896111420780df8056037c0b940c384c2017433b844b090a111420783cf00920b0401e90650d3a022c061878b18ea1bac0b783f707f63e0a061d3c5079d017601e869d00ba1814078867700264ab406183cf023a04be15a86270eb5047607c810b8092518207cc2330055030e01e80c30c22182c3c540f1885240ea061c03d0d3a017433b8013255a112c0248605039a0f3c98b81d30bde1214262808b278a55d40b6816f13260b840668ea91efe3e3c09b83fd1e2a0d3c7b140a189d21d6a02ec0a100ba03c4031c677009200441e780f901850176302803d0ce2028434e83cf04721dbc03180f90b621d8408e878b00ba17742f9812f005611b40218a5b0266) (ReplayFast.packedGroup 6 0xe2201cc041005607842258038816f097430580b68233086c08c406fa5b612b43ce861103ca0674336859b041213cc132806f023616dc67942859dfa0a8c76b427b85d6226a13cc03d1aaa13ac91d42778c220674059426d953602c457242698056207c22582ee84cf166cb03424b811235fc058824a84bb05f412e425f844e3fca12ac04f0d7a097a126c305005508ae015803d054e009c5cf401f802e007c19941fb88362d3c5a194e9165507861c4830103f626b2076c08b030d000611581e120c60ea4076800084972d0c1318b2a848f091cab789c9157e0c041d59530848f0be417d8f9307520df20f0c3c3075a0782121d03300550906015877501550816956840105d6226421d41fb83f63e2c1d58f9683f70f141dc8f7e807301040158039040a21f417581fb1f5908160208039005621fc79281fb878a4ab201cc02b05d20c041d2913d03f6408c37b86870d3e44e49569541075a446c8ca815b0d3e014c3388f27031600e428e86eb0407022c24241fb878a4492005c00b05ca0ba46904193888a112c2288192824f184409341f9846208d44f141d78b8e03ca014c02907d206aa0e5ce55011106ce11b82d9035505d631687fa82a318442b8414587d606aa09dc01304b5037e111808981122f52041c0df152500a6014902880d3020c17e806882731c7438889e2826b0f842b540df81be04143f08a2c81bf310409a80df132504d60698a1c81bf037c0158005015e2d1206fc0d3000a0e9409a813b001a5d145a2813902ca02c420680670e4e3ccc0c386091f26107c21780df180e041a09dc135074a005c0028b450af211cc0b281390cda07943de857b151a080c9c888db106e0c040f641398fb228fa09ac139000a2d1432d84732ca6126424b81350c2e037a09cc0d303f2087a097c71d0eb5042e3338797032a223478040df8fb229da069c7d91326034c273800504aa04e4305859b145a29c42bc83e101be06843ce933704ce301c19180790d12041c097856b02030034ba28b9e81bf034c002899304aa29c45168579256628fc3058a77092e03640838733083a08ec6e390cb088a112436f91b481b30f84273800504aa04e49c987010b861dfc4be856b001a1d6a069c99301a61f64546800508f204ec01e802b256607fc51f8a7701af125c06c40d38fb228b2063c2411a5a0bfc69a408d80160ba41738d2c8107092c034402f88ea0b9426c400d805e0014006806701061f645444083800a00bc006808300cd0036080802f018e035c002808b02ea034c00681eb0d86097c02480050216001c2bc838b15a50036017800502ea034c080800d02c202340198bd2801b001406f848d020206cc0a281512c421c441ad8609001906ce00280d7018e46d4246802b005e05d40698101066e10fc3d380ad198a1e741e3417582da037c0458101018e035c00281ab050205848da835b19da10bc51041618c2a01049c94101805e031c06f80d7000a00f40f58101011605840ba800714421d640a787b30c0a0e2a0bac16d02c300f409dc0af0009040601e800500ce02bc041c7d91ae9019e2118b5701a228b202fc03d05e607aa017c00502ea00bc38885ac805f019c0ba80c701be035c002802f00be00f401584c5062e010412f848d2726005402480831ede3e5c7ca832f09aa43fc1d1836327f5020e033800502ea017c01e825f0092005406f802f00824e4c24684c5062e00ac06380d70106079c08083a3015a4fec66d8c53226e0f1446c8f2c820313544d683ab1f15020e033800502ea017c01e825f002a037c01780412726123426283170056031c06b82b506c6020c1d184d5226e43fa041c0df00be00bc002806700824e4c0ba85ad007a19c418b84c501ae02b48e7840f0b82113418e865f1a7634f48fa405fa86e001406b80c70106037c033802f03ae0a2c25a84c9000e1d640e5805f0d9a04ec1e880492a12053c3288101074a1a9c3738905112a0b54220413b800a075c25a8075027610e41d387c9126218141c58441112e23a437685050a164764080413b800a12d42ea893124c20efc48281ab112a0f6c1c5844082030b9c7ba408382763dea02fcf7705ce3e72017c0d701be031c0338005040a05d412d870b01c2185401e802f002233c4080402f800a075c008828503f604ec01782e71ec900be00281d7005e321c14c83d0805f00bc0028341161211e47958eab02c206cc02f8859154e17fc401808b2a9236ec04141fb9ef63dc47528f5f05320cd423c8b0882770b9c7d04135944a299c05680b10499019e06b80df018e05d400291b503d600f401584c501c212342d68f730e22090c0a8878f0c12019c3ac87b90f3a143c2898ced0bfe02c469f400d800a035c06380df03d613147b980e104321d640a387b906ce1e74287800c80cf07ac01e878f0c121e8c26d876f0e221c5400b84c5000a3dcc0c0802b08da46d4392828b0e02587c15e8c070f72053c03382890bce0c9c244824709de1134a7a86450046191c00281351ef60b947ad413581ee01d425a87d304d2085ca9585690e86246c47288a311ce21a424e87eb070a04ec40981fb11a604d2134c21f072e107c64980b11691091e0e394970a35090e0ba800501be035c06381eb0b5a1c4401e84c51ee6123401591b5066e015421f83c507861e9c22680ad073a34847908d231eb6)))) (q (q (ReplayFast.packedGroup 6 0x22c01381e3090a016a028c08f0055011e6ab8e26808b01c4004803d008e02640ff8027000a19bc022896300a2015c0e6409980e200f40138009008e001433780450c22171c00b87790efe03cc0c0807f013e074c0cf8098813f166c00285b70056027c16f81930dc2207a04fcb9f297621bc35083a904ad01fe271800c80e3011c02286110b8e009c004803d00e2128403f82872b96067c0e9827f11e501fe02384a100e200f40138009000a19bc02289630c22171c00b807f033e074c02887790efe281416e80f280ff011c038803d004e0024002866f008a258c015846d00fe06c467680990156025c5b98bfd01ae2f3204cc03d002e18442e3804503a60ce40c085e9004e002402380050cde00ac3bc810d0dbe026203fc4a1007a009c00480050cde258c30885c7002e01443bc877f02ee05f4244822914090146002803d0ffa1b840288b4506ee33b2028c0ab000a00ac04b8051023e03344168815025a2dcc5fe93e91799011e0238071004e002430880450b2e56242e3803d002e12140258679071e013403f8287013e52bc0cd81d5044612bc08c86f90225027e02580270012562433c838f007a005c3bc877f04ba25f405c819680ff005c47984cb0ef21dfc2b5407189561ea2023c6110b8e009c0048485008e0a0c90292db00b5011e01380090c2201142cb9589036e274c08280470056088c713896b1a4a098c1644047820a37e401581cb0006092c20e90a31dc20aa403f8e6b29cd011601e8027001203a40158047008a0014038858f2e8a0266006824680e32eac0048005007a009c074802b0c22171c00b96bb0e42091c00684e30ef202ac028837719da025c5b9831917bd0146069833c808b00f4013800901d201440238271038a00ac30885c7002e37e414e9351095e10f43d4809f008a352c25d80df13860ddc3ac86d0808f014401e8027001203a401581c3038e011c4de967d006e0dec09140518c22171c0048b01036e00f401380e90056014403886ff00ae4f6c94a8045033a0a7400284cf088a13ba02bc00900ae0394004802b000a13145d58361013d015e26f805680e3137c004803d060e0d4c02bc0df020e19d41b6800480a318442e38009160200f401381c7008e59f402886ff25160d4c2f3858b0b1e0ac458984711c4d014601e80472cfa071c0e186110b8e0024580802701d2005c04e96bb03161dfc2db818100a20dec1a98e27000a1b840c98f3c80a300dc015402780a200ac01e800500121ecc34480712066015c981879b0f32130c04580170df206041bb836b004e034c5a28e2100aa04d4544407180a24c0c3cc92eb0f66022c07d8611007a01c202bc03d00a200243d993030f324bac04580fb0c22015c038c3a3232a007400a806b87fe074a02bc03d000a1ecc344879b09861be40159033020e001401e801719da0604066802700a9014603887b300a2015c24280fb0c2200f400b802b25d21be437f89d303024f3c0358223000101ae01e801701e60d1403b818100960e3c06480e70a2e196c00c8ad900d610cc318897d09660262038c1e5033a19b43d9805100ae1214308803d002e00ac981853506ea1e6437c8071095e0262038c66d0c2200f407d80090a5a014402b802b1c4e137c001824b083a2ca2028c7b30dfe112c07d844d00ae12140258611007a0e3c03880510f765b142a885bf0ac2130c3b54071807a03ec03891d509ce4652038c4850896015c025838f00e214f407384431bf200f4242844b00ae012c1c78d550dfe1134004802b1c4e274c03b8ad900fe05ac06c89851cde093206cceb51d6e3afc75d823d06562432038c03d090a112c02b804b071e355437f861125d203ec00480d9050e352c03884cb029a073a06cc02b1c4e274c56c80ef02d64054146900a80af0024308802b007a47e402b8e2713a64ba406c8df90b26164408b87b327ca08b42e08ad901de05ac75e82952029045e07d80090c2200f4143964f003a5a0453740d9801200f409880d90446176206cc0570886002471381310c224ba407d819d26e6572c06c80e59abe349206cc443090a198c3ab87b280af18449748485043a012c02b862f279e1ecc01e80170d7a02de079875702e9015e01e80170c22137c4e992e9090a012c004802b080a2b640b587b30d7a5a0437f818100ee4f3c079816300ae145c2868e0680af14c402b40958bee00ac0b5846d0eea148a047c42b083a0b22042c105005611b40428c9718fa035c64e4019805611b40b584dd03ea16aa004d39300121844015803d278a1c0460385ef0f32259c00c800500820364b1086ad173e21bc33e869107560e8ca5d401980124f142f789670f32179c3088c070ade1c049e58127007a005c111848500961d6c0f28019099a1b1c39782bd0da2443c3154019807a005c4918163034e1652004d3c50f3200f43ce85e70bc2049c00b8019038e0254047821b27261eb407284850012304cb2f962f0d8e16dc08b80b681cb00f400284cf09421a54b2f4019a7264f149d687990bd6179c2f085ef024e184401e80170f5a582c161831712da58bc30286c70b7216dc00484cd030225dc0f2873b00321c64072859485271214004427384e6020464c4291932a265a144d60905fe0b9c89e427b89461182132c00504ca017e02f80aa84cb19744134209871a14743fe411b84f6) (q (ReplayFast.packedGroup 6 0x840068591004200fc22284cf007a192c10f81c7008e05547348d40808f0084228800d08a6166c0f9403f8896008401e864b0056061c3c5808b07ce015201dc021001a00f402086ab2c9100860108041007600fc004803d002e00ac225844508a209a412381870b36139c2db86090efe171c087403b888a00fc01d803f0012133ca9484cf029a00f401f800908a2133c02386b90ba2114c5de9744808f114c0a6875b2e8a087c31987030ab619b44d08212808b100cb5c403f805600f4225844508a2114c010878b2aea4f8c061859b007e133c123881f02be16cc2db84f50c8a0b6c0b68047018a02d4050874f0b16264c35c90650aee0a5c1b485e50e0e17c415b826f106250040ab81c1035a209402240478042030c01f803d088a133c3c5859b2aea114c225802b048e16dc40f84f502da0b6c0af80170b22163c4c980cd0bca20c44128045043e071c12e881528023502022c02b042e02c40b9818d1a824ad40b7841f032a06e4281403f817a008401e878b08a6114422284cf029a166c62597450dc227442eb8bbc80430084225802b01d60084225802b206602f4370844502a5008601e801d000a19c401d844b088a00ac267803f03c21a7c37d875b0c660084022960b0c4e0d442fa8209015a020c03381e704c1011679391a3043d0086002808b029e0e343138020807f053425e403b803a00ec01f8005089600ac3d9869f03c100fe002803d04aa1eca01dc009003a0014228844b007a005c01584c3206603ac0c3857b0fed00762428019858a000e0028002802b30f4164400389be005400c8003007a005c0f2866d0af5000e004801d044e0054136802b1266000c20f8661003a3474004801504da0064015846d0162328401d80cf011201ec986401d802a007405889d2803b002400a826d003211b45a6803b0112164c64c8081005605940228cb30c12196c00e9313036a1884410803f12f231fa01fc603196606543cb92c9055d0076004826d0c060224336803d0b1a24ccb868ca7000635fc621852d09f637a408540198012005426f89d3016200f4236802b008a00640c3834704be0224004826d0b2609ca00cc4df002a274c058803d001211b40158045068e061c12f801513a602c426f80190b26326200cc70109be00544e980b1195a1214025875b0b22163439c85170376329a00ac019008e0024236801d002900664e98105001200ac236803b007e014400f80191a3a164c03b860320f1014600485248077011c02884df00750146242804b0e021d6c39c8609180e002401582270b2616344e984df00ee02c413680030c0632cc0888ca68077182460380470006121402587010eb60a2c004826d0056107c39c84850096083c01e801708da274c0588165196627b44f887970cb61ef4028876f0efe0d7462184950faa25044a1882f1102186444581ed03e20f4c0cc803b2dd2077c0ee937080a307943368739041e182401e80170f624ba42f781a7233e4d7c650848701ee16043ea952f194d011e1499392808b04140038ae502ca10bc20f826b18fe4e4c9fc8c070ede32643048cad08c62e4c0228591019501160828ca102d2320468e850d055d00fe01f801d000d00fe0048006806b04bc48c4031827a1322013c39b01e500760398e268033137c71389d3003e2b8c0ed83ee802b137c4e9801f15b200fc5714009803200f400a97010c22002401381a101664cdc35c879d008a1d9400b805b0646113c22584850db2022c079807f173e1b7c01a8d6517e100560138009007a0064a7a80152ac2112c00e808b090a012ca7a819b125a1844018808703a50076013803d003253d40cd8015003a24b4308806b004e002401e801929ea0054ab0844b0eca005c02380052a2e1a443cd807f173d011e013803d003201141118030808b009c01e8019008e4acc22184850096184400494f5125a011413b8597013a008c2c7858b28d61b444cc4047808a06743368019004e184401e80170f3a4cdcb8086b90b361b540c0806f0645011600c8027007a078c10a8030803f137c3af401980ae01140458027001200f400c8393003e011c0288071010a09dc317863101b501460458445041a389c26f8d25059201442e694e901490216023801f0096002402b80190726011404580270ede00ac01e8071047247e413b823f080a12cc713876309be11ac0fd81d90c82159c67d808502d62b62042c02b08da07c4418888300a20f4a038c04b071d011e00f800900ae00641c9804500e2022c0138611007a005cad0830f01c603740738333008e086c2d0819b191e0dd4491865f010a1ae41d88e26810b086c0458119067612cc08a853a803f080c0224019808a022c242804500ae01c40458027001200f400b804b0cf2021407480870126026c368801f043603240738c8f13a601dc28b8ad90cb60062042c02700ae002402280852b12091404586790096164c2c886110b8e00f400480270d8e08e4713801713a6014403b8517012a2b643bc80b70791021602b80451836022c0258071007a005c23686d10192038c073833313a6086c28b819b191e05742c98ad902be134c04240718116009c0048611007a00446049561090a012c038814d0da101c601380090c2200f400b801d045e022c71380112ac20e4c25984df1a4a014416494e92e0e124c0524057808a) (ReplayFast.packedGroup 6 0x4e4c380877b006a1d6c079813d02a22dac15c85548037001401080030096006c1a194610e0205643ad401b800a0084022824f04a2000c02582310c9200d409e801b06861334032406b80d6008422a800280d7011400680050042115422b845900e201ac2a7826480c300ac0b6405f808a0f741ed80050f66018403c85e3000a008422a805e80f301141ee9392800300041444035800200d2039c00104f501c6000808c80df00040fc4029800200a2034c00100d101ae000891e80cf000409c40638002047202ec00100c5016e000849a80b300042b6405780020c7a02ac0010379014e00082d280a300040f5404b80025062024c00101e9011e0008468808b06ac000828080830004268403f8002031a01ec2e705fe449201dc02507d100e60008407005100de00089e280631ae4099402b800202ba012c0010d7e181401581eb1b6e01a438b85ad0e0a00dc018817b004a477c0104025800200dc018802525ad00c61ef8544804b0004302802b0e0a07ac38b86bf006e009409e84a10ffa536c018808b06bd00de0008605005607ac38b86bf0b5a1c142a585b700d236dc8ef84c88063054421b402f800200c2015c001009a181435f802f006e157401585ad1b661c4c15886c0806f00042cf849b046a1c5c079402f8aba0382015c6bf0e2e15742d64019829a0062010c0010991007600083af0289002e00587b28033000412440078002001a005c00100161c04321820b026e1bc437c84c3003218240c086df0002278c05e85910bf10066000800b0e02190c105823700320004380800b0c86278c37886f9017a15d407884c30416013400e83eb08be2ef42fc401d800208dc10581b303fa062200cc0fb2b8d002e000800b0df21c0413a891904b61a24029845507d9002e00084c90016005e0008a068017000437c870104b61a242f1805300c20c2c56c40039232000600080030096010401e86150ca2192ca1780190056007400693930d5605b412080ab02d6409c1748f368007005c0058002802f0b14005c00100820064015803d0016005c01c811b04aa1d6c01e80010cd21a1c3428683009e129c00c80210c3e1a44ba283a30b1206a43a84021829a110c2674017801600f40008671002e1ddc04585910c01005e00080410d3e1ecc2fd86870d16014c01e8671003200ac102815b232a5bb40c18045015a133c0b6808b0846020c3f681e727f60982005c0010082002c34f8af6801700040208039094e4e4c021400980b20a12000c00900020b12004c0030003000401d8019090a022c08040018076002400c803d0002002ca4d878b0f12525435c84850116264c14d81c705860ddc6a0400b8076006401584850116002c4378ab121d2113c1e182570455002e242803b0012000400c802b007a1cac398816d006e00bc21f8021093e00f400b8001090a00ec03f81a1064a1e84267800b07aa34540e44037890a022c00c802b007a158c348856509d602ac12094af02d608cc807400b803215740054001890a1efc349859f0d0e00ec0048019011600043188637089a111c0f484cf007e008401b81c1184e05ba01fc009005600f43508c4b01aa40ca01bd1b515760fd47b9400180761efc2cf801900021d9401b8b9f005e0cdc2a7803e806f00240b6808b005600dc31480470ac613ac13c80ab048205ac6ca4047803200ac43790e90f8e0f0c6ec4037803248f41154001807600243df859f003200ac01e846b098a063c79e8001006e088201dc03b008e00f430092390b221a4201dc485008e00ec2ae800c80770064015817f0cfa03e4242802b028600f4242801910de00ac1d594bb089a113c2678047002e1824024821f016a00ec1ad857b02aa0d52024c66d04321b7a010c019236a2e7c01584ef0042119a023c48500322e7c00687310e5600bc005802b008e13bc227844d0042153c19b94990481011e2428019173e0034398872b236a33ac015803d08da061c023817302da10c420f816f015a127c66d865b0f7a01243b7949d27ba1f44235893b03b250fa024c48500322e7c006802b005e002c060844f089a07ca022c1830a3a062a01fc51d048100ee0a484ce804300f4a4e80472c6d006600c8021090900ce57187db18710086015803d08da008438b8451001a00ec05e942f1b56154c2b285630896114c27f936500921afc26d86450cda17a401f91bb0b7a312c0af808b006602fc023807902e601140b6816f0b1e196c20f8497282232fc2fe8cda807f008401d8451017a114c2258049007a1e2c01f8050809300342a9856526ca158c01e942f254a090c01fc0ed0dc100ee01f802108a6003401e801708961114398805100aa010412c9649035e00ec02492b50156090402e84e30eda176c2f781d3005605b40b7812902e5015601f8051005605b402a8d4104760ddc3648993011605ca02ac021001a00f401f8051089600ac819878b0e62099c22984510eb2104432e82bd162258f4abe81f280a3008400687310896114c22887170e4a00f400b802b0012058427b84cd20661dbc26d804701562ba402a810900a101560558009005608ec36983770b22287a028c0ab007a11b46768355012e49f4312813e808f00f400b8046807f00840068717007a005c01f87310012061c023c4e70c12075a01fc02108a60034228803f0b36011c33681f2808f))) (q (ReplayFast.packedGroup 6 0x1d400387c90f9a009400480010f3a301c9e286090066013c02d806b00e2007a007c003005e002c00a8005007e001c3e48039004a0024000879d2516007459888c90dde003c0068c07278a1824019804f20d2016a007c003005e002c0324009800e00241f9800b002a0014001802f004a1e8c00383a5001e013c260836d06e200e400687c9092a1c04362828f0d96049c70989170122587c00e801700a24d6c03a938d0dfa07bc015805508aa14446bd90e0801f0134002802700060094003859b0c121e0c45d805b09be4e4c97480572b021f2c23c87c92222169c2e28020801700440028003005e009400385910b1a164c015801d09be01cc01c800b0f8a013c10888bb0069002e0028003005e00e401f873d0375002600781aa800b001400e8003005e009402d84df0162007c0058015001203fc94680190b1604aa005c023000b0014019800b00c20042007c47700b5002e005801f0162016a005c0050066013c005800d282e23ac0968025000600bc007805b2be6000407d876f07ae1644015400f80060194017400b804a4e4c9e2876f0bde4e940af93cb12ce002602d80b1008d00162fe8003005e0094002800d00b6137c058933f00d223b4ba686ef0002301c9c986090ede41a4027400589be009400280010102002499c88ef001606ac45d804f104a016c05880a3032201a2005c825010210bc0da816500b50026327805a800b19349254003804a00243d9801b0012000c002802500221e043bd897d0dae00ac00784cd0f06013c3b7928b005100163f3805e8007009c004801b004a004433c80050056000c00e800b001e384c010400f8d2617141ae400b801e169c01b40058cf2004436b86fd0e921d3401b800f0041000e29e8505004a0024002805d009e009c00387cb0f92137c0014005a5e20042001c53d0a0a0094008801b0caa000433c8009074a0c9c00385a30a92018c06484fd00a20c840058003000a003419f802102a21d540098033014e02040ca842700da3c3c7774027808a1f6c50840098076009437f86f10df2006c00880070cf20024118833f004e060434987490b8a058c02987230c8214e42ca8049029605341ed802d0f964234019403b804a1bc437c801b00221bf4037803b006e009c349856a8077006c33c402784621af43788020803301a4000803d00763ef2004c03700a2002400c8731072100660088051004e00640a884cd0042010c378874d002657fc00693270541009e38f80588043074426680268013014401b814b00110066010801900ce1a3402880370aba052c0a083650b8a1ac4012961f050d008601b80510d261a5c34680210b89006601b804b00ce014403b836506ce00dc00c85c480ef529c34c85ca809700dc004c7590586003400482ad0c7a0a7c76d402dadfe1844604802c8077124c025803a80e700fc0828b5c80e3059c0bc40158c3a01c2000c0010029007e000801e80e3000468e406b8002068a034c0010ebd01960008d5e80c300042d7405f800214ca02ec00101dd016e00089d280af00046bf405580022e02027c00115b100ce0008032809b0004240404b80023442023c0010445011600089ee8087000411340418002089201fc001194d00f600084b2807700046224039800232ca01ac00118fd00be0008d248057000428b402987ae0072012c0010085008e2c9801c8043138cba2401d800201da00dc0010e09006601c84070031004e280827d0dc5004600081ab000e11dc4e9400d8002389a005c5c50069001627c803509990006010802308ba116c00e801b001a127c2508011002601141188001000a00fc0148e4102da221400580250d8e197c8ef93650bce15c43dc871d0e021c240a38290805300ac00240258f06002a011c01b001a004c001401d80421284008801300d6001431f86410cb2011a00dc5910001004e000814d008100460088013000a00842508045094a003492e805b040e00ec1f540138042128402284a50002022c002805100d2005c22a81bf03ee003400980230cba06141f44019804a0072008c001000a006400b400180020014010801100ae115422b845900b600dc028923d00190046014801d004a005c026805480030004002801b0d7a096c008803d0042004c09e868d069a1c740df86430942128c09282911c420ddc33a401b807a00bc00080450096013ca20801b0e6a004c0df404f800200bc025800d0037001401a87b300361b1c09d404b800205c4017403d805e00040b88045008208c402f8073043e000c07e800d0e560542017c00500960d7a00dc02f00050006020801b000a000405d869a8003006c25e8021093e012c0028001008e17549c9835e800308c4002802100ba001c01e80010302128c00d804b009e0182000c00704a21b1c0d583bf000101860028007096a1bd41b7875b0dba1d2c17382ff21e23f4c03081a4809f013c52e85890e59018608187d90401017600d800d0aca00846d586c3285e128c0258231000a087c34d80bb06be048409386110f6a0f74024401b8042019400284a3003601c402e806100561392030c04504a208c4129872b02a205b202ec04500e201ac127825104620014030807907da0e6409393d1030207442d2805c80f30014302800708f24e4c1f24071808227040104065801a006e001802104620114128801b1326) (q (ReplayFast.packedGroup 2 0x43808065001900060008589001d000600580090002009499b879d0f72182402787b30066005400780110b16007403e8007000a1f243e5802b00aa4f842a48f111d9203442d38041287a4c72008c025001200043ce800b00064a2c00880a9266e068407d83e116021054018800f000e016c23c81628023) (ReplayFast.packedGroup 0 0x9be002c001802f004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39012 : (runProg 6 (evenMask 217) (s39012,get4 s39012 0) p39012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7189,(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R Z4632 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1383,Z5419,Z1383,Z1383⟩,⟨(R u43 Z2249 43),Z6388,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z161,Z3564,(R (R Z7343 u16 16) u92 92),Z161⟩,⟨Z983,Z4865,Z983,Z983⟩,⟨(R u93 Z1550 93),Z5669,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2505 49),Z6620,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3794,Z7531,Z309⟩,⟨(R u24 Z1111 24),(R Z5057 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u107 Z1830 107),(R Z5992 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2672 120),(R Z6846 u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z505,(R Z4156 u78 78),Z7779,Z505⟩,⟨(R (R u24 Z1224 24) u56 56),Z5225,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u104 Z2032 104),Z6200,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2987,Z6983,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7222,(R u65 Z27 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z4752 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1417,Z5485,Z1417,Z1417⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z188,Z3609,Z7400,Z188⟩,⟨(R u24 Z1001 24),(R (R Z4920 u78 78) u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u93 Z1600 93),(R Z5763 u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨Z2522,(R Z6715 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z344,Z3830,(R Z7590 u92 92),Z344⟩,⟨(R Z1144 u88 88),(R Z5089 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1879,Z6042,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6902,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4264,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1299 93),(R Z5302 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),Z7006,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7258,(R u1 Z44 1)⟩,⟨Z905,(R Z4783 u127 127),Z905,Z905⟩,⟨Z1439,Z5544,Z1439,Z1439⟩,⟨(R u109 Z2326 109),Z6520,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7436,(R u65 Z232 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4960,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u64 (R u24 Z1640 24) 64),(R Z5823 u112 112),(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨(R u113 Z2554 113),(R Z6764 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3882,(R Z7688 u92 92),(R u104 Z383 104)⟩,⟨Z1161,(R (R Z5126 u78 78) u127 127),Z1161,Z1161⟩,⟨Z1962,Z6104,Z1962,Z1962⟩,⟨(R Z2810 u56 56),(R Z6923 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z592,Z4375,Z592,Z592⟩,⟨Z1321,(R Z5347 u112 112),Z1321,Z1321⟩,⟨Z2205,Z6306,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7068,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R Z7304 u16 16),(R u1 Z100 1)⟩,⟨Z936,Z4814,Z936,Z936⟩,⟨(R u93 Z1513 93),Z5614,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2382,(R Z6564 u92 92),Z2382,Z2382⟩⟩,⟨⟨Z283,Z3724,Z7461,Z283⟩,⟨Z1091,(R Z5001 u127 127),Z1091,Z1091⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6796 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z463,(R Z4052 u78 78),(R Z7736 u92 92),Z463⟩,⟨(R Z1195 u88 88),(R (R Z5178 u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,Z6152,Z1987,Z1987⟩,⟨(R u113 Z2921 113),Z6948,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4496 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1350,Z5387,Z1350,Z1350⟩,⟨(R u107 Z2233 107),Z6344,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3274 64),Z7140,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7194,(R u1 Z9 1)⟩,⟨Z767,(R Z4674 u112 112),Z767,Z767⟩,⟨Z1400,Z5435,Z1400,Z1400⟩,⟨(R u107 Z2271 107),Z6396,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z166,Z3572,(R (R Z7355 u16 16) u92 92),Z166⟩,⟨Z988,(R Z4882 u127 127),Z988,Z988⟩,⟨Z1578,(R Z5686 u127 127),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6648,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3800,Z7536,Z320⟩,⟨Z1126,(R Z5074 u78 78),Z1126,Z1126⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨Z2681,Z6852,Z2681,Z2681⟩⟩,⟨⟨Z509,(R (R Z4170 u78 78) u112 112),Z7791,Z509⟩,⟨Z1254,(R Z5246 u127 127),Z1254,Z1254⟩,⟨(R u120 (R u104 Z2078 104) 120),Z6214,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R Z2994 u126 126),Z6988,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z7238 u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1423,(R Z5494 u112 112),Z1423,Z1423⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z192,Z3620,Z7408,Z192⟩,⟨Z1005,Z4939,Z1005,Z1005⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z6721 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z349,Z3849,Z7597,Z349⟩,⟨(R u24 Z1149 24),(R (R Z5101 u78 78) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1890,Z6052,Z1890,Z1890⟩,⟨(R Z2757 u56 56),(R Z6907 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4310 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1309,(R Z5322 u112 112),Z1309,Z1309⟩,⟨Z2176,(R Z6258 u16 16),Z2176,Z2176⟩,⟨Z3067,Z7019,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z7274,(R u65 Z64 65)⟩,⟨Z920,Z4791,Z920,Z920⟩,⟨(R u93 Z1496 93),(R Z5565 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R Z6534 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3682,(R Z7444 u92 92),Z247⟩,⟨(R Z1064 u29 29),(R Z4974 u112 112),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5836 u127 127),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6772 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z390,Z3886,(R Z7695 u92 92),Z390⟩,⟨Z1166,(R (R Z5137 u78 78) u127 127),Z1166,Z1166⟩,⟨(R Z1969 u40 40),Z6114,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2817 120),(R Z6929 u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z604,Z4392,Z604,Z604⟩,⟨Z1325,Z5355,Z1325,Z1325⟩,⟨(R u43 Z2214 43),Z6314,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7079,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R (R Z7310 u16 16) u92 92),(R u65 Z118 65)⟩,⟨Z958,Z4823,Z958,Z958⟩,⟨(R u93 Z1517 93),Z5629,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6576,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z292,Z3756,Z7484,Z292⟩,⟨(R u24 Z1098 24),(R Z5024 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1772,Z5964,Z1772,Z1772⟩,⟨(R Z2651 u56 56),Z6807,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z475,Z4088,(R Z7741 u92 92),Z475⟩,⟨(R Z1199 u88 88),(R (R Z5191 u78 78) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6160,Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z6955,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1354 u92 92),Z5394,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2237 107),(R Z6361 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3283 64),Z7147,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7205 u92 92),(R u65 Z19 65)⟩,⟨Z775,(R (R Z4706 u112 112) u127 127),Z775,Z775⟩,⟨(R Z1408 u92 92),(R Z5449 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2278 107),Z6414,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z177,Z3582,(R Z7362 u16 16),Z177⟩,⟨Z992,(R Z4895 u112 112),Z992,Z992⟩,⟨Z1582,(R Z5699 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3816,Z7562,Z332⟩,⟨Z1130,(R Z5079 u78 78),Z1130,Z1130⟩,⟨(R Z1863 u40 40),Z6016,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4189,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1279 u29 29),Z5270,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u120 (R u104 Z2091 104) 120),Z6222,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R Z2998 u126 126),(R Z6996 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7244,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4767 u78 78) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1429,(R (R Z5502 u112 112) u127 127),Z1429,Z1429⟩,⟨(R u109 Z2317 109),Z6498,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3637,Z7414,(R u1 Z199 1)⟩,⟨Z1009,Z4944,Z1009,Z1009⟩,⟨Z1615,(R Z5780 u112 112),Z1615,Z1615⟩,⟨(R u49 Z2530 49),Z6740,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3868,Z7602,Z353⟩,⟨(R u24 Z1153 24),(R Z5109 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1924 109),Z6076,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),Z6912,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z573,Z4340,Z573,Z573⟩,⟨Z1313,Z5332,Z1313,Z1313⟩,⟨Z2195,(R Z6276 u16 16),Z2195,Z2195⟩,⟨(R Z3099 u128 128),Z7044,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7294 u16 16),(R u65 Z68 65)⟩,⟨Z924,Z4796,Z924,Z924⟩,⟨(R u93 Z1500 93),(R Z5576 u127 127),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2334 45),(R Z6542 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3707,(R Z7450 u92 92),Z263⟩,⟨(R u93 Z1070 93),Z4982,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5846 u112 112) u127 127),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3988,Z7714,(R Z400 u88 88)⟩,⟨Z1187,(R Z5158 u78 78),Z1187,Z1187⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨(R Z2839 u127 127),(R Z6936 u92 92),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4440,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1332,Z5373,Z1332,Z1332⟩,⟨(R u43 Z2224 43),Z6322,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z3183 62),Z7102,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3550,(R Z7321 u16 16),(R u65 Z128 65)⟩,⟨Z968,(R Z4833 u112 112),Z968,Z968⟩,⟨(R u62 Z1535 62),(R Z5638 u112 112),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u49 Z2490 49),Z6586,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3761,Z7497,(R Z297 u78 78)⟩,⟨Z1103,(R Z5037 u112 112),Z1103,Z1103⟩,⟨Z1779,Z5972,Z1779,Z1779⟩,⟨(R u120 Z2659 120),Z6815,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z484,(R Z4120 u127 127),(R Z7760 u92 92),Z484⟩,⟨(R u24 Z1207 24),Z5202,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2020 u40 40),Z6174,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u62 Z2958 62),Z6962,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4571 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1359 u92 92),Z5400,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2241 107),Z6366,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R Z7177 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7217 u92 92),(R u65 Z23 65)⟩,⟨Z811,Z4736,Z811,Z811⟩,⟨Z1412,(R Z5476 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6422,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z184,Z3598,(R Z7367 u16 16),Z184⟩,⟨Z997,(R Z4909 u78 78),Z997,Z997⟩,⟨Z1592,(R Z5756 u112 112),Z1592,Z1592⟩,⟨(R u113 Z2518 113),Z6694,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3821,Z7583,Z340⟩,⟨Z1140,(R (R Z5083 u78 78) u112 112),Z1140,Z1140⟩,⟨Z1873,Z6024,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z6893,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4232,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1286 93),(R Z5291 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6238 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3028 107),Z7001,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z7250 u92 92),(R u1 Z40 1)⟩,⟨Z883,Z4772,Z883,Z883⟩,⟨Z1435,Z5522,Z1435,Z1435⟩,⟨(R u109 Z2322 109),Z6506,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,Z7419,(R u65 Z221 65)⟩,⟨Z1031,(R Z4951 u127 127),Z1031,Z1031⟩,⟨(R u24 Z1630 24),(R Z5806 u127 127),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2550 113),Z6755,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3877,Z7623,(R u24 Z365 24)⟩,⟨(R u24 Z1157 24),(R Z5117 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1936 109),Z6092,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2787,(R Z6917 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),(R Z4352 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1317,Z5337,Z1317,Z1317⟩,⟨Z2201,Z6294,Z2201,Z2201⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7055 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z7299 u16 16),Z87⟩,⟨Z931,Z4804,Z931,Z931⟩,⟨(R u93 Z1505 93),Z5590,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2338 45),(R Z6556 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z272,Z3713,Z7456,Z272⟩,⟨(R u93 Z1077 93),Z4988,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5861 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),Z6784,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,Z7727,(R u65 Z437 65)⟩,⟨Z1191,(R Z5169 u78 78),Z1191,Z1191⟩,⟨(R u104 Z1983 104),Z6134,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6942,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z618,(R Z4466 u127 127),Z618,Z618⟩,⟨Z1340,(R Z5381 u127 127),Z1340,Z1340⟩,⟨(R u107 Z2228 107),Z6336,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7126,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨Z149,Z3557,(R Z7327 u16 16),Z149⟩,⟨Z979,(R Z4848 u127 127),Z979,Z979⟩,⟨(R u62 Z1539 62),(R (R Z5646 u112 112) u127 127),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2496 49),Z6592,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z302,Z3767,(R Z7523 u92 92),Z302⟩,⟨(R u24 Z1107 24),(R Z5046 u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1784,Z5980,Z1784,Z1784⟩,⟨(R u120 Z2665 120),(R Z6839 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z495,(R Z4136 u78 78),Z7772,Z495⟩,⟨(R u24 Z1215 24),Z5210,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2025 104),Z6190,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2975,Z6967,Z2975,Z2975⟩⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨Z1364,(R Z5407 u127 127),Z1364,Z1364⟩,⟨(R u43 Z2245 43),Z6372,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3328,(R Z7183 u16 16),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7191,(R u1 Z4 1)⟩,⟨Z755,(R Z4648 u127 127),Z755,Z755⟩,⟨Z1385,(R Z5426 u112 112),Z1385,Z1385⟩,⟨(R u43 Z2251 43),Z6390,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z162,Z3566,(R Z7351 u16 16),Z162⟩,⟨Z984,(R Z4867 u127 127),Z984,Z984⟩,⟨Z1556,(R Z5671 u127 127),Z1556,Z1556⟩,⟨(R u113 Z2506 113),Z6638,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z310,Z3795,Z7532,Z310⟩,⟨Z1112,(R Z5064 u78 78),Z1112,Z1112⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨(R u120 Z2673 120),Z6848,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4160 u78 78),Z7787,(R Z506 u78 78)⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5230 u112 112),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2035,Z6202,Z2035,Z2035⟩,⟨Z2988,Z6984,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3433,Z7223,(R u65 Z28 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4753 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1419,(R Z5487 u127 127),Z1419,Z1419⟩,⟨(R u45 Z2310 45),Z6436,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z189,Z3610,(R Z7401 u92 92),Z189⟩,⟨(R u24 Z1002 24),(R Z4932 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u93 Z1601 93),Z5765,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2523 49),Z6716,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z346,Z3842,(R Z7592 u92 92),Z346⟩,⟨(R Z1145 u88 88),(R Z5094 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1880 104),Z6044,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2731,Z6903,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1304,(R Z5304 u112 112),Z1304,Z1304⟩,⟨Z2155,(R Z6252 u16 16),Z2155,Z2155⟩,⟨Z3052,Z7007,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z7261,(R u1 Z45 1)⟩,⟨Z906,Z4785,Z906,Z906⟩,⟨(R u93 Z1493 93),(R Z5546 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2327 109),Z6522,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,Z7440,(R u65 Z233 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4961 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u64 (R u24 Z1643 24) 64),(R Z5827 u127 127),(R u64 (R u24 Z1643 24) 64),(R u64 (R u24 Z1643 24) 64)⟩,⟨(R u113 Z2555 113),(R Z6766 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z384,Z3883,(R Z7689 u92 92),Z384⟩,⟨Z1163,(R Z5128 u78 78),Z1163,Z1163⟩,⟨(R Z1964 u40 40),(R Z6108 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2811 u56 56),(R Z6925 u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z593,Z4376,Z593,Z593⟩,⟨Z1322,Z5349,Z1322,Z1322⟩,⟨Z2206,Z6308,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3160 62) 64),Z7069,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R Z7305 u16 16),(R u65 Z115 65)⟩,⟨Z941,Z4816,Z941,Z941⟩,⟨(R u93 Z1514 93),(R Z5616 u127 127),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6570,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z285,Z3733,Z7464,Z285⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨Z2626,Z6797,Z2626,Z2626⟩⟩,⟨⟨Z466,Z4060,(R Z7737 u92 92),Z466⟩,⟨(R Z1196 u88 88),(R (R Z5182 u78 78) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1988,Z6154,Z1988,Z1988⟩,⟨(R u113 Z2924 113),(R Z6949 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4503,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1351,(R Z5389 u127 127),Z1351,Z1351⟩,⟨(R u107 Z2234 107),Z6350,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7141,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7195,(R u1 Z12 1)⟩,⟨Z772,(R Z4676 u112 112),Z772,Z772⟩,⟨Z1403,Z5437,Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z6406,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z167,Z3575,(R (R Z7357 u16 16) u92 92),Z167⟩,⟨Z989,(R Z4884 u112 112),Z989,Z989⟩,⟨Z1579,(R Z5692 u127 127),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3810,Z7537,Z328⟩,⟨Z1127,(R Z5075 u78 78),Z1127,Z1127⟩,⟨Z1853,Z6010,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4172 u78 78) u112 112),Z7792,(R Z510 u78 78)⟩,⟨(R Z1275 u29 29),(R Z5253 u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u120 (R u104 Z2081 104) 120),Z6216,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R Z2995 u126 126),Z6990,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,Z7239,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1424,Z5496,Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z193,Z3632,Z7409,Z193⟩,⟨(R u24 Z1006 24),Z4940,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u93 Z1609 93),(R Z5773 u127 127),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2527 49),Z6722,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z350,Z3854,Z7598,Z350⟩,⟨(R u24 Z1150 24),(R Z5105 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u45 Z1892 45),(R Z6064 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2763 120),Z6908,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4312 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1310,(R Z5326 u127 127),Z1310,Z1310⟩,⟨Z2177,(R Z6260 u16 16),Z2177,Z2177⟩,⟨(R u64 Z3070 64),Z7029,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z7283,(R u65 Z65 65)⟩,⟨Z921,Z4792,Z921,Z921⟩,⟨(R u93 Z1497 93),(R Z5567 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R Z6536 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z258,Z3683,(R Z7445 u92 92),Z258⟩,⟨Z1065,Z4976,Z1065,Z1065⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5838 u112 112),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2575,(R Z6774 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u104 Z392 104),Z3890,Z7703,(R u104 Z392 104)⟩,⟨Z1167,(R Z5151 u78 78),Z1167,Z1167⟩,⟨(R u104 Z1972 104),Z6116,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u120 Z2819 120),(R Z6930 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z609,(R Z4404 u112 112),Z609,Z609⟩,⟨Z1326,Z5357,Z1326,Z1326⟩,⟨(R u43 Z2216 43),Z6316,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7086,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R Z7311 u16 16),(R u65 Z125 65)⟩,⟨Z959,(R Z4825 u127 127),Z959,Z959⟩,⟨(R u93 Z1518 93),(R Z5631 u127 127),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6582,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3758,Z7486,(R Z294 u78 78)⟩,⟨(R u24 Z1099 24),(R Z5028 u127 127),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1774,(R Z5966 u16 16),Z1774,Z1774⟩,⟨Z2652,Z6809,Z2652,Z2652⟩⟩,⟨⟨Z478,Z4092,(R Z7745 u92 92),Z478⟩,⟨(R u24 Z1202 24),Z5194,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2008,Z6164,Z2008,Z2008⟩,⟨(R u113 Z2937 113),Z6956,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z688,Z4560,Z688,Z688⟩,⟨(R Z1355 u92 92),(R Z5396 u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6362 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7167,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,Z7206,(R u65 Z20 65)⟩,⟨Z776,(R (R Z4708 u112 112) u127 127),Z776,Z776⟩,⟨(R Z1409 u92 92),(R Z5453 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2294 u112 112),Z6416,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z178,Z3583,(R Z7363 u16 16),Z178⟩,⟨(R u24 Z994 24),(R (R Z4897 u112 112) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1589,(R (R Z5701 u112 112) u127 127),Z1589,Z1589⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3817,(R Z7578 u92 92),Z334⟩,⟨Z1131,(R Z5080 u78 78),Z1131,Z1131⟩,⟨Z1867,Z6018,Z1867,Z1867⟩,⟨(R u113 Z2712 113),Z6887,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4200,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1281 93),(R Z5272 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u104 Z2094 104) 120),Z6226,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2999,(R Z6997 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z7246,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4768,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,(R Z5507 u127 127),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6500,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,Z7415,(R u1 Z200 1)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨(R Z1623 u127 127),(R (R Z5782 u112 112) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2531 49),(R Z6748 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3874,Z7603,Z354⟩,⟨(R u24 Z1154 24),(R (R Z5110 u78 78) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1925 109),Z6084,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),Z6913,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z579,(R Z4349 u112 112),Z579,Z579⟩,⟨Z1314,Z5333,Z1314,Z1314⟩,⟨Z2197,(R Z6280 u16 16),Z2197,Z2197⟩,⟨(R (R Z3100 u92 92) u128 128),Z7049,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7296 u16 16),(R u65 Z69 65)⟩,⟨Z926,(R Z4798 u127 127),Z926,Z926⟩,⟨(R u93 Z1501 93),(R Z5578 u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6550 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z267,Z3708,(R Z7451 u92 92),Z267⟩,⟨Z1071,Z4983,Z1071,Z1071⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5851 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),Z6780,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,Z7723,(R u1 Z414 1)⟩,⟨Z1188,(R (R Z5160 u78 78) u112 112),Z1188,Z1188⟩,⟨Z1979,Z6128,Z1979,Z1979⟩,⟨(R u120 Z2867 120),Z6937,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z615 u92 92),Z4448,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1333,Z5374,Z1333,Z1333⟩,⟨(R u43 Z2225 43),Z6330,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),Z7103,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R (R Z7322 u16 16) u92 92),(R u65 Z130 65)⟩,⟨Z969,(R Z4837 u127 127),Z969,Z969⟩,⟨Z1536,Z5640,Z1536,Z1536⟩,⟨(R u49 Z2491 49),Z6587,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z7512 u92 92),(R Z298 u78 78)⟩,⟨Z1104,(R Z5041 u127 127),Z1104,Z1104⟩,⟨Z1780,Z5974,Z1780,Z1780⟩,⟨(R u120 Z2660 120),Z6830,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z485,(R Z4124 u78 78),(R Z7761 u92 92),Z485⟩,⟨(R u24 Z1209 24),(R Z5203 u112 112),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2021 u40 40),Z6178,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u62 Z2959 62),Z6963,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4572 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1360,(R Z5402 u127 127),Z1360,Z1360⟩,⟨Z2242,Z6367,Z2242,Z2242⟩,⟨Z3322,(R (R Z7178 u16 16) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7218,(R u65 Z24 65)⟩,⟨Z820,Z4741,Z820,Z820⟩,⟨Z1414,(R Z5480 u127 127),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6424,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z185,Z3601,(R Z7370 u16 16),Z185⟩,⟨Z998,(R Z4911 u78 78),Z998,Z998⟩,⟨(R Z1594 u29 29),Z5758,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u113 Z2519 113),Z6696,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z341,Z3822,Z7584,Z341⟩,⟨Z1141,(R Z5085 u78 78),Z1141,Z1141⟩,⟨(R u104 Z1875 104),Z6032,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2719 113),Z6894,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4236 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1287 93),(R Z5293 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3033 107),Z7002,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R Z7253 u92 92),(R u1 Z41 1)⟩,⟨Z894,Z4774,Z894,Z894⟩,⟨Z1436,(R Z5527 u112 112),Z1436,Z1436⟩,⟨(R u109 Z2323 109),Z6508,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,Z7421,(R u65 Z225 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4953,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u64 (R u24 Z1634 24) 64),(R Z5808 u112 112),(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3878,Z7624,(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1158 24),(R Z5120 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1939,Z6094,Z1939,Z1939⟩,⟨Z2801,(R Z6919 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z589,(R Z4366 u127 127),Z589,Z589⟩,⟨Z1318,(R Z5339 u127 127),Z1318,Z1318⟩,⟨Z2202,Z6296,Z2202,Z2202⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7059 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7300 u16 16),Z88⟩,⟨Z932,Z4806,Z932,Z932⟩,⟨(R u93 Z1506 93),(R Z5593 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6558 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z273,Z3715,Z7457,Z273⟩,⟨(R u93 Z1082 93),(R Z4990 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1731,(R (R Z5867 u112 112) u127 127),Z1731,Z1731⟩,⟨(R u113 Z2613 113),Z6788,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u112 112),Z7728,(R u65 Z440 65)⟩,⟨Z1192,(R (R Z5171 u78 78) u127 127),Z1192,Z1192⟩,⟨(R u104 Z1984 104),Z6136,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6943,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4468 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨(R u107 Z2229 107),Z6338,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7128 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z158,Z3559,(R Z7328 u16 16),Z158⟩,⟨Z980,Z4860,Z980,Z980⟩,⟨(R Z1540 u29 29),(R Z5651 u127 127),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u49 Z2499 49),Z6594,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z304,Z3769,(R Z7526 u92 92),Z304⟩,⟨(R u24 Z1108 24),(R Z5048 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u43 Z1789 43),Z5986,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2667 120),(R Z6840 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z499,(R Z4138 u78 78),Z7773,Z499⟩,⟨(R u24 Z1218 24),(R Z5217 u112 112),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z2026 104),(R Z6194 u92 92),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2976,Z6968,Z2976,Z2976⟩⟩,⟨⟨(R Z746 u16 16),Z4600,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1365,(R Z5409 u112 112),Z1365,Z1365⟩,⟨(R u43 Z2246 43),Z6374,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,(R Z7184 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R Z7192 u92 92),(R u1 Z5 1)⟩,⟨Z756,(R Z4656 u112 112),Z756,Z756⟩,⟨Z1386,Z5428,Z1386,Z1386⟩,⟨(R u43 Z2252 43),Z6392,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z164,Z3569,(R (R Z7353 u16 16) u92 92),Z164⟩,⟨Z985,(R Z4878 u112 112),Z985,Z985⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5679 u127 127),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2507 113),Z6640,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z315,Z3797,Z7534,Z315⟩,⟨Z1114,(R (R Z5068 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨Z2674,Z6849,Z2674,Z2674⟩⟩,⟨⟨(R Z507 u78 78),(R Z4166 u78 78),Z7788,(R Z507 u78 78)⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z5234 u127 127),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2041,Z6206,Z2041,Z2041⟩,⟨Z2992,Z6985,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,Z7224,(R u65 Z29 65)⟩,⟨(R Z828 u112 112),(R Z4754 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1420,(R Z5489 u112 112),Z1420,Z1420⟩,⟨(R u45 Z2311 45),Z6438,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z190,Z3612,Z7402,Z190⟩,⟨Z1003,(R Z4936 u127 127),Z1003,Z1003⟩,⟨Z1603,(R Z5767 u127 127),Z1603,Z1603⟩,⟨(R u49 Z2524 49),Z6718,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z347,Z3843,(R Z7593 u92 92),Z347⟩,⟨(R Z1147 u88 88),(R Z5096 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1882 104),Z6048,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2734,Z6904,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),(R Z4294 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1307,(R (R Z5306 u112 112) u127 127),Z1307,Z1307⟩,⟨Z2172,(R (R Z6254 u16 16) u92 92),Z2172,Z2172⟩,⟨(R u64 Z3063 64),Z7012,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7262,(R u65 Z62 65)⟩,⟨Z907,Z4786,Z907,Z907⟩,⟨(R u93 Z1494 93),(R Z5550 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6526,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3679,Z7441,(R u65 Z239 65)⟩,⟨Z1042,Z4963,Z1042,Z1042⟩,⟨Z1654,(R Z5829 u112 112),Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3884,(R Z7692 u92 92),(R u104 Z386 104)⟩,⟨Z1164,(R Z5132 u78 78),Z1164,Z1164⟩,⟨(R Z1965 u40 40),Z6110,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2812 u56 56),(R Z6927 u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z596,Z4384,Z596,Z596⟩,⟨Z1323,(R Z5351 u127 127),Z1323,Z1323⟩,⟨(R u43 Z2212 43),(R Z6310 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 (R u62 Z3162 62) 64),Z7071,(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R Z7307 u16 16),(R u65 Z116 65)⟩,⟨Z953,Z4818,Z953,Z953⟩,⟨(R u93 Z1515 93),(R Z5624 u127 127),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6572,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z286,Z3735,Z7480,Z286⟩,⟨(R u24 Z1096 24),(R Z5016 u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1768,Z5960,Z1768,Z1768⟩,⟨Z2628,Z6798,Z2628,Z2628⟩⟩,⟨⟨Z471,Z4064,(R Z7738 u92 92),Z471⟩,⟨(R Z1197 u88 88),(R (R Z5184 u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z6950,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4510 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1352,Z5391,Z1352,Z1352⟩,⟨(R u107 Z2235 107),Z6352,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7142,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,Z7198,(R u1 Z16 1)⟩,⟨Z773,(R Z4692 u127 127),Z773,Z773⟩,⟨Z1404,(R Z5438 u112 112),Z1404,Z1404⟩,⟨(R u107 Z2276 107),(R Z6410 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z172,Z3579,(R (R Z7358 u16 16) u92 92),Z172⟩,⟨(R u24 Z990 24),(R Z4889 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1580,(R Z5693 u112 112),Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3811,Z7558,Z329⟩,⟨Z1128,(R Z5076 u78 78),Z1128,Z1128⟩,⟨(R Z1858 u40 40),Z6012,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2688 49),Z6854,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4186 u78 78) u127 127),Z7794,(R Z511 u78 78)⟩,⟨(R Z1276 u29 29),(R Z5257 u127 127),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6218,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2996,(R Z6992 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7240,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4763 u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1425,(R Z5498 u127 127),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6494 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3633,Z7412,Z194⟩,⟨(R u24 Z1007 24),Z4942,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u93 Z1610 93),(R Z5774 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2528 49),Z6735,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z351,Z3861,Z7600,Z351⟩,⟨(R u24 Z1151 24),(R Z5106 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1904 45),Z6066,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2764 120),Z6909,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z559,Z4320,Z559,Z559⟩,⟨Z1311,Z5328,Z1311,Z1311⟩,⟨Z2178,(R Z6262 u16 16),Z2178,Z2178⟩,⟨Z3080,Z7032,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7288,(R u65 Z66 65)⟩,⟨Z922,Z4793,Z922,Z922⟩,⟨(R u93 Z1498 93),(R Z5571 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6538 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z261,Z3684,(R Z7448 u92 92),Z261⟩,⟨(R Z1067 u29 29),(R Z4978 u127 127),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5842 u127 127),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R Z6775 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3984,Z7710,(R u104 Z394 104)⟩,⟨Z1185,(R (R Z5152 u78 78) u112 112),Z1185,Z1185⟩,⟨(R u104 Z1973 104),Z6118,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2820 120),Z6933,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4420 u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1327,(R Z5358 u112 112),Z1327,Z1327⟩,⟨(R u43 Z2222 43),Z6318,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7091,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R Z7312 u16 16),(R u65 Z126 65)⟩,⟨Z960,Z4828,Z960,Z960⟩,⟨Z1519,(R Z5633 u112 112),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6584,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,Z7492,(R Z295 u78 78)⟩,⟨Z1101,(R Z5031 u112 112),Z1101,Z1101⟩,⟨Z1775,(R Z5968 u16 16),Z1775,Z1775⟩,⟨(R Z2653 u56 56),Z6810,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z480,(R Z4104 u112 112),(R Z7746 u92 92),Z480⟩,⟨(R u24 Z1204 24),Z5196,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2017 u40 40),(R Z6170 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2942,Z6960,Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),(R Z4569 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1356 u92 92),Z5397,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6364 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z7173 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7208,(R u65 Z21 65)⟩,⟨Z808,(R Z4728 u127 127),Z808,Z808⟩,⟨(R Z1410 u92 92),(R Z5468 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2298 45),Z6418,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3585,(R Z7365 u16 16),Z181⟩,⟨(R u24 Z995 24),(R Z4902 u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1590,(R Z5706 u127 127),Z1590,Z1590⟩,⟨(R u113 Z2516 113),Z6684,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3818,Z7579,Z335⟩,⟨Z1138,(R Z5081 u78 78),Z1138,Z1138⟩,⟨(R u104 Z1869 104),Z6020,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2713 113),(R Z6891 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4220,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1283,(R Z5276 u127 127),Z1283,Z1283⟩,⟨(R (R u104 Z2097 104) u112 112),Z6228,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨(R u43 Z3009 43),(R Z6998 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R Z7248 u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1432,(R Z5516 u112 112),Z1432,Z1432⟩,⟨(R u109 Z2320 109),Z6502,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,Z7416,(R u1 Z201 1)⟩,⟨Z1019,(R Z4947 u112 112),Z1019,Z1019⟩,⟨Z1625,(R Z5787 u127 127),Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z6749,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3875,Z7607,(R u24 Z356 24)⟩,⟨(R u24 Z1155 24),(R (R Z5114 u78 78) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1930 109),Z6086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),Z6914,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4350 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1315,Z5334,Z1315,Z1315⟩,⟨Z2199,(R Z6282 u16 16),Z2199,Z2199⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7053 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R Z7297 u16 16) u92 92),(R u65 Z70 65)⟩,⟨Z927,Z4799,Z927,Z927⟩,⟨(R u93 Z1503 93),(R (R Z5580 u112 112) u127 127),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2336 45),(R Z6552 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z268,Z3710,Z7453,Z268⟩,⟨Z1072,Z4985,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5854 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z6782,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4012,Z7724,(R u1 Z423 1)⟩,⟨Z1189,(R (R Z5164 u78 78) u127 127),Z1189,Z1189⟩,⟨(R u104 Z1981 104),(R Z6130 u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6938,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4450 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1338,(R Z5377 u112 112),Z1338,Z1338⟩,⟨(R u107 Z2226 107),Z6332,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,Z7119,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3553,(R Z7323 u16 16),Z141⟩,⟨Z970,Z4839,Z970,Z970⟩,⟨(R u62 Z1537 62),(R Z5642 u127 127),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u49 Z2492 49),Z6588,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3764,Z7513,(R Z299 u78 78)⟩,⟨Z1105,(R Z5042 u112 112),Z1105,Z1105⟩,⟨Z1781,Z5976,Z1781,Z1781⟩,⟨(R u120 Z2661 120),Z6835,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z488,(R Z4128 u78 78),(R Z7764 u92 92),Z488⟩,⟨(R u24 Z1212 24),(R Z5207 u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2022,Z6182,Z2022,Z2022⟩,⟨(R u62 Z2965 62),Z6964,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z696,(R Z4586 u127 127),Z696,Z696⟩,⟨Z1361,(R Z5403 u112 112),Z1361,Z1361⟩,⟨(R u43 Z2243 43),Z6368,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3324,(R Z7180 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7219,(R u65 Z25 65)⟩,⟨(R Z824 u78 78),(R Z4746 u112 112),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1415,Z5482,Z1415,Z1415⟩,⟨(R u45 Z2305 45),Z6430,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z186,Z3602,(R Z7374 u16 16),Z186⟩,⟨Z999,(R Z4915 u78 78),Z999,Z999⟩,⟨(R Z1596 u29 29),(R Z5760 u127 127),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u113 Z2520 113),Z6702,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z342,Z3823,Z7586,Z342⟩,⟨(R Z1142 u88 88),(R (R Z5087 u78 78) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1876 104),Z6036,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2720 113),Z6898,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4252 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1292 93),(R Z5297 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3035 107),Z7004,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R Z7254 u92 92),(R u1 Z42 1)⟩,⟨Z898,Z4776,Z898,Z898⟩,⟨Z1437,Z5529,Z1437,Z1437⟩,⟨(R u109 Z2324 109),Z6514,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R Z7434 u92 92),(R u65 Z226 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4954,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u24 Z1636 24),(R (R Z5810 u112 112) u127 127),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2552 113),Z6757,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3879,Z7628,Z380⟩,⟨Z1159,(R (R Z5122 u78 78) u112 112),Z1159,Z1159⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨Z2807,(R Z6921 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z590 u16 16),(R Z4368 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1319,Z5345,Z1319,Z1319⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7060 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R Z7302 u16 16),(R u1 Z89 1)⟩,⟨Z933,(R Z4808 u112 112),Z933,Z933⟩,⟨(R u93 Z1507 93),(R Z5597 u127 127),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2360 109),(R Z6560 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z276,Z3716,Z7458,Z276⟩,⟨(R u93 Z1083 93),Z4992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1742,Z5903,Z1742,Z1742⟩,⟨(R u113 Z2614 113),Z6789,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R Z4046 u127 127),(R Z7733 u92 92),Z455⟩,⟨Z1193,(R (R Z5173 u78 78) u112 112),Z1193,Z1193⟩,⟨(R u104 Z1985 104),Z6138,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u49 Z2902 49),Z6944,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z625 45),Z4484,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1342,Z5384,Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z6340,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3270 64),Z7137,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z159,Z3560,(R Z7329 u16 16),Z159⟩,⟨Z981,Z4861,Z981,Z981⟩,⟨(R u93 Z1546 93),Z5663,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u49 Z2500 49),Z6596,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z307,Z3774,(R Z7527 u92 92),Z307⟩,⟨(R u24 Z1109 24),(R (R Z5050 u112 112) u127 127),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u107 Z1818 107),Z5988,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R Z6843 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z500,(R Z4139 u78 78),Z7777,Z500⟩,⟨(R u24 Z1222 24),(R Z5221 u127 127),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 Z2028 104),(R Z6196 u92 92),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2982,Z6969,Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),(R Z4604 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1371,(R (R Z5411 u112 112) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2247 43),Z6382,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,(R Z7185 u16 16),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7193,(R u1 Z8 1)⟩,⟨Z758,(R Z4672 u127 127),Z758,Z758⟩,⟨Z1397,(R Z5430 u127 127),Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z6394,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z165,Z3570,(R (R Z7354 u16 16) u92 92),Z165⟩,⟨Z986,Z4880,Z986,Z986⟩,⟨Z1572,(R Z5682 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6642,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z318,Z3799,Z7535,Z318⟩,⟨Z1115,(R (R Z5072 u78 78) u127 127),Z1115,Z1115⟩,⟨Z1841,Z5998,Z1841,Z1841⟩,⟨Z2678,Z6851,Z2678,Z2678⟩⟩,⟨⟨(R Z508 u78 78),(R Z4168 u78 78),Z7789,(R Z508 u78 78)⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5242 u112 112),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨(R Z2993 u126 126),Z6987,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,Z7225,(R u65 Z30 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4755 u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1421,(R Z5493 u127 127),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6440,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3613,Z7406,Z191⟩,⟨Z1004,Z4938,Z1004,Z1004⟩,⟨Z1604,(R Z5769 u112 112),Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6720,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3847,(R Z7595 u92 92),Z348⟩,⟨Z1148,(R (R Z5097 u78 78) u112 112),Z1148,Z1148⟩,⟨Z1887,Z6050,Z1887,Z1887⟩,⟨(R u62 Z2754 62),Z6906,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4296 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1308,(R Z5311 u127 127),Z1308,Z1308⟩,⟨Z2175,(R (R Z6256 u16 16) u92 92),Z2175,Z2175⟩,⟨(R u64 Z3065 64),Z7018,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7263,(R u65 Z63 65)⟩,⟨Z908,Z4789,Z908,Z908⟩,⟨(R u93 Z1495 93),(R Z5561 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6528,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3680,Z7442,Z244⟩,⟨(R Z1063 u29 29),(R Z4965 u127 127),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5831 u112 112) u127 127),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2557 113),(R Z6770 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u104 Z388 104),Z3885,(R Z7693 u92 92),(R u104 Z388 104)⟩,⟨Z1165,(R (R Z5133 u78 78) u112 112),Z1165,Z1165⟩,⟨(R Z1967 u40 40),Z6112,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u120 Z2816 120),(R Z6928 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z602,Z4388,Z602,Z602⟩,⟨Z1324,Z5353,Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R Z6312 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7073,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7309 u16 16),(R u65 Z117 65)⟩,⟨Z957,(R Z4821 u112 112),Z957,Z957⟩,⟨(R u93 Z1516 93),(R Z5627 u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6574,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z289,Z3741,Z7481,Z289⟩,⟨(R u24 Z1097 24),(R Z5020 u127 127),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R Z2650 u56 56),Z6801,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z472,Z4068,(R Z7739 u92 92),Z472⟩,⟨(R Z1198 u88 88),(R (R (R Z5186 u78 78) u112 112) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,Z6158,Z1994,Z1994⟩,⟨(R u113 Z2930 113),Z6952,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4512 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1353,(R Z5392 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2236 107),Z6358,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7143,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7200,(R u1 Z18 1)⟩,⟨Z774,(R Z4700 u112 112),Z774,Z774⟩,⟨(R Z1407 u92 92),(R Z5442 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6412 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z175,Z3581,(R (R Z7360 u16 16) u92 92),Z175⟩,⟨Z991,(R Z4893 u127 127),Z991,Z991⟩,⟨Z1581,(R Z5697 u127 127),Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z3813,Z7561,Z331⟩,⟨Z1129,(R Z5078 u78 78),Z1129,Z1129⟩,⟨(R Z1862 u40 40),Z6014,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2694 49),Z6860,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,(R (R Z4188 u78 78) u127 127),Z7815,Z512⟩,⟨Z1278,Z5268,Z1278,Z1278⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6220,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R Z2997 u126 126),(R Z6993 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7241,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1427,(R Z5500 u112 112),Z1427,Z1427⟩,⟨(R u109 Z2316 109),(R Z6496 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R Z7413 u92 92),(R u1 Z195 1)⟩,⟨(R u24 Z1008 24),Z4943,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u93 Z1612 93),(R Z5778 u127 127),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2529 49),Z6739,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z352,Z3866,Z7601,Z352⟩,⟨(R u24 Z1152 24),(R Z5107 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1918 109),Z6068,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,Z6910,Z2770,Z2770⟩⟩,⟨⟨Z565,Z4324,Z565,Z565⟩,⟨Z1312,Z5330,Z1312,Z1312⟩,⟨Z2193,(R Z6264 u16 16),Z2193,Z2193⟩,⟨Z3092,Z7038,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z7293 u16 16),(R u65 Z67 65)⟩,⟨Z923,(R Z4794 u112 112),Z923,Z923⟩,⟨(R u93 Z1499 93),(R Z5572 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R Z6540 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z262,Z3688,(R Z7449 u92 92),Z262⟩,⟨(R Z1068 u29 29),Z4981,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5844 u112 112),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6777 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3985,Z7713,(R u104 Z397 104)⟩,⟨Z1186,(R (R Z5156 u78 78) u127 127),Z1186,Z1186⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨(R u120 Z2823 120),Z6935,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z613,Z4436,Z613,Z613⟩,⟨Z1330,(R Z5362 u127 127),Z1330,Z1330⟩,⟨(R u43 Z2223 43),Z6320,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z3176 62),Z7098,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3548,(R Z7317 u16 16),(R u65 Z127 65)⟩,⟨Z967,Z4830,Z967,Z967⟩,⟨Z1531,(R Z5637 u127 127),Z1531,Z1531⟩,⟨(R (R Z2457 u16 16) u40 40),Z6585,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z296,Z3760,Z7496,Z296⟩,⟨Z1102,(R Z5035 u127 127),Z1102,Z1102⟩,⟨Z1778,Z5970,Z1778,Z1778⟩,⟨(R Z2654 u56 56),Z6811,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z483,(R Z4118 u127 127),(R Z7749 u92 92),Z483⟩,⟨(R u24 Z1206 24),Z5201,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2018 u40 40),(R Z6172 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2946,(R Z6961 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),(R Z4570 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5398 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2240 107),Z6365,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R Z7175 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z7216,(R u65 Z22 65)⟩,⟨Z809,Z4735,Z809,Z809⟩,⟨(R Z1411 u92 92),(R Z5472 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3587,(R Z7366 u16 16),Z182⟩,⟨(R u24 Z996 24),(R Z4905 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨(R u113 Z2517 113),Z6690,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z336,Z3820,Z7581,Z336⟩,⟨Z1139,(R Z5082 u78 78),Z1139,Z1139⟩,⟨(R u104 Z1870 104),Z6022,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2714 113),Z6892,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4224,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1284,(R Z5284 u127 127),Z1284,Z1284⟩,⟨Z2102,(R Z6236 u16 16),Z2102,Z2102⟩,⟨(R u43 Z3018 43),(R Z6999 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R Z7249 u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1434,(R Z5520 u127 127),Z1434,Z1434⟩,⟨(R u109 Z2321 109),Z6504,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3653,Z7418,(R u1 Z206 1)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨(R u24 Z1627 24),(R Z5802 u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2549 113),Z6751,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3876,Z7610,(R u24 Z359 24)⟩,⟨(R u24 Z1156 24),(R Z5115 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1931 109),Z6088,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u126 126),Z6915,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4351 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1316,(R Z5335 u112 112),Z1316,Z1316⟩,⟨Z2200,(R Z6284 u16 16),Z2200,Z2200⟩,⟨(R Z3102 u92 92),(R Z7054 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z7298 u16 16),(R u65 Z71 65)⟩,⟨Z930,Z4801,Z930,Z930⟩,⟨(R u93 Z1504 93),(R Z5585 u127 127),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6554 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z270,Z3712,Z7454,Z270⟩,⟨(R u93 Z1076 93),(R Z4986 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5856 u112 112) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6783 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,Z7725,(R u65 Z434 65)⟩,⟨Z1190,(R (R Z5167 u78 78) u112 112),Z1190,Z1190⟩,⟨(R u104 Z1982 104),(R Z6132 u92 92),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6941,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4452 u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1339,Z5379,Z1339,Z1339⟩,⟨(R u107 Z2227 107),Z6334,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7124,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨Z148,Z3555,(R Z7325 u16 16),Z148⟩,⟨Z971,(R Z4844 u112 112),Z971,Z971⟩,⟨(R u62 Z1538 62),(R Z5644 u112 112),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2495 49),Z6590,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3765,(R Z7522 u92 92),Z300⟩,⟨(R u24 Z1106 24),Z5044,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2663,Z6837,Z2663,Z2663⟩⟩,⟨⟨Z489,(R Z4132 u78 78),Z7771,Z489⟩,⟨(R u24 Z1213 24),Z5208,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z2023 104),Z6184,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z2970,Z6966,Z2970,Z2970⟩⟩,⟨⟨(R Z697 u16 16),(R Z4588 u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1362,Z5405,Z1362,Z1362⟩,⟨(R u43 Z2244 43),Z6370,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3325,(R Z7181 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,Z7220,(R u65 Z26 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4750 u127 127),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1416,(R Z5483 u112 112),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6432,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z187,Z3603,Z7398,Z187⟩,⟨(R u24 Z1000 24),(R (R Z4916 u78 78) u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u93 Z1599 93),Z5762,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2521 113),Z6714,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3825,(R Z7588 u92 92),Z343⟩,⟨(R Z1143 u88 88),(R Z5088 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1878,(R Z6040 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2725 113),(R Z6901 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4263,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1293 93),(R Z5298 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),Z7005,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R Z7255 u92 92),(R u1 Z43 1)⟩,⟨Z904,(R Z4779 u112 112),Z904,Z904⟩,⟨Z1438,(R Z5531 u127 127),Z1438,Z1438⟩,⟨(R u109 Z2325 109),Z6518,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7435,(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),Z4958,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u64 Z1638 64),(R Z5815 u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2553 113),Z6760,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,Z3881,Z7630,Z381⟩,⟨Z1160,(R Z5124 u78 78),Z1160,Z1160⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨(R Z2809 u56 56),(R (R Z6922 u16 16) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4372,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1320,Z5346,Z1320,Z1320⟩,⟨Z2204,Z6300,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7065 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R Z7303 u16 16),(R u1 Z91 1)⟩,⟨Z934,(R Z4812 u127 127),Z934,Z934⟩,⟨(R u93 Z1509 93),(R Z5612 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6562 u92 92),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z277,Z3719,Z7459,Z277⟩,⟨(R u93 Z1088 93),(R Z4997 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1754,Z5918,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R Z4048 u127 127),(R Z7734 u92 92),Z459⟩,⟨Z1194,(R (R Z5177 u78 78) u127 127),Z1194,Z1194⟩,⟨Z1986,Z6140,Z1986,Z1986⟩,⟨(R u49 Z2911 49),Z6946,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4494 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1343,(R Z5385 u112 112),Z1343,Z1343⟩,⟨(R u107 Z2232 107),Z6342,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3271 64),Z7138,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z160,Z3561,(R Z7330 u16 16),Z160⟩,⟨Z982,(R Z4863 u112 112),Z982,Z982⟩,⟨(R u93 Z1547 93),(R Z5667 u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2502 49),Z6614,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z308,Z3793,(R Z7529 u92 92),Z308⟩,⟨(R u24 Z1110 24),(R Z5055 u127 127),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u107 Z1827 107),(R Z5990 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2671 120),(R Z6845 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z501,(R Z4152 u78 78),Z7778,Z501⟩,⟨(R (R u24 Z1223 24) u56 56),Z5223,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u104 Z2029 104),Z6198,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2986,(R Z6982 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z748 u16 16),(R Z4620 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1378,(R Z5416 u127 127),Z1378,Z1378⟩,⟨(R u43 Z2248 43),Z6386,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,(R Z7186 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39012 ok39012)
