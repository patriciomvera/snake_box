import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s22787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 1004396184787566604) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713432342661) (lf 1044932980823097394) (lf 112713432342661) (lf 112713432342661)) (lf 1892455)) (node (node (lf 1138699) (lf 98966650126366) (lf 1138699) (lf 1138699)) (node (lf 3288653839) (lf 1004400584578973734) (lf 3288653839) (lf 3288653839)) (node (lf 112713566560397) (lf 8707718980185845383210) (lf 112713566560397) (lf 112713566560397)) (lf 139654017663182)) (node (node (lf 97316511015049) (lf 7600815249972386922526) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170901) (lf 8560036922513145774088) (lf 12148170901) (lf 12148170901)) (lf 1728659) (lf 14020088513050675216444)) (node (node (lf 10551960965571011592206) (lf 105564659515436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723570810925) (lf 936836692953399310) (lf 68723570810925) (lf 68723570810925)) (lf 1810525) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 950352989393338382) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512007) (lf 1044942876427747396) (lf 13490512007) (lf 13490512007)) (lf 7047028777)) (node (node (lf 9887797121270128132100) (lf 98967589650476) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 1044957720505810986) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1098982770468175932) (lf 61028331806735) (lf 61028331806735)) (lf 8389566549)) (node (node (lf 1204243) (lf 8265096195010743402526) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 9002947931467330224136) (lf 12282388647) (lf 12282388647)) (lf 581655) (lf 17114783935)) (node (node (lf 105563922088080) (lf 9371954895824997842998) (lf 105563922088080) (lf 105563922088080)) (node (lf 4228341815) (lf 738671706776043540) (lf 4228341815) (lf 4228341815)) (lf 1040479) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 122606687879206) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 792723698397610020) (lf 110514274869385) (lf 110514274869385)) (lf 16846282987)) (node (node (lf 43432789811215) (lf 1490998) (lf 43432789811215) (lf 43432789811215)) (node (lf 105564995944592) (lf 116011630624828) (lf 105564995944592) (lf 105564995944592)) (lf 44535523156041) (lf 2023543)) (node (node (lf 117110136283269) (lf 7600896320263237877800) (lf 117110136283269) (lf 117110136283269)) (node (lf 12215287976) (lf 7010501415318493364236) (lf 12215287976) (lf 12215287976)) (lf 2023575) (lf 3252619)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866551) (lf 882795697656070180) (lf 140200551866551) (lf 140200551866551)) (lf 942181) (lf 3547567))) (node (node (node (lf 1122313) (lf 7822176171160722800656) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 130856850292846) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214411) (lf 855775192826740774) (lf 13893214411) (lf 13893214411)) (lf 139104127590605)) (node (node (lf 9346855575561) (lf 138552156323916) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620331187) (lf 7674512142180183867400) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 123709085573321) (lf 2056315)) (node (node (lf 12282159239) (lf 9298086847040151207976) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 7231916387398939181068) (lf 138001260109995) (lf 138001260109995)) (lf 104576584825608356753915930) (lf 3408153)) (node (node (lf 1035927981128999046) (lf 1004407179635572744) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575585) (lf 936842191719497770) (lf 12953575585) (lf 12953575585)) (lf 7852630117) (lf 3391829)))) (node (node (node (node (lf 1161938600137375748) (lf 3178861) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318121808009) (lf 122604942229516) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 114359947362364) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535)) (node (node (lf 9597722763) (lf 1294366) (lf 9597722763) (lf 9597722763)) (node (lf 7449485327) (lf 950356289807319082) (lf 7449485327) (lf 7449485327)) (node (lf 130306960662733) (lf 1062946276330930224) (lf 130306960662733) (lf 130306960662733)) (lf 8255348851)) (node (node (lf 88520417976457) (lf 9371702681051725103134) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573461) (lf 8560081958509419560968) (lf 134702322573461) (lf 134702322573461)) (lf 12544308438262509879316) (lf 16980549869)) (node (node (lf 105014166282395) (lf 102266661453876) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126696718380) (lf 7010555459613533536270) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 6241820749) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578930204810) (lf 1004417075643023374) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1035941177416278150) (lf 1098992669026058320) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 128108541542600)) (node (node (lf 112711552835723) (lf 102266661453876) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 1071979318270083114) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 1099008059235991612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676543674628493180980)) (node (node (lf 3422740499) (lf 139648580960286) (lf 3422740499) (lf 3422740499)) (node (lf 12819292311) (lf 6493920523659648335884) (lf 12819292311) (lf 12819292311)) (lf 1827033) (lf 17114833089)) (node (node (lf 123158188531856) (lf 113262180548666) (lf 123158188531856) (lf 123158188531856)) (node (lf 8523341883) (lf 765693304540315668) (lf 8523341883) (lf 8523341883)) (lf 2089183) (lf 3440955))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 122607358967856) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906181) (lf 801730897652367396) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187)) (node (node (lf 87420906365063) (lf 112162668904506) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 1071979319612260414) (lf 32439284441139) (lf 32439284441139)) (lf 44535523123217) (lf 974903)) (node (node (lf 954862087049461892) (lf 9371783751342576058408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399027) (lf 8707601870102859120652) (lf 34638710399027) (lf 34638710399027)) (lf 15101272265) (lf 3227913)) (node (node (lf 1026919682362613892) (lf 123159127523406) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1144019871287689398) (lf 1071946882005975076) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1892581) (lf 3260741))) (node (node (node (lf 79791760605864921497911300) (lf 98965710602256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 950356289404665892) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 7010555475006696325162) (lf 13893197963) (lf 13893197963)) (lf 1135037413930598604)) (node (node (lf 44531361898505) (lf 138552693194836) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 87970057519112) (lf 1482805) (lf 1482805)) (lf 114912724066449) (lf 8523833403)) (node (node (lf 18790662152) (lf 123156577386536) (lf 18790662152) (lf 18790662152)) (node (lf 1126004372998013082) (lf 855760899175579660) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2056413) (lf 3522841)) (node (node (lf 22542605918217) (lf 1004417075240370184) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575585) (lf 1098971778305130538) (lf 12953575585) (lf 12953575585)) (lf 7852564517) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 1004417075508805644) (lf 11879653513) (lf 11879653513)) (node (lf 954875284611965060) (lf 134151156957244) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257863)) (node (node (lf 11476787339) (lf 100066832859176) (lf 11476787339) (lf 11476787339)) (node (lf 4228210703) (lf 122606955495466) (lf 4228210703) (lf 4228210703)) (node (lf 130305886822541) (lf 8781505959779352690736) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691)) (node (node (lf 114909770817677) (lf 9371720695450234617886) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322458773) (lf 936823494652952584) (lf 134702322458773) (lf 134702322458773)) (lf 134704738771093) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 765699907515662356) (lf 35738356244511) (lf 35738356244511)) (lf 15101305037) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 950352989795991572) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874311) (lf 7674593222366639472676) (lf 57729796874311) (lf 57729796874311)) (lf 1925227)) (node (node (lf 112711552835717) (lf 116560312827956) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 96762593771568) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 131405532717199) (lf 139104664461493)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 765699906978791436) (lf 105015642841255) (lf 105015642841255)) (lf 1728711) (lf 17047716032)) (node (node (lf 10773348927599370633253) (lf 139650460008506) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 69823216672799) (lf 1098959680723976212) (lf 69823216672799) (lf 69823216672799)) (lf 1585320401457348688) (lf 3326269))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 122608298491966) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 1044925280483246116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 138550948364346) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357093109778) (lf 720652915320127496) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 53331750395921) (lf 17114783975)) (node (node (lf 253975) (lf 8265042157312772997160) (lf 253975) (lf 253975)) (node (lf 94905178124558541550665754) (lf 765688906493804556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 761931) (lf 3293453)) (node (node (lf 6912663591) (lf 1004379691844468744) (lf 6912663591) (lf 6912663591)) (node (lf 35738356260913) (lf 882796797167697958) (lf 35738356260913) (lf 35738356260913)) (lf 1990887) (lf 3391821))) (node (node (node (lf 110510650499205) (lf 112159850332176) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 1004407181514620964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162629) (lf 9002803834970951778346) (lf 59928820162629) (lf 59928820162629)) (lf 1135037413527748780)) (node (node (lf 44533509398541) (lf 2064508) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 1044923083607834632) (lf 29140480991253) (lf 29140480991253)) (lf 941365585509941392) (lf 17114816747)) (node (node (lf 3959676955) (lf 139649252048936) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 1062926485121630220) (lf 35738222026797) (lf 35738222026797)) (lf 1826971) (lf 3490079)) (node (node (lf 57727112241161) (lf 1004380791624548364) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953460897) (lf 882802294725836848) (lf 12953460897) (lf 12953460897)) (lf 15638241477) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1099000914021089292) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1062953976402378814) (lf 1630279) (lf 1630279)) (lf 16577781927)) (node (node (lf 7453250302387237781643) (lf 123156577386536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449600039) (lf 1004410480452206634) (lf 7449600039) (lf 7449600039)) (node (lf 8707800064226900869260) (lf 882809985133166652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846315699)) (node (node (lf 114910844690577) (lf 7084387480700872769566) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512784544503578646) (lf 9002893888271801679880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9003002018649834406036) (lf 115457101795695841518534718)) (node (node (lf 106113677910161) (lf 9371783759039157452854) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956087) (lf 855771900063236116) (lf 69823350956087) (lf 69823350956087)) (lf 16980353229) (lf 3326259))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1098959680724262932) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 7010528450110397169700) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 918828891447050372) (lf 139650057355316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751733905) (lf 1004417077924724784) (lf 106114751733905) (lf 106114751733905)) (lf 8781650092566125297806) (lf 1135041812513980596)) (node (node (lf 5704425477) (lf 8264961092519480180776) (lf 5704425477) (lf 5704425477)) (node (lf 12953510057) (lf 1062937482385784844) (lf 12953510057) (lf 12953510057)) (lf 2023647) (lf 16913268928)) (node (node (lf 99517413531813) (lf 7822338331533634011208) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117051) (lf 792723705108496420) (lf 140200686117051) (lf 140200686117051)) (lf 15101305041) (lf 3440961))) (node (node (node (lf 13355835527) (lf 6198817656675055681552) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292621) (lf 127558315409512) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 765703200144965670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429788191944442740780)) (node (node (lf 927828394321764490) (lf 1638472) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213615283) (lf 7674476113383164837896) (lf 133603213615283) (lf 133603213615283)) (lf 12396644407632368042000) (lf 25233899636)) (node (node (lf 10671546515) (lf 9298077839840896450600) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610995) (lf 8560054939110678544396) (lf 138001528610995) (lf 138001528610995)) (lf 679963) (lf 3227925)) (node (node (lf 127005875298439) (lf 1004392885984198664) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702576) (lf 801734202898137130) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315726437) (lf 3457359))) (node (node (node (lf 7379454313395251101828) (lf 9298167898639304491024) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228259883) (lf 1098994318561935396) (lf 4228259883) (lf 4228259883)) (node (lf 100344827939109294114947140) (lf 1044928579018129450) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773452495)) (node (node (lf 88520417992845) (lf 6862945487022662680606) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325524299813) (lf 7674584199774221926408) (lf 64325524299813) (lf 64325524299813)) (lf 1728595) (lf 2072701)) (node (node (lf 12550627475) (lf 9371765739143089799212) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 747685508603494414) (lf 68723570860077) (lf 68723570860077)) (lf 2056395) (lf 3227941)) (node (node (lf 57727649128457) (lf 950349690724188172) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940565910847266820) (lf 1071953479075741744) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906676901) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 1004399483322499084) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 1098976176351641650) (lf 125908377215173) (lf 125908377215173)) (lf 7449944167)) (node (node (lf 1006739467) (lf 100066161770526) (lf 1006739467) (lf 1006739467)) (node (lf 7449485351) (lf 122606687060006) (lf 7449485351) (lf 7449485351)) (node (lf 130305886871693) (lf 855780690384879664) (lf 130305886871693) (lf 130305886871693)) (lf 139654017630414)) (node (node (lf 97317584773263) (lf 8264898036627138740254) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443154611) (lf 765686707470549000) (lf 16443154611) (lf 16443154611)) (lf 1744981) (lf 14020088513050138345532)) (node (node (lf 10551960982613777399830) (lf 138550008840236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11658630518499585720364) (lf 1071944681774759950) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 6510321749) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 102266125508746) (lf 1004396184921784334) (lf 102266125508746) (lf 102266125508746)) (node (lf 15503843527) (lf 1062957274937262148) (lf 15503843527) (lf 15503843527)) (lf 13282128667113555558440)) (node (node (lf 9887797121270329483268) (lf 116559775957036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 1062965521945559082) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 936856480001851452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566517)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (node (lf 12282388631) (lf 720654015100207116) (lf 12282388631) (lf 12282388631)) (lf 974871) (lf 17114718399)) (node (node (lf 123156108132496) (lf 7822284280641524072506) (lf 123156108132496) (lf 123156108132496)) (node (lf 34638576148511) (lf 7231862348601457147924) (lf 34638576148511) (lf 34638576148511)) (lf 778271) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538393350181) (lf 116009886548010) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 7674638258362913259556) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819)) (node (node (lf 5301739535) (lf 138550679928886) (lf 5301739535) (lf 5301739535)) (node (lf 105564995911824) (lf 129757338239036) (lf 105564995911824) (lf 105564995911824)) (lf 53331750412365) (lf 974963)) (node (node (lf 98966046916740) (lf 7822257249148155150376) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886393000) (lf 7231862344203410636812) (lf 12886393000) (lf 12886393000)) (lf 9076798002143725928598) (lf 3318163)) (node (node (lf 810742502202318980) (lf 113263388508236) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200551866527) (lf 936838893184614436) (lf 140200551866527) (lf 140200551866527)) (lf 942183) (lf 3178821))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (node (lf 97318390243469) (lf 1004393987374891044) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 8781505954281794551846) (lf 15772262603) (lf 15772262603)) (lf 139104127590573)) (node (node (lf 26939175854093) (lf 1687630) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 738678308946083848) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 114912858284177) (lf 8523849851)) (node (node (lf 819742003734659206) (lf 9371873823335123632168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 8560081960708442816524) (lf 855786745484361882) (lf 855786745484361882)) (lf 1827037) (lf 3424537)) (node (node (lf 126456052375686) (lf 936823494854443016) (lf 126456052375686) (lf 126456052375686)) (node (lf 1581247) (lf 1044928582776586282) (lf 1581247) (lf 1581247)) (lf 7315693637) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 950363984375562252) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840311429) (lf 127554087092284) (lf 125907840311429) (lf 125907840311429)) (lf 7449927719)) (node (node (lf 10403029131) (lf 138549069316126) (lf 10403029131) (lf 10403029131)) (node (lf 4228210727) (lf 1004399485335765034) (lf 4228210727) (lf 4228210727)) (node (lf 121510062301325) (lf 1071953475719888944) (lf 121510062301325) (lf 121510062301325)) (lf 7852679219)) (node (node (lf 97316510998665) (lf 6715389548831227346974) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148056213) (lf 7674647250169005228040) (lf 12148056213) (lf 12148056213)) (lf 12544308434414017740820) (lf 16980549853)) (node (node (lf 88521357582479) (lf 109963242962996) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 855761998687207438) (lf 1564735) (lf 1564735)) (lf 8389369941) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099466) (lf 1062972117136277518) (lf 128655344099466) (lf 128655344099466)) (node (lf 1646665) (lf 1099005863165591656) (lf 1646665) (lf 1646665)) (lf 128108541542568)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 1098994318964588586) (lf 4362477585) (lf 4362477585)) (lf 100949364644899552838074382) (lf 139104664576213)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (node (lf 16577454263) (lf 666609714691473420) (lf 16577454263) (lf 16577454263)) (lf 1777863) (lf 17114603713)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 792714902304587796) (lf 69823216705567) (lf 69823216705567)) (lf 1826975) (lf 3178813))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 14161281084) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 9002812838871671652388) (lf 128106595131529) (lf 128106595131529)) (lf 9224444023324234301610)) (node (node (lf 113809185431687) (lf 116560715481146) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289668611578937106450) (lf 1062972120760156228) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 53331750412305) (lf 8523800631)) (node (node (lf 954862087049461892) (lf 9371810772940340330536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399019) (lf 6494001588452941152268) (lf 34638710399019) (lf 34638710399019)) (lf 123159866671304) (lf 3293449)) (node (node (lf 1026919682631049348) (lf 138552290541646) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1144019871287689374) (lf 1098968479770247204) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1925349) (lf 3293509))) (node (node (node (lf 92918464454791) (lf 8264961079325340647440) (lf 92918464454791) (lf 92918464454791)) (node (lf 792728653582860428) (lf 1004399484933111844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053955576194228362) (lf 7231916403891613597738) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135037413930598572)) (node (node (lf 44533509398543) (lf 1835104) (lf 44533509398543) (lf 44533509398543)) (node (lf 33538661834789) (lf 855771899257929736) (lf 33538661834789) (lf 33538661834789)) (lf 123709085556881) (lf 17114833147)) (node (node (lf 18790645768) (lf 9298167911833444024360) (lf 18790645768) (lf 18790645768)) (node (lf 1126002723126591642) (lf 882782497342455820) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1810587) (lf 3359007)) (node (node (lf 57727112241189) (lf 1044957718224109576) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953460897) (lf 801737501433020464) (lf 12953460897) (lf 12953460897)) (lf 6778560549) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1044957718492545036) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649892996) (lf 882809991307231294) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257831)) (node (node (lf 13624270987) (lf 102265856147496) (lf 13624270987) (lf 13624270987)) (node (lf 7449600043) (lf 950363986388828202) (lf 7449600043) (lf 7449600043)) (node (lf 130306960629901) (lf 8560226095687728234544) (lf 130306960629901) (lf 130306960629901)) (lf 16846332147)) (node (node (lf 114910844559501) (lf 6863008537417445982238) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098977826827436180) (lf 1044909887320457224) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 134704470204565) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104910) (lf 9298113875234985246772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956091) (lf 792721505279934484) (lf 69823350956091) (lf 69823350956091)) (lf 16980386013) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1004396185324437524) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 8560036937906308562980) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939)) (node (node (lf 774698310208405636) (lf 123157382692916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766697) (lf 116010288382000) (lf 106114751766697) (lf 106114751766697)) (lf 131405532684431) (lf 139104664330421)) (node (node (lf 12013756563) (lf 9297969753449839362088) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 792721504743063564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2023635) (lf 139654889996480)) (node (node (lf 10773348923201055662084) (lf 109964048269376) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8523341855) (lf 9003056024455457079316) (lf 8523341855) (lf 8523341855)) (lf 193520556818524) (lf 3350935))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 116011631378500) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1062939679261163556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429788191944845590572)) (node (node (lf 711647915559436422) (lf 139650460008506) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619602099) (lf 6124949611188743929864) (lf 102816619602099) (lf 102816619602099)) (lf 53331750363153) (lf 17114783927)) (node (node (lf 188423) (lf 109962437656616) (lf 188423) (lf 188423)) (node (lf 94905178124558541550600218) (lf 7010528436916257636364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1007709) (lf 3440913)) (node (node (lf 10847144912192706764806) (lf 1004380791356112904) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441187619047702576) (lf 936839992696242214) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990891) (lf 3440973))) (node (node (node (lf 110512261177481) (lf 8265069165716397735952) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 950367284521107492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 855777391849996330) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 44533509398537) (lf 2080894) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 6125057697579801018376) (lf 64324987412517) (lf 64324987412517)) (lf 1008921229322190992) (lf 17114816699)) (node (node (lf 10671579283) (lf 9372080988917983051816) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311931) (lf 1098955282677465100) (lf 68723839311931) (lf 68723839311931)) (lf 1728715) (lf 3522847)) (node (node (lf 26940786647049) (lf 1004384090159480844) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 936845490254381104) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 3959791659) (lf 122606285078542) (lf 3959791659) (lf 3959791659)) (node (lf 5302198343) (lf 1071961175657136190) (lf 5302198343) (lf 5302198343)) (lf 15503777959)) (node (node (lf 1155085) (lf 1376296) (lf 1155085) (lf 1155085)) (node (lf 7449403407) (lf 950373881993625642) (lf 7449403407) (lf 7449403407)) (node (lf 8707854109071898132620) (lf 1044939574134423612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224480056519836713138)) (node (node (lf 6493974569610265067656) (lf 9371783745845017919518) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437512780695877238806) (lf 8560226073697495678984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9002984002601856041108) (lf 17114816751)) (node (node (lf 123705863954577) (lf 9371810780636921724982) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 1062937482922655764) (lf 4362592287) (lf 4362592287)) (lf 1135030266232471756) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 116009483894820) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 7674611236765148987428) (lf 57729796874249) (lf 57729796874249)) (lf 16846266603)) (node (node (lf 918828891648401540) (lf 102266795671606) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 864788446778294416) (lf 1062972119417978928) (lf 864788446778294416) (lf 864788446778294416)) (lf 8781650092566125265038) (lf 1135041812513849524)) (node (node (lf 5704687637) (lf 9297978760649094119464) (lf 5704687637) (lf 5704687637)) (node (lf 12953493673) (lf 6272631652368769122316) (lf 12953493673) (lf 12953493673)) (lf 1826967) (lf 3162371)) (node (node (lf 95119098552453) (lf 112163608428616) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 801730904363253796) (lf 106115691372703) (lf 106115691372703)) (lf 15101272225) (lf 3473729))) (node (node (node (lf 11208417415) (lf 6641584550441164013584) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 129756533358700) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 7010555472807673069606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639757)) (node (node (lf 927828394321764486) (lf 138551887888456) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816619585683) (lf 8559919828922833928200) (lf 102816619585683) (lf 102816619585683)) (lf 114912858317001) (lf 206716105818216)) (node (node (lf 12282159251) (lf 9371864816135868874792) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 8707628891700623392780) (lf 105015911211163) (lf 105015911211163)) (lf 1007691) (lf 3277077)) (node (node (lf 100066833784966) (lf 1004393985495842824) (lf 100066833784966) (lf 100066833784966)) (node (lf 175926223028272) (lf 93469226270762) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3244369))) (node (node (node (lf 900812293645844612) (lf 9371954874934276915216) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288686607) (lf 950352991003951142) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947084) (lf 1062942977796046890) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712696983758)) (node (node (lf 97316511015053) (lf 7084306415907579953182) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299797) (lf 8560027915313891016712) (lf 64325524299797) (lf 64325524299797)) (lf 696403) (lf 68727329366077)) (node (node (lf 12550627467) (lf 7822257251347178405932) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 765699907113009166) (lf 35738221977645) (lf 35738221977645)) (lf 1663131) (lf 3260709)) (node (node (lf 97318121824421) (lf 1004392886252634124) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940565911115702276) (lf 1098975076840013872) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443547845) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 1004400582834143244) (lf 15637749927) (lf 15637749927)) (node (lf 117111478853765) (lf 104464342564924) (lf 117111478853765) (lf 117111478853765)) (lf 7986815079)) (node (node (lf 2885787659) (lf 116558836432926) (lf 2885787659) (lf 2885787659)) (node (lf 4228259855) (lf 1004407181648838694) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323589) (lf 882802288551755824) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983758)) (node (node (lf 114909770817679) (lf 92369580261406) (lf 114909770817679) (lf 114909770817679)) (node (lf 99517816152213) (lf 7674611221371986198536) (lf 99517816152213) (lf 99517816152213)) (lf 64327135043605) (lf 14020088509751603462204)) (node (node (lf 10551960982613777399822) (lf 100067638165556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 95509714830349899919687724) (lf 747675607495917582) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 6510321741) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 128655344107691) (lf 1004399483456716814) (lf 128655344107691) (lf 128655344107691)) (node (lf 13893165191) (lf 1044949473497514064) (lf 13893165191) (lf 13893165191)) (lf 128108608430249)) (node (node (lf 95117487743115) (lf 1409068) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 1062972119015325738) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 1044942872669356092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852433461)) (node (node (lf 1812111379) (lf 9298167906335885885470) (lf 1812111379) (lf 1812111379)) (node (lf 16577388723) (lf 6051198665889813790732) (lf 16577388723) (lf 16577388723)) (lf 12618104422855913029654) (lf 9408965512754617893054)) (node (node (lf 123158188531870) (lf 9371810782835944980538) (lf 123158188531870) (lf 123158188531870)) (node (lf 69823216705591) (lf 9002749779680795328532) (lf 69823216705591) (lf 69823216705591)) (lf 1843423) (lf 3359035))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 122606956314666) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 8560081973902582349860) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787)) (node (node (lf 5301854223) (lf 139650191573046) (lf 5301854223) (lf 5301854223)) (node (lf 864788446778294416) (lf 134154579509308) (lf 864788446778294416) (lf 864788446778294416)) (lf 44535523155985) (lf 1040503)) (node (node (lf 116558232961156) (lf 8264979106917989695528) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886376616) (lf 7674584201973245181964) (lf 12886376616) (lf 12886376616)) (lf 15101272277) (lf 3350935)) (node (node (lf 1026919682631073957) (lf 123158993305676) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551833759) (lf 1044925284241702948) (lf 140200551833759) (lf 140200551833759)) (lf 942187) (lf 3195205))) (node (node (node (lf 4899086345) (lf 9371702673355143708688) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577765) (lf 950352990869733412) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8560226090190170095654) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 44531361898509) (lf 123159530176596) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089973376486105234) (lf 765699906710355976) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 123709085573265) (lf 8389615723)) (node (node (lf 18790662164) (lf 9298113868637915480104) (lf 18790662164) (lf 18790662164)) (node (lf 1126004372998078634) (lf 8707655913298387664908) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1810643) (lf 3473689)) (node (node (lf 1384489) (lf 950373879711924232) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 1062942981286101034) (lf 106115691323553) (lf 106115691323553)) (lf 7315693605) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 11342749833) (lf 1004407179904008204) (lf 11342749833) (lf 11342749833)) (node (lf 125908377182341) (lf 129753110380604) (lf 125908377182341) (lf 125908377182341)) (lf 16040927463)) (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 950357389318963242) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323533) (lf 1098975073886765104) (lf 130306155323533) (lf 130306155323533)) (lf 7986896947)) (node (node (lf 114908697043081) (lf 6862963501421172195358) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443154597) (lf 855758700152324104) (lf 16443154597) (lf 16443154597)) (lf 134704738771141) (lf 16980484317)) (node (node (lf 105014166282383) (lf 9298059832039456702516) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 738678309751390228) (lf 35738356244535) (lf 35738356244535)) (lf 8389369933) (lf 3457327))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1071979316391034894) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1099008062188847212) (lf 57729259987013) (lf 57729259987013)) (lf 128108541313192)) (node (node (lf 112709673787525) (lf 109963242962996) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605737) (lf 1099000916034355242) (lf 35737416605737) (lf 35737416605737)) (lf 131405666967695) (lf 139104664576181)) (node (node (lf 10403094675) (lf 7379508369780556333096) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 7231790286609372577804) (lf 12282290327) (lf 12282290327)) (lf 2023641) (lf 16980385985)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 801722101559345172) (lf 4228309023) (lf 4228309023)) (lf 1843297) (lf 3244349))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 14966587452) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668971721) (lf 855774093315112996) (lf 128107668971721) (lf 128107668971721)) (lf 1941613)) (node (node (lf 113810124972175) (lf 123157785346106) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357227335731) (lf 1062977070374420584) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 53331750395977) (lf 17114783987)) (node (node (lf 116560313360516) (lf 7600959370658021179432) (lf 116560313360516) (lf 116560313360516)) (node (lf 33539064487979) (lf 8560036924712169029644) (lf 33539064487979) (lf 33539064487979)) (lf 778333) (lf 3178765)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656606) (lf 792724804620124198) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1990885) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 7822320286348798918672) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062946280693907620) (lf 116009483075620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 7674638261661448142890) (lf 1679437) (lf 1679437)) (lf 1067481769849749676)) (node (node (lf 26939175837705) (lf 138553498501216) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538661834773) (lf 882793497022201864) (lf 33538661834773) (lf 33538661834773)) (lf 123709085524113) (lf 16980598971)) (node (node (lf 1269787) (lf 9371954888128416448552) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 936825693676208140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1827019) (lf 3408159)) (node (node (lf 26940786663433) (lf 1062972116733624328) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581233) (lf 96767761154096) (lf 1581233) (lf 1581233)) (lf 15906709733) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 1062972117002059788) (lf 15637749897) (lf 15637749897)) (node (lf 1026937276696404100) (lf 936853186835775550) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911047)) (node (node (lf 11476885643) (lf 112161460944936) (lf 11476885643) (lf 11476885643)) (node (lf 7449436175) (lf 1004407181917274154) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898132676) (lf 855781789896507442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662515)) (node (node (lf 97317584773257) (lf 7084369466302363254814) (lf 97317584773257) (lf 97317584773257)) (node (lf 1499191) (lf 7674701293364533772296) (lf 1499191) (lf 1499191)) (lf 9003002018649834406084) (lf 14093884496544902398014)) (node (node (lf 8191210140627843072142) (lf 138550545711156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592311) (lf 801728704534691860) (lf 4362592311) (lf 4362592311)) (lf 14832804045) (lf 3195187))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 116008409333780) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 6494019616045590200356) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763)) (node (node (lf 918813498284261508) (lf 1474612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390276241) (lf 122607358148656) (lf 97318390276241) (lf 97318390276241)) (lf 8781650092566125297862) (lf 134705544077493)) (node (node (lf 7748434236364146507923) (lf 7527091329569755938856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510069) (lf 87970325954572) (lf 12953510069) (lf 12953510069)) (lf 1728663) (lf 139654889996480)) (node (node (lf 10773348927599102173188) (lf 113262583201856) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115691405495) (lf 747687708834709540) (lf 106115691405495) (lf 106115691405495)) (lf 193520556818512) (lf 3375425))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 116012436684880) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 1098968476816998436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429720636300764741676)) (node (node (lf 7600770206283894702214) (lf 116561118134336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945179827) (lf 6493884492663606050824) (lf 133602945179827) (lf 133602945179827)) (lf 12396576851988690042896) (lf 16577781943)) (node (node (lf 450583) (lf 9298059825442386935848) (lf 450583) (lf 450583)) (node (lf 105015911276715) (lf 7231889365801174908940) (lf 105015911276715) (lf 105015911276715)) (lf 761883) (lf 3522833)) (node (node (lf 100616656707719) (lf 116009215262728) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 1071947981517602854) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 133056612319460) (lf 3359055))) (node (node (node (lf 756683911430455428) (lf 113259361976336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062946280693858444) (lf 1044957720103157796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132458639373) (lf 882798990016872490) (lf 51132458639373) (lf 51132458639373)) (lf 8523735119)) (node (node (lf 10035389090457605750792) (lf 139654889193596) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412501) (lf 6493992579054663139336) (lf 64324987412501) (lf 64324987412501)) (lf 1008921229322158224) (lf 16846315707)) (node (node (lf 10671579275) (lf 98967589650476) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 8707718963693170966540) (lf 33539064504365) (lf 33539064504365)) (lf 2056403) (lf 3178789)) (node (node (lf 57727649128485) (lf 116009215295500) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 1044931881311469616) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380184383498) (lf 1004392886386851854) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13893181639) (lf 1098982773421408318) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902)) (node (node (lf 42334217707533) (lf 138549740404776) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600015) (lf 1004417077522071594) (lf 7449600015) (lf 7449600015)) (node (lf 8707854107422429315212) (lf 1062953972912341052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 7600923336363444011038) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11437512784544503480342) (lf 8707800026287440527368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 9003002017000365523092) (lf 17114816703)) (node (node (lf 123708011454623) (lf 9371873831031705026614) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 1098966279941685268) (lf 8523358271) (lf 8523358271)) (lf 794719) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 122606553661476) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101532526851584983048) (lf 8560054952304818077732) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 15906726091)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (node (lf 105564995944616) (lf 1071979318672736304) (lf 105564995944616) (lf 105564995944616)) (lf 8781650092016033906830) (lf 1103514964915290292)) (node (node (lf 10182981059645083369476) (lf 9371765736944066543656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565331554472) (lf 6493992581253686394892) (lf 105565331554472) (lf 105565331554472)) (lf 2023623) (lf 3187075)) (node (node (lf 99517145063557) (lf 113263120072776) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117023) (lf 90170691387428) (lf 140200686117023) (lf 140200686117023)) (lf 15101206689) (lf 3506497))) (node (node (node (lf 13356032135) (lf 6715371526736136437776) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 129757338665068) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7674638259462424887334) (lf 1663051) (lf 1663051)) (lf 139104127639725)) (node (node (lf 927828394254614662) (lf 116561923440716) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213631667) (lf 720654014831771656) (lf 133603213631667) (lf 133603213631667)) (lf 123709085573325) (lf 25233899624)) (node (node (lf 10671546503) (lf 8265069178910537269288) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 9002776796880513089548) (lf 138001528610987) (lf 138001528610987)) (lf 614427) (lf 3293461)) (node (node (lf 126456052383911) (lf 950352988990685192) (lf 126456052383911) (lf 126456052383911)) (node (lf 175926223011888) (lf 855777398426681386) (lf 175926223011888) (lf 175926223011888)) (lf 7047258181) (lf 3293521))) (node (node (node (lf 900812294115631238) (lf 138548129792016) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7449485355) (lf 1004396186532397094) (lf 7449485355) (lf 7449485355)) (node (lf 114912724082829) (lf 1071950177185005610) (lf 114912724082829) (lf 114912724082829)) (lf 139654017663206)) (node (node (lf 114908697059469) (lf 7379454321087469649950) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 6494001586253917896712) (lf 64324987297813) (lf 64324987297813)) (lf 1745107) (lf 14020088513050675347548)) (node (node (lf 837756402512576650) (lf 102266124582956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311925) (lf 792721504877281294) (lf 68723839311925) (lf 68723839311925)) (lf 2056347) (lf 3309861)) (node (node (lf 11342766245) (lf 1004393985764278284) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 97867272781874) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3539297))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 116007872462860) (lf 11879653541) (lf 11879653541)) (node (lf 125908377247941) (lf 107762877497404) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567)) (node (node (lf 2885804043) (lf 123155906297886) (lf 2885804043) (lf 2885804043)) (node (lf 7449600049) (lf 1071979318001647654) (lf 7449600049) (lf 7449600049)) (node (lf 114912724033677) (lf 936845484885508144) (lf 114912724033677) (lf 114912724033677)) (lf 1990771)) (node (node (lf 114910844559503) (lf 9297915704756752678942) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573477) (lf 7674638242969750470664) (lf 134702322573477) (lf 134702322573477)) (lf 12544308438262509879364) (lf 16980599021)) (node (node (lf 10551960982613777367054) (lf 7822257255745224917044) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11658900734477227950124) (lf 765690006005432334) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 8389402717) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575370) (lf 1004407180038225934) (lf 128654404575370) (lf 128654404575370)) (node (lf 15503777927) (lf 1071971071261786192) (lf 15503777927) (lf 15503777927)) (lf 128108474212521)) (node (node (lf 112709673787531) (lf 100067638165556) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 1071972721200316458) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 1044949469739221052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461)) (node (node (lf 3422724115) (lf 138549069316126) (lf 3422724115) (lf 3422724115)) (node (lf 12819292327) (lf 6272559594774731063308) (lf 12819292327) (lf 12819292327)) (lf 1777875) (lf 17114833121)) (node (node (lf 1008911880453079184) (lf 109963645616186) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4228341791) (lf 6494019607249497178132) (lf 4228341791) (lf 4228341791)) (lf 1827023) (lf 3391803))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 116010289201200) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 8707655926492527198244) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155)) (node (node (lf 87420906365067) (lf 105565599039546) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 1044957721847988286) (lf 1466419) (lf 1466419)) (lf 53331750412361) (lf 974951)) (node (node (lf 116560313360530) (lf 9297996775047603634216) (lf 116560313360530) (lf 116560313360530)) (node (lf 1531963) (lf 8560027917512914272268) (lf 1531963) (lf 1531963)) (lf 14564368585) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 138552156323916) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 864796144299327646) (lf 1062939682751217700) (lf 864796144299327646) (lf 864796144299327646)) (lf 1594336947366314084) (lf 3227973))) (node (node (node (lf 4899282953) (lf 7527082309176361648144) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577741) (lf 1004396186398179364) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 792726996932493354) (lf 15772278987) (lf 15772278987)) (lf 139104127393965)) (node (node (lf 26939175854089) (lf 1736788) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620322962) (lf 792721504474628104) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 123709085556937) (lf 8389615675)) (node (node (lf 153933104447496) (lf 9371900844932887904296) (lf 153933104447496) (lf 153933104447496)) (node (lf 1126004372998078618) (lf 9002803818478277361676) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1810635) (lf 3490073)) (node (node (lf 26940786663461) (lf 936823495659749384) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 1071950180540858410) (lf 12953575601) (lf 12953575601)) (lf 7852564549) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 1004410478438940684) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276964864197) (lf 130852622024764) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577798375)) (node (node (lf 13624254603) (lf 98967321215016) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 116009885728810) (lf 7449436199) (lf 7449436199)) (node (lf 130306960629957) (lf 8707718983484380266544) (lf 130306960629957) (lf 130306960629957)) (lf 8255332403)) (node (node (lf 97317584773261) (lf 94568603549726) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443154581) (lf 882780298319200264) (lf 16443154581) (lf 16443154581)) (lf 119311307415701) (lf 1139548161054703836)) (node (node (lf 8191075032088930599054) (lf 112162266251316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 747685509006147604) (lf 4362592315) (lf 4362592315)) (lf 15101305045) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 950349691261059092) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 6494001601647080685604) (lf 40136939708425) (lf 40136939708425)) (lf 128108407095464)) (node (node (lf 112711552868493) (lf 112162266251316) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 1004400585250062384) (lf 26941055115281) (lf 26941055115281)) (lf 113813078204559) (lf 139104664461525)) (node (node (lf 12013707411) (lf 7822230227550390878248) (lf 12013707411) (lf 12013707411)) (node (lf 16577388711) (lf 738678309214519308) (lf 16577388711) (lf 16577388711)) (lf 1777815) (lf 17047716064)) (node (node (lf 10773132750418941878276) (lf 9298167921729048674362) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341879) (lf 9002812830075578630164) (lf 8523341879) (lf 8523341879)) (lf 1585320401457348688) (lf 3277117))) (node (node (node (lf 10134560903) (lf 102264245534736) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 116011228725310) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035209) (lf 936838887815741476) (lf 128107132035209) (lf 128107132035209)) (lf 68726792478797)) (node (node (lf 113810124955787) (lf 1523770) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920813158069854226) (lf 1099008066416705644) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 44535388905489) (lf 16577880247)) (node (node (lf 1237015) (lf 7822320299542938452008) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 6494019602851450667020) (lf 34638576115755) (lf 34638576115755)) (lf 761939) (lf 3244301)) (node (node (lf 3691323431) (lf 116009886015530) (lf 3691323431) (lf 3691323431)) (node (lf 1581121) (lf 855775199403425830) (lf 1581121) (lf 1581121)) (lf 1925351) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 109960827043856) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707655931444491223180) (lf 122606552842276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 8707655929791062081578) (lf 42336231399437) (lf 42336231399437)) (lf 1135037413930401964)) (node (node (lf 44531361882121) (lf 139653010145376) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 936836692550746120) (lf 64325524299827) (lf 64325524299827)) (lf 1008921229322191048) (lf 17114816755)) (node (node (lf 2080595987) (lf 138549740404776) (lf 2080595987) (lf 2080595987)) (node (lf 35738222026805) (lf 1044912086343712780) (lf 35738222026805) (lf 35738222026805)) (lf 2056415) (lf 3440927)) (node (node (lf 57727649128487) (lf 1071979315988381704) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581217) (lf 855780696961564720) (lf 1581217) (lf 1581217)) (lf 16443580645) (lf 3318163)))) (node (node (node (node (lf 80273610948740) (lf 3228021) (lf 80273610948740) (lf 80273610948740)) (node (lf 8560081976655523119240) (lf 1071979316256817164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276964839556) (lf 1044939577892864062) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911015)) (node (node (lf 13624500363) (lf 113260972589096) (lf 13624500363) (lf 13624500363)) (node (lf 4228177935) (lf 950367284923760682) (lf 4228177935) (lf 4228177935)) (node (lf 8117504253868195217548) (lf 1098976173398392882) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880243)) (node (node (lf 114909770817673) (lf 9371765731446508404766) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638307680295) (lf 7674728314962298044424) (lf 34638307680295) (lf 34638307680295)) (lf 8117540287063797563540) (lf 14093884494345342271550)) (node (node (lf 8191210140077751713934) (lf 7084387493895012302902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 87970862825492) (lf 35738356211743) (lf 35738356211743)) (lf 16980353237) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 1062972117538930708) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 765702100633337892) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491)) (node (node (lf 918828891648401546) (lf 138550545711156) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 1004407182319927344) (lf 106114751766673) (lf 106114751766673)) (lf 8191291231262545068174) (lf 1135041812513980628)) (node (node (lf 1220629) (lf 7600878305864728363048) (lf 1220629) (lf 1220629)) (node (lf 12282405033) (lf 855771899526365196) (lf 12282405033) (lf 12282405033)) (lf 1827015) (lf 17047486656)) (node (node (lf 10773348927599370608644) (lf 123158187999296) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115691405471) (lf 765702107344224292) (lf 106115691405471) (lf 106115691405471)) (lf 123709890961569) (lf 3408193))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 127557510103144) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 8560226089090658467876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110016824868412175078228012)) (node (node (lf 927820697673220230) (lf 1572928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816485367955) (lf 630578718649188360) (lf 102816485367955) (lf 102816485367955)) (lf 12396644407632502259728) (lf 1144050111280365750)) (node (node (lf 3691241495) (lf 112161460944936) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 7674611223571009454092) (lf 105015911276699) (lf 105015911276699)) (lf 1007699) (lf 3178773)) (node (node (lf 127004935774343) (lf 122606285029384) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028284) (lf 792727003643379754) (lf 175926223028284) (lf 175926223028284)) (lf 1876069) (lf 3440975))) (node (node (node (lf 900799099506311300) (lf 123154966773776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288686631) (lf 1071979317867429924) (lf 3288686631) (lf 3288686631)) (node (lf 59928551661581) (lf 936842186350624810) (lf 59928551661581) (lf 59928551661581)) (lf 140203773485263)) (node (node (lf 79724190736521) (lf 6715371534432717832222) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661720085) (lf 738665109706276872) (lf 33538661720085) (lf 33538661720085)) (lf 1008921229187940496) (lf 16846250171)) (node (node (lf 12550660251) (lf 9297969755648862617644) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860085) (lf 738678309348737038) (lf 68723570860085) (lf 68723570860085)) (lf 1728667) (lf 3195173)) (node (node (lf 57727112224777) (lf 122606285062156) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940561512800755716) (lf 1062946279820984368) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906676933) (lf 3473761)))) (node (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 1004393985898496014) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503794375) (lf 936856485370658884) (lf 15503794375) (lf 15503794375)) (lf 1908841)) (node (node (lf 9887652990688889487364) (lf 139649252048936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567661961230) (lf 1044951123436044330) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8707854109071898083468) (lf 1071961172301299772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679253)) (node (node (lf 7674638256168252833928) (lf 9371810767442782191646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292339) (lf 8781587002582412951560) (lf 12819292339) (lf 12819292339)) (lf 974919) (lf 17114783983)) (node (node (lf 123708011454609) (lf 9298167919530025418806) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956063) (lf 6567779561946705330196) (lf 69823350956063) (lf 69823350956063)) (lf 778319) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 116009618112550) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147973) (lf 8707628904894762926116) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059)) (node (node (lf 2080514063) (lf 123157516910646) (lf 2080514063) (lf 2080514063)) (node (lf 97318323159184) (lf 122608297689148) (lf 97318323159184) (lf 97318323159184)) (lf 1712209) (lf 1135041811574325428)) (node (node (lf 117110136283283) (lf 7527109343968265453608) (lf 117110136283283) (lf 117110136283283)) (node (lf 12886393012) (lf 738667308729532428) (lf 12886393012) (lf 12886393012)) (lf 1630359) (lf 3219847)) (node (node (lf 99517413499013) (lf 123158724870216) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911309471) (lf 855774099891798052) (lf 105015911309471) (lf 105015911309471)) (lf 8302034753247350751392) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 6862945479326081286160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 130856044986478) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 8560081975002093977638) (lf 5302231115) (lf 5302231115)) (lf 130307900154029)) (node (node (lf 1187857) (lf 1671244) (lf 1187857) (lf 1187857)) (node (lf 837769598330101906) (lf 7674485120582419595272) (lf 837769598330101906) (lf 837769598330101906)) (lf 114912858316945) (lf 25233883240)) (node (node (lf 12282224791) (lf 113260972589096) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 792710504258076684) (lf 102816351084699) (lf 102816351084699)) (lf 1007643) (lf 3375385)) (node (node (lf 126455112851590) (lf 1004396184519131144) (lf 126455112851590) (lf 126455112851590)) (node (lf 12953575601) (lf 882798996190953514) (lf 12953575601) (lf 12953575601)) (lf 7047258149) (lf 3375445))) (node (node (node (lf 900812294115631236) (lf 92369580261406) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228259879) (lf 1004399485067329574) (lf 4228259879) (lf 4228259879)) (node (lf 130305886871749) (lf 1098971775351881770) (lf 130305886871749) (lf 130305886871749)) (lf 131407344877774)) (node (node (lf 88520417992841) (lf 7527028273677414498334) (lf 88520417992841) (lf 88520417992841)) (node (lf 12148170917) (lf 7674593206973476683784) (lf 12148170917) (lf 12148170917)) (lf 1990867) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 9371783753541599313964) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 855771899660582926) (lf 68723839311917) (lf 68723839311917)) (lf 9224371956932425629850) (lf 3326245)) (node (node (lf 11879653543) (lf 950352989259120652) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 855781796473192498) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p22787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c26a9c5030a0a105c58b4d5180b2150a288c25f0a21353e02e85429a9b34145908b11163a1bec2f086589a970fec35487c91a93203c40c4d4588da02d26a1c05703bd34e63ab8b0705060a0458f8adf1a6702443414d2b83b6077400885cf04553416288880d04ba17f412f8d05061a0722682cad9163a0cc402081bf162e126423b88ae901b17f418681c48a232c143ab8b0719d609ec288805715bd14465828757160e33ac13e81df0c2e2c7a198c2e906620d1c2888d05045a34ac0e4800f1a662c8469c8d1104be20345854d3385d214446a14d2b9a0a08b428885f91a89341628882e90eae2c1c0e281c30bf200e458e8d491a0920366958b048a232c4469985108e8b1d144064d3386620d1c1748757160e352c0978ae105f62c8434a81fd1a660b826a5c331068e0ba43ab8b0705be07f46994d0f905a1e02198c2e90eae2c1c6878331045a07140e185f900722c746a4c24d15b10cc61748d0f0eae35242fc81c50392097c007803d16222b8417d82ed16422c2c34a833105c535266878d449a8f01042ff81c89a0b34e459082e90eae2c1c0e281c30b92002c01e8ae105ea3414585832103c5351669c8b2105d2350e3ab8b0716220bbc17d8b0b15c200f40e485cd195a0c84699c31f1a6534e658e82e90eae2c1c2fe81c9001e006401c8041007a2b6458b8ae11a7218d45828b1105da2c2c34a8d1105c60d541908d339a662c526a0c60d0c5534e658e85e308ee17f432a880b0e821f1c1fd850316220bb467e8b0a9a1f343c288c51116153376404865508da11dc66e8b168a230ba469c8b1516220bbc59085111a7f0f8c19f45119a722c541748757160e27944f48b1105da2b840fe820f06520cac01e8aff05060a0458f8adf029a1444289854308aa34f602c84b30c2a10a269dc6690c7b18ec31e857e86632c145838ceb04f20cc458a4d0f9a1e2b84097803d05d2050a69cc757160e07f4699c27f15fd343e1748757160e343c5828b1105f62c840fe8aff1a6634de1aa8d3584fe2c52699c69516221d5c58382e1063e0ce458a83d1118d34c61248b109a5f1a5435c4d2d8df21ae2687c2190eae07f467547578eae343a695c34d1621127e0fd8d2b038e17242e5849e9a57002c00681df0b9e089a694c6130c55349e31f82269a4b340c58a4d07824e0b2a681c28b160a0a6414b8d028ebb1d746834d23808217fc2094d218e461cda68fc0410bfe105268bc3550d051d7668b8aee8e871d0c3ae4d1d8c7e19b268bc1030581345618a81dc893f077c00882268933127c2b384988eaf09941318257163a2c4456c8b051a2a345c58b85ff0eae081c0e44d1b802605223abcd17162e17fc1328b1d1622098c56c8257160a345431a822d05d20c2c570875705fe2c2a3a8c7ef0ea11d5e0118085069a049c10e87890e7a1d343ab80a1027a11b428184169a2f098c56c8257160a02141328b1d0c6a2c4411685e308ee009c68b8d1b16160d3410e87890e7a1d340504d1b804e0c141838ae11642141405083fb0e9e346640e87c69a2f098c56c802704ca2c7423b85e31622095c5828d15010a18d41168207039217342fe8b210df6195c404880b0e7a1d043c487c7043a0fec1a3834d0a0a2c2c6848ae09a2b021431a822d001e006402081bf007a2c5c57085e308ee02843a6874f0e7a1d043c487c7043a0fec1a3834d0a0a2c2c5908d118d2a0b92687c2071a1a2c5c687800d003200f45708d11038a0ba417f830d16162c8458881270d161414689c13d0eae1cf43c982d1068e0d341118b049a2300f4570803915b2006400685cb0bae17e42fe8b1d164211dc28283fb0f8e1d043a78227160a021412080a09a1f081c6868b170386071c174830b05fe0c342e585d70bf22b845858b2116222c7409385050d161bec35488130e7a1e4c1688347069a08945824d0d808217fc0e34d0b903a1de2684c12f05c9341e1468ade9a0b2bfc1508ceb05020a0c681cadf163e34060488cff8c8a089a338c58f0a8a16fa337c66f0b9619c2661c83b0ed5036e3068cc281b3036400880da99fb1a5418386bc99f70c0c18f833e99f32be458882f715c1133e67c84cf10e2130443a4cf990de26ec26289bc899f133c26489c2963300b41fd83f7163210d42828ae096332c8421a8b1899ef025c2bf4cf5812233ce31f822a99e3185c31c868499df0f6c676c823104a1ee2675caff160e09dc5824ce98b4a152427685be8c5f18bc2e4862c99cf169427e85450a852bee0f781e715f511260468259016510fe224843f0a853396322867e9417282c506854299c71bdc37a85d499c333140cb8cdf82ea005a22dc60903a5115622d852b08a9337628985fb082d190e39087368c83190c320857e99b720cc3f04cd990661fca66bc5a7083a118426d84b689771694270841d0975335620e85a509c212da669c6ed0e1d1a0e322822a8d031a0c2e7868099a3168c0a88187199f05a4666c76b10761d7a665c5a302e21ba40c28cc98e2a0d963b887fb10850d8e1b2857d06c5331e31a8652998b05640b98196998717bc3144cc186de0f5a65fc65b0cc2175265ec65d0cc6175265dc177032132e61648318996f0e5c659454d89f615342844cb58b3a160c2d94cb382ae060a658c5850b3a13442d7408f8116023c2bf4caf8b9600f40e54cad825e0b8a655c0370169) (ReplayFast.packedGroup 6 0xb9c56f83150096074a318cad9160a021404f80df160a0a2c58a85c187be0b0a003cad907920c045708b1105aa048c57c8303164217a41748029036e1dec407875b0ef220743d6874f10161dd441687810fda15842368007013e037c2e08b05051e0a2c58f8b150c720f7c13982ba8b8318fc58e86fb07120f3c16140078b96048c57c80290006001c042813d160a140c2828645162e2c7c20b860b001e074c18a82e68ac318c40918af90bd202840428b050c7e17021e4c30115c20b540918af906062c842f482e9005206dc3bd880f0eb61dd441687ff0fda079410981ff066e2c6c57f82e70c12003c090813d079218c434f85c68793141458b85030c12048c57c85e9005206dc3bc881d0e9e1ddc41788030f06028423684110856188a16ac12315f20c0c59085e905d20c045708029036e1de440e874f16221fb42e685d30d0e26340f2821303fe2c6c57f89e3163a0b5437c86690cd611b412d8267102d0b563f682e906022b845888303164217342e98687131a07941098b1b03fe2bfc4f18b1d02462be42f48029036e1de440e833b05aa1dec40788190f5a1d3c354856115b20e1c3c180a108da19b412d8b0506962c541e4828f0e462c7a3c1c081010a1e0a2b0c5050ac1278e0918af90bd200a40db8779103a202c304877b101e20643bb882f10061bec35485030a0a278c58b49e784b208a24f1c6230cb210ac236840e931b1fb416a83ed068524ce21080169037027c06f82c2902f2b645828085014120562e885cd0c55204e58b88098a0a0fe23f6cb070fda2024190881303c6185c58f827d160a0d541438b149027015c56f827b160a0d541428b1490131fb41908b071012004400a81e30ba20b9a404c80903c6004c02b82e715be174c13d87829013173c30b822b163e09f458247ed960e2bfc1408ceb050609fc56f8b1f162a024468b47c78bd20be40d84561962e00ec2b04795812208aa329c6330ca51e0e1158b048eb3151c2a14757807e144c0a5473f80ba078239ec2e902462be45888cf905d60be45858b2106421a54656473b8c7219aa194c17b02f2005a091c12303fa0ca43ab8cea8b8b04bc0a145c1963a1bec32b435d9076207a004c73b00110d6e0bc836686530ca41a3835d0c8a08ac09181fd15fe02441ad44b38d2a2c82194c35d06522c2c09181fd15fe12cc1ad45b78bf219aa259c12303fa2bfc3ab8b07012234dc3414329824607f457f835d06520d6a1aec757160e048c0fe8aff05062c7a1adc757160e0a0456f4329824607f457f8329062e2c5418a83e30e460f34198c18d15dd0ca61948123041e2c6c0fe8aff0c121d640f28331059a341c16585c10b8a1a2c5708005164200f418881d30bfa072c3c0825f04ba1cf458e8cdd15b10ca609181fd15fe1d5c5838d35024607940fe8aff041e2c6c3ca873f0f061d5c58389e513d21f1c18a833906520cac22d8d3905020a0c022835d06b60efc56f8b1f0122191406980dd044e12c4259825d0afe150c08f85b703491f1e09181fd15fe1d5c583828105062b7c58f80910c8a089c0dc8d3e8f270f3c19f4759845a1d5c5838b11049208c41258ad9160a1d0658e808d1a4d1a2640a882f100515862818505162e1446248841688eb151c28c446f891e11fc2bf41238eae2c1c091822d08de071c01c8d3115b111be0918757160e17e458e824b1621048e6828b211622202400780190072010401e8ad9162e2b8409186fb163a17e45888d0516422024007801900722b640208b17007a2b8409186fb163a11d43458b0b05fe11ba23ac809007a2b846828b2100822c5c2828b11003200341988475037e0bfc58581271a2511d65888d0516422024007801900722b640208b17007a2b8409186fb163a11be28881c4824b20b43c941238a0a179c1988757160e279c4f1812307120e1c1e88347162a04943a1812716160bfc18f82de824b1a1c3458b0b05fe0c7c17141238a0a179c3d687410eb21f1c40b813d07f61aa4091812508ea11bc34485610fda1da60b487478e8e1da2404cd0516422c444c68b1d0df617846ab8ae10662279449988090b8a1a2c58582ff1a8e072458b85f30a0a00ac58d865310161d043e383f90c4224bc2cb851c901334145908b11131a2c7437d85e11aae2b84198880916160bfc6a381c3162e14140158d4b0d5211dc40b8ad90e8209744058cc7160920264c689331a0a2c845888b1d0df617846ab8ae10662049c404873d0f260b44167834706920c5458a83e3102617cc58d8d15163e1c8c1e4481396220cc46ab8ae1024e202439e879305a20d345828d051642263458e86fb0bc2071c12e8ad900461d0c2818505162e105c2cc870f0af2126a3a1c6a9027a1d0c40d48099a0a2c84588898d163a1bec2f08d5715c20cc440488130d52140c2828b170bfe105c2368d4c931b17e428881c69267355c5708b111a0a2c841988757160e2c742f086fb1ab22c6c499898312de0bfc0e081ef16162bfc34581271a2a2c7c4c687930e7a202440986590d5211b46a9498d8c2e0cc44c64d158c66180c68a4d599a0a2c845888b1d0df617842f981c90c560bfc300860d16162c7c34586331a2b194c2e38809105a1ffa4c6cd15059d24ce30f83311a8e24cc22a898c9aaf0c2c6a381c90be62c6c22a8d56931b18844c64d5786160cc46aac98b0c42)) (q (ReplayFast.packedGroup 6 0x1a7e3fd87708d0f1b64338c7f90ff620a232bc3d70c771dac31bc83b0f6918d62d286708ac300b40d9450f8b2a0ff428b44b3811a33fa1e4c61b0c32150a19ec6450cf90cc630d873e85ab174c09982e4858b00dc05c421d905208063fd8766824717b431540bb8bde18aa04ac0950afd02de05b800d0175048631f8224814317ec35c40878c2608046a1408581a601542a140818ef60e14025c80f0f5d01160c683c6800f163c28c40038122089a000c7ed07da2c44000832115fe0c7c58a800705b60b7416983150fda048c57c800305162c14022822d102609443a08ad8808b0a2c582812319f22c441a3804b0eea1de4416881d0f021eb40228b211a06096c58e86fb070d01161a3812315f2048458d81eb0c12074c681804504b2087c00b8043070e17ec696404b82462be4570802905aa1a1a001c00106422bfc18f8b150fda000c025825b0791012e000832115fe0c7c692400380020c8457f831f162a340c0918af9000e00041698323063e0b6c1908aff163a02043058ad9004a2c541458b050efa1fbc3e585e5064a27944f4821f052e2b7c001850300962c5c01f850f1aa2005a001c12315f2000418a8b1104a202043ba882d06422bfc18f8b150f020a2c5828007043e1fb416982db0c162b643bc881d0e9e000c23b8b17007e346c00b400382462be401280a10146000c06f808503a6079416140858c122c6c10982c28103048c57c8001000e0b6c1698081004a182c56c40819622048c57c82510bca000400382d3036607941a2404b88ee0fea000c12315f2021458e800104a22c42000cb1102462be40008ad9004a021458e85610c762c842f48007068e12cc37d81b70ef220743d683868003021458e812315f2158431d8b210bd2001c1a387ed058a09645888b0509661bec31a8001036e1dd43bc882d103a1e24405821d0cae012c040808708da2c5456f80fb016a002c19880d28003021458e87ed058a096458286350ac218ec5908b110df612cc0918af90bd2001c1a3800100520874570878b0f120c0440e882d0ef21eac0d8838503ca0f3c19e42c5810a2c742b0863b1642048c57c82c5003200b40148b1715c20c0465685cd0d322c4425986fb12ee1c3c2cc8597082d0b162b0869f010a2c740918af90ac218ec59085e9000e0d1c3f681b70ef21df440e87ef0f5a1f2c31b8b05011a2c4437d8385079e2bbc08782c5089202dc109803b006e1cf231bc775105a1e240428b1d000e0d1c3f68635043a012c0438b1515be0f7c07d82c0810b001c3f680850c6e0d7c1ab8b0500962c5231dc30306b31a54171404b85220a2c0258adf00ae2bfa042c561000e0d1c3f6812315f218ec379869906c21bb41ac82e316222c1458a82e906020c0c11b8ae1164200a42f481b70ef21df440e87ef0e9e1eb43e58293163e206c1338ad9010a0e0c145804b079e205c33e81d715fd206e0918af9164217a4335866f0bee17b439ec46d162e2c6458d46378ac21fb40918af913ca27a431b846d08de120c58b8ad90bd600b404288130e7920663f787ca9027048c57c824f16211cf60918af901421d3c40e8779036e1a7e2598b10810b02040428b0504b6349a31bc007068e1fb40918af90d3e08b412d826706d22c1456c83df004a021439e821d0c6e2c7c4098b1b05aa1de440e874f102e07fc15a8aff051a2b7c577818d034112ce0918af905d20be425982e2902f048c57c802510361fb2409c7ed04261e0e2f68d408e7b048c57c80250f1620743bc82d516361e0c17483030e791e0e3f682130ac22054171469f93ca27a434f863f044e025c2bf870d0cdd1d7668787748d3f2c1400387ed06d20f7c34f875d15fd1cf659085e9036d1a7e1ef81ff05790b560918af90bbe06dc0d9873d05a918c605c84838906124c2bf4561800e0b5c3f6833f06820f7c0ff82b3162a340c57f42d583d62bfa025c28b15fe07fc0ed40078fda0fb416a832115fe0c7c58a800700962c842b08d1080972c4400387ed0c62012c343cb1b0243084c1a2404b82462be41908aff063e2c5418a8121000e1fb40f587c700960b942b0c0150ac118c61f687ec8c5b04bc305c037028515861458299160a1a0c58f404b8ba6048c57c8775105a1e042b08b1b03d6116c025828b15be1e5458245618ba21734109862a87930a2c58242d5800e0cfa090c12315f21fb40908b05046e2c42090cb1102462be4127825102422b62003c7ed02462be45888007049e08dc1288ad9160a048658e808d0c7e279a003c30316420c045708b110fda0b54003812105ce0c7c1908b1515fe0a2c5828259011a088a090c12315f217a41748029036e1de440e880b002a003c577810f089202cc05a8b0504ce11b458e86fb0c6a195a003c2d502462be41818b210bd20ba41808ae1005206dc3be87ef0f961dec407875b0ef220743a7880b162227944f48ad90792182c57f800703d62c6c31682e7001e0484098813d0a06141458b85610be2105421f860f0ba915862e5856108da105a316c12315f20c0c59085e906022b8401489e513d20c8c192862f085610fc409460b86420b9c00981da800f2b641e4830115c20b540918af906062c842f482e9005206dc3bc881d0e9e1dd441687810fda27a400386310d0e1804304860b16362c7c672822b08d2024425b841d0c591a1e11580150122) (q (ReplayFast.packedGroup 6 0x129209ac159026936be21987e69b4317c42094d9381fe01bc4034d838d42369a670c0410bfe072a665ccc315f71fc42da483b88be128a419c03f082520be23084b6905b00c401a8516904b00f428d415b82b6005a411c59f1b5d207627e8d92901f161c6d047cb8b3a1f2a403c5ab19c11ffe3658d828ff70eac66545618bd61582329c5d90ca51fbe0f68afa830b168c0c245b58b3a16d2285c4fb0a1512962cf84a48a1313ec284450789f6141a38ac5a10e2906062d18180830f168c0c347138b421c4a38cc5a10e3112ae2cf84aa8953167c25444a38b3e128a253c59f094d1fae3fd87ea8e9320743a447c5905e1f123bbc82f0eed149641285248fd3209441147d190661f423d2c83b0f491ece3d988068f9b1ecc3e647dd8fde1f723a5c7ef0e951d6e407875a8b8f20b42e34009905a00222e3c7ff0b8d14963f485248fd71fac2924d718dd205c46b84db382ae060e2d181828b6316742d8413186061a54098832305c52c1e2a38595160d1c5e2d08716996f168c65b4cd98b4a336267ec5fd19f936c630b8ce48d3713fc34d41358a0204d22dfc5a50b7d147627e851c8a2f13f428b451b89fa146a25bc5a7096d12e62d384b8896b169c25a44bd8b4e12f2392c5a90e4906562d58194831f16ac0c741918b5606420c9c5ab0325139e2a484e69ad70efc6b54b198d9a2c6224fc257093d33162d58cc4832f16ac0cb441f883e150a6d7c1810aba12926c8c41d09c611622d7c59d02d2331c2d74d3f996a1da63b487fc963f054458f48279a6e1b62408c3c510791fe62c386e30d8a36823e7c15506391db609d8d90887b188421e47678b4e10742a14765875e205a3b1cd3f0ed916ce03083f308a5139e2d2859109ce16fa28ac59d0b661fe43fa87fb104a20a43b18d76887b13f403388270a46147c0b487650ece20443fd87cf105210f436f83f30d3a14526d6c0c71b57032400b4d7780ce18846bb4da98b3a16ca6d3c6c90db13696373873c904f13f43108da30dba1484413882910221fec3e78767087a05ac1f981370a2d368e033862102d2087436e4da19aba1c026cfc5a302a2060a31bc63707b5367609b8b0a9b371ee41eb4d779aee05a26ccc6dd103e20e641d85a110721c523cbc81d0f2d35a633886dc8f4f1ba42d083a50d961c523b8cd690ee21e9a6b6c5a10dd21b1436e8d6d103d2c562d5841d09c62c526cbc6c90db935a637485a11ad1365605680169b27145458384030cd9364635287409aa3168c6a8476b8b460f6c3da87b9107620943b58823030635de29186dc9ac30e7c36285a302a235dc6b047738b461dca6c7c3631b1b05ec67f4d8b82a205926c4c17b08ca15fa68dc06302d132ce2d183b119651f062d18d1a8eab1f043aa47d590761f526c3c60d0cf5361637689e29b070ebc6ba4d818f361ed26bfcb210f712c1e27e8b068a1f13f42874d7d8816010a23ac4fd0b2e1acc23a4d078da6341c58b4d7b8f361fc26bcc34305a60d126bbc83b0f6a207c3af83db0dba07e40b44d75839e0c723c6c8110f19195e2d186569abb1b64418cd5d106118ee1c8815107ae18ec3c04aff8b460aac05f8aff07b135ce3c487b69a0f1bcc1e081771a0e35aa6b8c3ab199316846644d6f9a961b626b6c83b107235a209fc141027e005a6b5c5ab02be05dc0cb4d6987521c526b3c5970e1d3596230857e9ac71b6417d81648d0f32d43528686902f16742c386e3102d35863b588390306157c38a4d5f82ca087436c4d5d906620826adc6e70d460ddc3804cc99992060a6acc5690ad60d9a3f0c5ab0fc1355e1b983d69aa71c9c1e54d518306353631d83da907b15ac2b1883c9a97336c410473d8b3a161c39e479d86320d443ce8d3f90661e9a1aec35d06311e6e41d879a9a73208436c435d86ba1e6a69bc813103d1f9e41d87e70a4934d636686d10ba934c62af87e28f7f1f043df4d2d90821f6640887d89a4b01940b44d1b875a32ca68bc6a30db134563648cb89a27167436486e9074a205e38a88170b65341e68083689a0b0e341eb4cbb8b560f0c65d4d038d022982666c5a10d96333267cc5f3038933762d58cdc99d714e42a08cdd876e32ea003c4fd000d1dce2d981510ffa060c3e0877299b3164427585be999b0ebc38a479f904a1e7a663c7f5164320943b146578cae060a405c83310621c0a3e5c7b50f7a20ec3fd876b0ff2060c2aa85b287330e643e5880a8c6f18dc41c498d931a1daa58fc59d02e22b640c14b1d895a19fa58dc6f10dde175258cc4ff0dde1a6a58bc5a90de60f0c3924b15819a12da28cc4fd0b2a1462585c4fd0a312c1e1fe8514960b137c230849695ff1ef434f818495f317b43354ae189fa145256fc7fb0ff12b66666816480ff10842a1407d80fa002c03f49e98b4602fc0c349e785a60d8a4f2c6e706e61c024f1c2d306cd263641d87f092ef16ac1dd883d82be06423a0c4fb0e811e8e3e087a2906f32d41eb881b8ff21fec3de48178fe2204e41d88389017168436583990e291fb60bb85ab19760d9c0ac815f05c51f8e2d086cb07621c523f0c3bf02be32ea3e5c83910761ed41eb47af8dce168c0ab82c907460d443d388330eda060a3c5c41d08b11e2641988308f03168c1c8817103051de63f187fb106e1c023b8c83310791d0628481650e7f1f8441987608e7b1c042d98cd91061) (ReplayFast.packedGroup 6 0x3672287c547160e143c34e81371c6d3a0e1b1836702f6089a6cecda71b3a0592728c5450b1e36b434a8cad1ca138de3648e369d0317d435c4e6d8a8a163c69bcae11a6e2c2a728c6b90bf6145a6d6cb0b15c204bc69bc03f0285337e2b4856b06d11c4e36c8d370e2526166628985032e201c2bd8425096d261629f815d096e11a400b48e58af6065a400c5470a1d1b961408bd48d8f00dc01d8516894719d420d845f09461c62327ce651b5a16be73281950326057466f454d80de01ac00b442d8072394209cc8e5085a0cec09c88b28a13134c2a641398676239409c899088f71bec23d413983ca160c65a87f30fea336c3c487e9130a1a8436c85070a121b7c29186c30d8e04e43278435087216ba327c5dd0c46200440185c70f8a1b941fb864f0df926164c288e51cd9399e3118d398f661dfa4c2c8e5085a0cec4c288b29a270edc0bb8366996705dc0c94985867626144728990930b239419d8339130a239419d87291965032e21280cb096d32ce45c81550d92160c6898cb50fe2330c3cd8813196622a444086ed02ee0edc1b382c706320ebc45c48e591ca239c5ddc6a50b0604ec69c4b95972a399c17882ed17792e565ca8bfd05ee2eea71ac7a70f4638d273acda90fea1fa45908d629ccb05cc0ac81909bb31f341fb413582e604d23d7c17106ee1eba5cec3b7032526860ac8cdc91cb10b4732833b067223944d08155117d268609d86a507de37645ce8e75134139fe3118069100b1d2c4024e7d82e615fa73dc4ad09e539e601780b49cef130c253c45f094d39d639486ba885b0fbc2164e698d3a357a68acd151cd236ca3a0c13b0e8139ce34c82e29b8705746e1442d9cde399419d8339085928e60aa8151110510b6395872d0d76239c352813b147210b471dc6c90d8a2312216cde51c76162446188e102aa139c21688da9ce3152427684589adf1a846b74e6f867622d2736c33b116d35be6b785069a2b055c68a4e6b88d615fa734c69f0f41399e5cb82eb1719399619d81468e7b1a8c37383770e7934561d18d149cc7161c59147418b161d023bcc7790a11398606e84e501a5397637887248e0719443814cf584d633d413a4b238d462c8a72dce5b1cbe3974633824f169d397e117824504862d4272ec23704722d7a72dce5518822cf411e8c349cab395459d8249186d39661178247048631ea72bc2370476322272ac23304622cfa638cc8d16ce08f463847e58bfa072a3efc6db07660ea448946db875a0e841d7891a885b13ec21687df0fca336c3f387471042059c21986da95b3054456c8d9e9ca700fc20b454d80ca16ba217c7171a6e1b72216c4fb0a9a142c21781670ebe1d1c3f3882b085910be21784390fce207c36d4e478f3e20fc3d34e458aa636a2221c44d0886150a601ce45180505360a685b09c8b39141778e469ca317e413481ca9c9305540b24c03982239246014e4f8d8a38ea726c6a50b1237923f1c6e30d461f8a413c6a30e2b1b8c41387148ce31b6433885b093431b1436489a09c9700341134e4985d62f2a723c2f9177539165fe82f31779349e1308d269c8715542a98cc89c8300dc13a4e3f856609d271ec2210ba91e8e3d188449c771a842c58de49c731e9c41f8b2102c938de0aa8d5e9c6b0e9468a4d5d9b4e356e69b87a6964735746ad4add96462b740768b7c9c670e5c0ab87cb07ad053641c87f0828f053400781469c631a8436c4e2f807202ca716c091002d1bde1dd86f69b1b0b4c3798e130da60d8c6c687248b6f18fc2db4e2b811a089a698cd310fe138a618c879b0ebd10b621686da9b07360c3388cb493d30ecc4f44e278b0616c2712c1510dc6388e36283649c431a846e847658d961d92666c6e31999387e3248097044d38763d0879f0d3e386e41f8cb29b0b05dc6c24e198bf2189e01c81ca8c4b189431385d49c2f18e42ea4e1580c616ba709c2d31c231bcc1b34181818206042534e0f82e20e9c6cf4e0d80160782705c0631a7d1f363e6877e9c1319e433b85d49c0f17dc2094e058852150a701c7eb10513806292883e9bff174435c4dfd905237ee56f8da88d271a4c35c4df9811202ca6fbc6f30e4912d620e84b4882300ec2084df58af6126a6f9c5fb082937c620d883a9bdf015c0f1469b85ba1a6a6f6c461097917fe2ff84169bd730945e981eb17851fde3ec87f69bd3130c41d4db3874605c46d941818aba06026f3c3c5032137966b785089bc700ec20948239642208a6f0c58b02761a9c284407f8da60f143924077809a01da02ac05500fd37163718dc49bbf148c36c473f806a00bc24c416b8e7e05aa6eec4630ba9376e2af87149a63330c4098cb39a6232ca6ecc6a50276357a37bc17705a635ac1b383630dee000a1b2c0bf0766061c1b287148fc71f8c69b8da69baf372410e8d969bab05dc0cb4dd3802a050a411c76f0fae208a6e8cdc9043a369a6e2c3b11b8a1f8a6e7c6e91b9b1b1438a4d9d8d3a3672258c641096211aa6e5c6eb0e6d37260aa8168894b106c2524dc78bea19aa0adc16102b53716421869f030d128e69684a29b87056400b4dc18d8a1b8c38a4dbf8132005a6dec5fb0825352e6a585068d7f118425a46bb8d7e173435d4dbb8d42162c69cc5090e82336c2918d389b731b2427d86a10b16369c40f88210fce336c21785069b6f117c2524db58aba)))) (q (q (ReplayFast.packedGroup 6 0x21c550865311ff1be4397408785320a7453e80871445217e1498a0104ce2a9242ec22d0ac206bc0d8801f0052177c2f485e510ba21941338a0f13a227cc42f8a1890cb27b451b8acf1596217e289844a8ff7169c2d486810ff52176566826714251fee2d385ab142e2aa41488a2d0d0b03ec06c456d822215b43428a670b4e16a42d587fb056e03643408a1d052a29da3fdca6714d63b2c13e8a768fbf24e41e547498b5216ac3ef47358cbe175206ac08901a91a162d285ab034a28f22b6c11113f60964535856d1d8228741d5828914ed0eae2d385a9075515b612c85a70b5615b450e80d901f228f22b6ca63050229aa1d5c6451d9d05362d385a90c8a361a088c1b902220974766814d068e0eac2d485a712c616ac48480c513e20244760868313fa0a0c50b43ab8372044412e814d068e3b2429b85390b5214ec2d585290ada0eac50583e9079515b62d385a90b56240433a8681142d0536088825d1d9206e42d385370b5216942d58529029a25b44ae8903128a088433a80c5142e27c434280d90c1a03fc0828a1313a21164508843b12a105360888ecd04ba097c76481b90ada15bc2b8873506ce158c3a483b5029a16a42d287328e9316a42d583e907991cd650a8a090ade16a42d58563060e0d541698a190e1e283437d8973120e0ec449d456d8ada1cd44e885a7128216ac47c8749020a03144f847498b56169c42f80e701b227c239ac5a70b56045c42f8ed313e2024454e456d8b4e25042b685631422126c42e411182221cd47648271061a1d240888a19141228040dc81c1037e15c42b785630a520bfc185836b140a27cc585834d1286251c2828667082e283a3a4c5a90b4a1be41f787328e6b3b242d485a504ca1d241f887348e9315bc2b1814d861a1c3a088c1b90ae215bc2d282630e92053455a811105fe0dac557834d12890446131814d0e923b240dc87fb05fe2ad42d385710ade0dac557834d1da6250442f8111015e2ae442ec4c3127d1fee131814d1d92169c2d58a25060b03e406c414d9d9206e42d38ed5029a0c1447f8865126a217436287fb1272217c08880af01f224fc51484c3128124e62b8856f12c124de06c8a28926b219469888fe90cb169c2d4896310ca044405780f91272256a47fc5a70b56240442c8111015e03e449c88fe90bb169c42e8937022202bc07c89351273130c51443058372169444c414d9daa1d240dc8ed7029a0c1436287fa860b05c42d385a90b4a25b44b184cb060a24f449c87f1198606141c88335129524e62d485a50b6a25b2182c171074616a42d2896d0b4e270c4b1414d8372169c2b8856f0b5216942b18529029a25b44b1894909960dac1b482d3060a0c1c1c5893d1616055c7138966829b09a40dc85710ade16942b1814d128a0dac169830712721c3c0ab8dc512d5053613481b904f2169c2b8856f029a148c365818719861fc440b8941126e2586169836a902f132c2da414d8b4e205c4a084cb12c2251c2c386e3029925862d38941099615bc2b1870f0d66250c2c189c30abe053240bc5a70ae215bc2b1852906d60b4c18283070e1e2c2c40b89611276259426581571c4f389c4c681869daf16ac0dc887e9dab09ec3a44ed38b4e16ac47c80c112813b3e30b86848e933b243a48ece9da30a0453e49598b4e030c4af474992b21d2451947878c461ecc3c34a9d809a03523a4c22d0b4a16ac0d281a3079e037c0848111015e03e44ef8a9d1446011c00e82b10f221d24034842b086e348c54c4959952209a455281b90b4e15bc2d285ab0ac60c440d18aad0e1e044405786fb153a25ac4b084c312b13b3e7668a8b04c62802766c25704ba280a764c1b913ee09741318a45149209f45308ec914913b2e2d385a90d013b2613d827714362904763c6171a853b1601281ae9d83169c2d58ec09d87169c2d58279050a2aa45168ec18122015c06e4ebf956e2a2c1498abc921b0ea41d9890c9d7b007c0d94ebb80ba015c25b4eb98c7e096c0014ccb8c06177c7338cca963b18e430b8b1c999700940d949c38182132c6658184937b26f44dd84c7138526f626184cd13792db60278b6c8897112c2f8803508293ade02b8e429d6b057c1dd81990329210e4218adf0b613ace5af8c4104a63222617c2250456023413a4afd806a17c4225841295eb097401c80b88e271b143894af395ea07d40f781f915e52bd657a81f703d62bf257acc2f15e93ac62fe830d0d792db6018807a968b2d14627823916d92d1611e823716892d5e63b8b57049e30ea752ceb11d4a2d4411d8b3e9d4b09047524eb196e2314c11c8c7a9d5f3abc11e824f187d3abe5ad823716913ab6005801302892dd67568eaf190208f45ba4eaf847e09545a94ead993a31cc1208b689d5717e40e34b2d805200b40128b2c9d5317f40e24ea7966208dc5974ea584a630da751c13906813a863228224985f07c46174e9f8742073c5e74e9d8412070a047c08f0d8e02ca74dc5f9038937be30b8dee8c1f183c36b4e9988a208542294e97826e200274ac3bd0c9d033e06880cf002d3a4e01d808901693a4604680b49d1f134c03285b5198e3722746c03d0a393a2e01e80410a2d35a66b485b09d1317442e9867f0e493a1e30686291d0b172c33f4e4383c61b4430b87249c6f1ecc3114d3182ae1b241d88e431a6236a26cec7e91642) (q (ReplayFast.packedGroup 6 0x3b1214ec069050b1d2c3be427f879e096213bc4a110e905be30981228253079451e81e703ea29040948a58829b184c0f041298c2601440f04005800a07942d485ab053a04a40a681dd03b60a14309805102de1a3a0a6c3ab05fe04a414e80050b5216ac0b785710ade0d9c13f8a8503de0a0c13b8ac71592053454a427f8b5216ac13f86db0e922a0c540834913310a1614383df1d8505be1f183cc82530cd40b783ab0ae215bc17f832706ce1a14094416f875615bc29c85a90b4a14ec2b182ff061a0ccc142816e87570eac19a82588757001414e856d1d9616a42d583ab03ce2a1c1f083cd0ca50f8614e80050ada0eac0f38ecb150e0f84329c28715090eae002829d0ada3b2c1d543e185420f822b6c1e50ca607740ed861300a215b453a81f913b115b60f281f503e615b2329c1e5066a0c9c32a808714e207d40f98ac704f6278214ec29d04b104a652880878b5216ac04381290d190a762d385a9053a194c1f58d028ca70a742d385a90ca50f7e30b81dc853b0a741f78a48853b169c2d582b707be0fac06c8a1b053a2942399c05703b51a3e4f081f9158d1a3604385a90b5624641d989a48d0b16942d581a48cab15c42b789e28b87184c2ea43e187c2292451e81e503ce07d40f98a410adb07740ed861300a227aa1aac05103b509ee028861303bd001612c800504f60fa42d385a90d020d5453043ab94c60a0c53b43558b4e16a44b8867512bd09ee19d8258800b096419d8259000a15bc2b8836705a609ea182cd3110fd09ee2d485ab04f60a6614c8909075a24f214cc3b3075e23da13dc3ef14a1001612c800506aa169c2d485ab04f6289c14c89591202242442c8675056e2b2455b83ab06090a66062829884f7169c2d580d901220adc341827b15910d562d4835507660e9c4a443558b5216ac48483a911f1001612c85a70b5216ac00282b701b21a041aa856d14460a74554456d85260a4451643558b56169c06c8a95144e044614a8ac8800b001404d827106aa15b40888a948adb169c2d4827904fe0a1c53e8cf115510d562d385a9156e2a2c1458ebf19e229fa14cc5a7112d09ee13d8287053109ee13d8ab6860b0a04542428584be1c3c399427b85120a0c5138ec1150904a61d383a9123d044613e85a70b522b2413b8cf11509021e2d485ab073a0e6c1c7891a800b001404381110b4e16a42d5812901be039c06c8681145904a62d385a90d0204a20e9c04903a504a61168005010e0444174856d003e06bc3bb878f02520ac212cc5a90b4a1cda094c5a50b560f3c0d28a608223021c00282a10222169c2d5825904da09ac13d8089025203744ef805704ee276a13dc5a70b520a14678827b144609dc50f427b84f63b42142caa904f628b2094c5a70b5604a212cc087000a09641308a1713a2169c2d485ab19e227f414089f101220c1212cc087000a0a842b68111045a0ba413a808d04b21ddc3c78ecb13de0d545168281050a2a1c56485c3050a2b242d385ab056202fc061891d07d229822e1c5a90b560f3c34643558b4e16ac182c04d01b909660d882590bca2b0a043c0050ada08b41748087060a0d5413085c30ca909662b081af03621f1c01485df0bca096232ac08d05d20a0c14482870d0a1a3c4e98a2b005e179431982b10362037c3bf87451a8a1952347c5a70b56036476080f713b5170e13082e9060a08b42d385ab05060a2414386850b86036406f82b08b87007c0d7877f0e8a169c2d28a2b0bca18cc158865501be170c23684f28d0b16a42d583cf0d0a287c513868d864e0f32342c5a70b56036407c8ec11481170e2d385ab01be03cc49b4355800a0d5404345298bbe180c73381b08a27180c31143558b4e16ac13e8283051229f4511805701120372182c22d0f22342c2b081af0362007c01485d70bbe17a42f2825904c209f454c8a33155a12442898e5284b321945664087800a0a84088826b05060a244fe8ec113e1001629b85390b52169429d8529010e0014182825914160f9c39b4305800a021c2d385ab0596283454a8ecb15920a543428a2685970f9c0b7c5a90b561f7c1e640058b4e16ac501800515163b2c55e8295144a022406e8057051e29fa094c0f701b100160438a030ada08b41308ab7000a04a418285a90b56217447d41298b4a16ac1e781a5149100161748abb0bca06c43ba81251a1e2adc2d385a90b561fec1e783cd07960c541a38355155e0b3416585c30d1a1a3c002812902de074c53f8ec1144a3324062833712c51fee1748abb0bca06c43bd804b156e16a42d5885f068e1fea42fcab505d20e0a42ec33707991fee1e5830587d22922043c1110ae215bc1c5808706d20d9c16987fb140616a42d58305075e0eb41ca89090676247a182c5a90b560c1447b8917073a0cec48a43058b4e16a42d583b3133a0314512830514911fee2d4825b04b21fec42e83b3073624f471f899a90bb1fec2d485ab11ee245c71f839d12291fee2d485ab075e0eb41ca885d1211021e08880870ff6096c12c85a910be240c4838949073638fc4d249078766240e42f85a90b56246c47c839d1c7e246242fc3a90b520e9c2d58909071e217671f891e8ff7021c501808d0d062af414cc29914fe3b0414e8a24810f169c2d4808715160a4c329c6811579021e2b682e90ff621743bf874510be0a4c11685a90b4a) (ReplayFast.packedGroup 6 0x150a531c3cf0e6129861cd8c1694bb0f3c39c4a598b5a1ce24edc39702ae276a520c4c31b6d26464d5899114162902283c5890a0d107e36a841e906302fc1d9883094a31b4c1e08df6949b17dc2074a458d621ab42ea4a41872205c41b78cc10cae288e51987b88827348c5118412947b33bc36c4a3786e60e444f28d7307ad11ae324846a94671fa46ef4a2d9b723882003c545000d282e5058959132913862a4841d09c2114a515c151128128a60dc8342944f0e6c15283da944b10cc2924a238bee09b22d9c4fb0b661b6420c8e02943f151436389f08b671b64410882919b6080428385b302d128763dc83da94370194411c0c10836208c0b4421d843a05a2500c6c5073e280250cc4e50195195609d86548c5317b431447038b1a1c0a156c2ad07b9285e3508700901716341bf865107ae195c3db855f1015284e368872493b7061c18e828107b50d761cb815114260f5c364815106ba0bec1778e2902c90d7636481511b4e0d744ed49418556250250ac58d11ed18de66188130c6d284e36487b50f721e6c3f48b210632369c17a81649423047c256811a941f00e44b94a0d8b9237fa505c9590d4a27324efc5c913bd0d76176835c9413013406945ff808217fa502c30b140700f40e44a018db2207c66188131bb6367a4fec08901a527ee36a86cf19790d960a8836493ef1a4435c85c90dad27ce0ed81dd00b60f22221c60f088527c62a280071b7a0f9a4f7c097045527b621084b0888b11146d049eb825e0d9a4f1c5f90391278631f866893bf173c33449db82a2357a4ecc5cb0ba61ae24ebc99b1d01274e026807493a3172c2e986b6938717f4131856c92db266c4b649a58d2a25824cec5f50bee14724cdc5cd0ba619a2421c4c30cea210c38b49998bf2072a4bfc21f06d125e61d9882692e717f40e448278d8a209a4b6c5f50d6d25ae3b78e1a92cf1dbc4b2cb211a35258e21284bc92031b144a243f58c4216241fa89008e071b9c1bc870292c317f435c495d897212f420e84f692b716a43798cf706d1218e431806512a5256635086a3132121be266886e86a7086c1a9481d8e1e151c40e49518b0a36a24a5cd8b1293331c6d449478c9a1a74387494582a235c23f7c17106e61fba47bc37d07ae195c3db855f0f121db231dc3730c751db61be86a30e01148e47b85230ed90f666b983d89287002c00680d28f171524270878a928302fc1cd8d4d030d1dae0b883910ed524fe1ed8d81063124f61b7863a923b0544362839f123a1b6e66188130db524ee1cb81511ba2369c40f882b19861efc0c380e707b524e61b8863a926f05c41c88d50926b0b94199491d8f6a24741eb476d8b121db248fc6d50846339a48ec81f0ebe358a41cc6c5073e0f6c6a887b50abe20e236dc39f0c6f37342af8d9e87270e4c31b86da92370e440a88ccf075520c66618813030a157c6e646fd90621bf248bcc470ef231ba114c2290b96072a488c8d90c42226a486c0a50156005a485cb670a0a2ca2484cc85191a14145d549078842017a481c45908a617c420b49019a961b7a47dc54909c216fa47cc58d07ea35ba47bc13b1c99225e0ca81930a5e15ac2df48658a5616fa3a0c4e50b7e14ac29784b70af6063a294c1f50a511a9e35387408fdf0e6c57f4779845e395a3bace5f1ca91d661e08e128e93023457a470580663a7237fc15f1bcd1a661df8d848d2f1a5c2e985d10cfe1a6439243e78a8a0f9a36dc6e907263732347c2d9163112c627e8758888315fc04984b08853014c22084288d0f05dc2d586ed0b3215fa32ac6a70ef115be2a2858f15c1158e10481c688932bcc22487ef186607cc5804539968a2d5a288c1ab1d4a0944757449f985e09b2224caf3161231140f48c5e87e31b1434343e78b1e145a165c6ff0aa61c1215cc5530abe1dca12ccd5b1b2d04a609482591522090c533425984621a3a094cab514d608dc5454087800a04a412c833b1256021c1f787de8253021c094825907de28f43ba8a488253096419a808707de04a213fc03b0bee144212cc5a50b560694002827f1302021c5248a4d022208c41258a4510b229720f1ca4d04962972088ca49149a09244fb40878ae215bc0f1811107160da404383350b5216ac3a488970db60e9c4cc40dd8016003406e41118222169c2d58259144e03640818a508223078c12c8a951d96044212cc2cb03c709fc00282e90ade0f9c15c8eb90c7e3b2c1128e83044e0d1c32a82d900220034046844904b229c455f8a2715922834127829b150a078c0ed85c903ca19ac76286f90101096612c82b907ce14e40028ecb0c7e08942b78e8305b2089c0068449011a0fc42b144498bf2127c10581c6857309641f883e7000a29345288a5d0a72219412a89f7011a00e411384490b960ae40e34539800a16a42d588f7122214e432a890c91ef00142d483b3074e0eb44bf865512f1225e2d485ab0db61d2448b45398b5216ac48883af1215127e31f85370a72127c2fc861d0ba90f9e1f3825890cb293452e82511479217e113836a90b3023469347fb8c9617523efca49149a090c51e42bb82160aea3c8c05100e91dd60f989d6825304a4524468f845e29ba346c0391d551a1608781a68ca717cc2b6c039038d158e4fb8a3d049e293229dc61303b90f8634582d0879b184c19381dc875705c46cf4285850a))) (q (ReplayFast.packedGroup 6 0x11961cd818688631fbc2184397872e0f6a04cc46501311f2e30a867e8d13137c25cc4610971153e333870e8863271c1cb89c10d16055c3e583db12821b242d1893b1b5232d42da85550a9e32dc3b787e90f3e149436e831d0862176c30381ef0d111fe636285870d4639d43fc4a278b4e3592204c4090a2d289603e862f0891200e4008b07026e39a23e2c62307ee1f1440141818182060429084a8936b0e9c53144b588c2136c25a48438b0a210a4d8c7f70b61265e3648a86927b0e9c4cb491b8cce02bc53e48c99b3a25aa3d5cb0b0a3a151c6914781898e26d236dc5f7082d08ee11d8bda824b049446b455f807a052a2abc90d02350d760ea805e824b04943c088f302a2168c362839f0db6155c40f875f0ab2157c46486dc824b04943c08a7f123624f439388eb02a222d41ae88c107820e6c3b587cb07b60f5c17b8bbf041e07f460b8bcf05021eaa49ec8cf127a22d24d5c25317ed246e53f81251236254639388ea92370cdc1cd81510f960f6c3b581371182271c4e0869d058e0c4c0dc82a5114923260b48dcd086638023d5c151030e3344661843b15f51dae56c8d8b0aaa252232ec5ad0e6d0eae6fd87bc870f1b141c386dd0aa637f21c3c6c51b310b3601e81c2824b226c0a88781085629fc31783ab0c4235840338da3123605a46eb86c3068a0d0c59087b905d21be44d882d31816300416681250f56289c1c3455782a2168c36286db073e332440f875f1b3e155c36e8169144a1dba1d5ca7f0e4e0eaa21eccbf0e1d0eae1d58781085618bc4888343078229821d5c7810856197453f8a2d12220eac2cc843d11260a9c3b5443d887a14540338583123626aa32ec34514fe1e04215854b0b2e14bc29686eb0d6623243478cd306860f0454082d30e4a198c32e83330c2e1752464c78108562444153876b119d0eae4648895112625441c8898d0755232628a80670b0a246c4644a2d919a2264033891a930f1ed43de881315be28b2294c2430a511e0653f87810b2633a446c49398d66001a3c0c78111d524de355869a8fdf0e5c71989c705de27023c0c8d90f0229fc3f78da912a232d42aa88e707362b6474b88de8fdf1fd45908d8b0fde22d409d88e68fdf05443fa8b2102d201846c581370fd2165c2a38b0b0d3a1b7c30f8d910fe2330c1cd8a37030d1e0646c8781130e23cc53f893712a232d43f749378fe21ff4661879b0f7e0e6c6cf89db02da1d6446047ef91be2a64473478182a22a74467893d123624e43c0893700c2228466182a10fde1fc44a888ae953b054453f88cf0722246c49c8781126e2c7c0308cc3054204dc3f8847512a232d446e87ef11452a663598b068fdf13a43f74a958d66359a548c0cb06512a2e2f8862a950f055c1d68d748beb17dc2fa8ae0950b1a8c6d34a83806e0512540c3c10eb20b4c6c78df694ff087446b4a7d83720ad413a4a7790020c3c583482f89be20ba4d4c5cf0cd5269e4d384c7135129d64148adf0ec129c66a3849c94df102424b46558b161952535c4e907fa125a531c5870ee5252e2c3894a94bb013400b4a2d9c8a3732208c4870821288e2758634843b087447846898d521a2431149e58b161a844f249418ec21ff43df893b8fe21e6c66189da91f31ad4203c4070a3916ce23084df0935142e2ef81b6843b0f3c10e873887eb2444605421d87ea16cc28581510b46139c46c88e70d42087419b8a2d1181087646c891111361b7c033821c904735fc1ee45b389ce11b431a84eb10450fd653188df07ea11ee31d88ce87eb11ec1fa81510b1a168c47388c10d421b2449d88f910a623642a484ed0b651f4e02b80d287eb142c23d815111ce1a843e9894119d223641fa8a15866e226a3e9c2d30782356223dc635142a11ec511455d8d8e02d223dc4bf0b1e15140a8858d11820e5c6ce876f0f721f4c65b818707b6157451b84e510a624ec071847a946f03144714a238b1e15144608151072e36746cd4a1582a2142c3ac816d1429010e202882d0d8e3a2c0214a15873626466a88337054f0a9c44d49419282214a4c7c4c11be1261e1cf86c502a21b6c15c887d8fe221f4664450b879e142c3984869815e1262433c3fd0a8e24cc036845290cb162c4f247ef815e047a285c50b132a297428588670fde2194350863b130d219628588670fde21a2380c3730dce0f6438046bf8b22137443286be90d326244c8858b146d1fbe31a8a150a16219c4c784eb13121fbc434486790ce297250dc2ab10d1219e4338792939b13742df495989da18d2433c39b0a1628541e08867131e256434e86350ade121460c86fb1809219e1e086d31bee0e6c2858a15183a1aec50689d90c6a19fc26e84e5095a288c43349cb880e15ba4e0c6c902ae0c643d08adf0d3e27024e3cda7103e20a46618adf138332dc43ec5551b51142e2858a5c8ab71aec2bc85690d26101c2fa84948aa3156c2a8876c8ec3161c6d44747842618ba285c657142a271c273887d0c6a1aec4e689c10276362c3b0874719b620ac5058c290a1610d436f487d897e13ac26e887d1382272c0a88a1a8caf0e6c32b48f7827636ea411c151097e237c46c885309ba019441188e28caf0df435183d70f721fa46ef88f70aaa195a050c51701422c2a4edc6c913b5285650a88b4944702fc5bf4a1591e20e6c1be86a3142a288c1eb4a679a7a) (q (ReplayFast.packedGroup 6 0x21961be8654904338c435088210f122192568cb9d17412abe0568071023d27a62cb8ae081e303c4158498f841a28b2071c0e315a125260aa894902c9259e2cc8a2690830e9436589670f4d1f6642087d9131d1d8e0aa80650ec605a24e3c57b0929259e3d18966938705543648d971b5e37224e0c1f11b91259e0aa8cb891930ee46c647ff82a223220abc1571c3a2702251c6e30d960ebc25147c99a9e271a3adc5011cf91aa634a8aae8ca705543ff42e18d9a0b821e9c3d31a49061e1d68186888b055468d423b8e66076c00585ae827b259c4f4410b833a1f8203cc487088900ae0158079046a08fc11d864d045a2e846038bed040e3432015c079046a08fc11d864d17422fb4103864d04762e845ab803900f208fc11a8bed045a070c32989c305d2302c608810b172e0bfc5fe8127005614142f1822d07da1aa440487c90eb604f2354c43905762ba2085c22d00722b9203cc23b0c9a08b45db80790856042c5ef8b5717b600e41258bd7040e1aa40e1830b17211aa601586a8901300ac404410b84762edc1168d0d040e042a03cc23b176e042c103823b176e1934116807917c6194c5ab407984762edc1168079174700f4572c30b038501e603c8ae504762edc1168d0d17be10e4010810b0c9a2e445ab86a99a1a2f7c2f180391386070c5f482e90a0a20243e48d4917b61bec354868b05fe2f6203cc07902172f5c1258bda80f308ec5db822d006619341048b57021601e2027c04f00e902ce00880b280f301e405943e1824e0f825abcb57166a2cc411f8b3897432edc5e3823f17792e7e2828c22973b2e7411dc25104752e765f282371819158e0198562971b00d47034b6796ce2edc1278bda96cf08f411c8bbc96af2d5c5f2823d18192d5e12a824117b52d261198bda968b2cd41188b30968708b43374b3f8a0a00ac3a1c1270d160bd43a14b3d83361f8259dc1551b390f4e6bf83d287f317ac1fc87cd8f9a1582596c05701ad2ca60208e8c964b1bfc2be807e8993370c2a144a98836132425447158d421b1438a4b23834a04921b2c6e306c9129626484a4963f165c2bf4a1d8df21ce241cc15110711d8e5908a1c86a71d8c1a94a6b8752209a433cb190af615ac274880114d604b43a080a710ce04fa58cc57b0ad613a420080ad092d1c661d486750dd21c6220ec46119ae107424b80f708a52c26256868096031c9c3c5868095ff17f41b183071a5d280e2fe8a0295f7224c44f83b3075e21fc3f0889095eb05dc37983c306d110be1ce86750d8a10ba509c1dd07be284a519c6a51bc91ea627f82e48f3b1b9c351837d05921b243ce855516451e7636483510f3a28cc3d440938126035a56ccb3301c22b9a489c39b072a0e3c48949a98b9226a2567c9d11b8d1f2e2a186410f9510fe21f862e959b17dc242866f09de381c207803f0e12001a3bccacd1cb21de46334acd9882314c11a8c369597033475a420b841633e2564c01712ff0ca44bf475d8b32199c66941d3803e074c3ae81b2958f06745ce49cd8b22273215cc3b305711dc61d4877106a526d60b889b486a71b9c1bc8352957b0cdc55e405d80ba077a1d5c58707562632561c6c91cc5141e28383d6957f02a40588016957b159c3698ec7066521b64ce851d161612442a38de28ff7184c6a147e589fe15cc2ba87fa80cf1f94033806310d92aee2f884148cdb11c421b83f689ab08b433644a1894213521a7c34d180a0d241a78bda8dcb08b415e434d86920d345ee41e18662078402d854285e70bcc5fc86e517050bce179828905362f32179cb7d05062de203cc011001a01e2178cabb05e20bcc17c82eb175d2aee55d8abd18aa0bd46244abd85da0bec6254abb973e2e841778ba485e70bc45d682f317610bc617e82f705e2325a55cc011001a01d255bcea51d5e095411f8b3a889b113431742cf8d160b3a0c3c0c502ae061a55ac173031d05ae09d816b1bc1132e27284ca955f0c246564a9d801a2a72556c26b19e609d2554caa104e92a96096817c9543277c09148dd8b06161446e4a9d812221f254cc19b19d12a1e4f18271038507262f981c88297140427e814a95031a541704a7f815a047a501c3111405298e023801b01c201a2530c5d90c1210ec3114861842201d2129c25310c128de7218eb702ba065a021c5470085027e011809e945b0c344b94027965a009c592802b1685009e01180271745094e1298a2d048609145b84a2d84a62d941278eb284a70944129824716bd21865168861167a0954759486184962182516cc471692092462949ef97962e342828bc0938f0f2470249c18d960c72323c64704491d0609681428acf1b4c39244cb819a1d040cd85670ad612dc29f818e8303132c0c08afa93670ebc0e78c62931b0e346ab48179b6626343b041818faa330c0c040c1899603043f8881692c73a8c19f474183361d0234dc6cf0d35253e32489ee811f13f4047494782aa36e2251c4c10945118e231864a906320c43f8433d8c2e0cf24a0c0910fa524ee26985b490fb09c44f1826a90c3093459f47e590c201944a744078fca101c0e54465818a11920c2c75f1642330c3fa8184903711844b147818f0226ca34fcadf0d3e06166d485551b3d03063ea8cc30182061c0c285211b691fbe0a881868a0f206c2da42b985720544362863710f911e6283894708f1) (ReplayFast.packedGroup 6 0x9ac136809f144212dc075878304ee2a9a04fc01f005e03a410a89d2805b12fc0da822d003e13f42258a97005a17ac54782f7036e1df440c875101d215cc2b2809f01ca27fc24b847311bd03962b98565005e099c04484950169027e25f8a97045a15cc2988565144212dc04f89ff04ce2a8c24a847107ee10ac267409f81ca020c04f40e981d2290c0d581b5003e045413540e996be007a062c1151485007e1428a9b13ba031451080e9008e007c15e842b01de0a740d940ef82a60a140778a8904260b0215ec0ef15121d1c0a940c581de2a2461d80c4850b03bc5448c3702a603bc5448213058603bc5ef8a8882a72a7c0a980df018b03bc54480c514860fac0d4415393ba007c0778a890bbe07dc0d9877d0e961dfc3d98285153606d40d5815305760af413942858876054e03480470092288453d81ff1a86180431140ef93ba007c0f981b30efe1ecc1428a9b01de2a9c1418a7b050e2a4c1e68a9f0bbe10ec28940ef93ba0a1454d80f3003e07cc0d9877f0f661df43ee874b139e13e42088a9f0bbe10ec077862316c201a430486070c0a28840a98a7b0fce37bc40f875f0fe20c8436c81650ec232d43a18a8c882318345f489dd050a2a6c079801f03e606cc3bb878f0efa206415080c5036a08b40d584fd0a62149c551826f0bc62a5c15885f100760f3c20a8903015e06a4521428593ba0a84208842b0ff62a7c1428a21050217a453d42858822135c21580c5095a0a1427a44d793ba0a8420887fb153e135c553441193ba007c0f981b30efa1d2c15081b503562d84510841113fe09bc0768069009229ec47e8a9f0bda0814694441193ba07cc00f81b30efa1d2c5b08a21018a03f44a687d71cf62a7c553828308211f5e0da822d0fad25360f9801f03661df43a58b6114421dfc3d985df0a262a9c4c78c3314f523f60da822d035627fc1378b1d19962a9a3fdc1b503560aec15e826e850b041452140c5818a0a144ee47d788da121c2b08a96881f3b1c553428595120a1420745e9840a18ba26bc28314f6081430982891a862882207c01f03e606cc3bf87b30efa1f743a585ad139e15cc27c84fd0aca2a6c0778a9f09ae10ac21b8a970be22aec207803b093618a4309860d09b32fe453d44d781e6007c0f981b30efa1d2c5b0806914420124208ca7b040a1fea077c0f303e6007c2ef843b16c2188c26b806909b2180c303860508be054c29287d7095503164ee801f036a0fb406281e5042607fc0d98a9f14f61df43bf80490e961ecc1428a9b087629840778aa304ce27fa15ec4fd085610e454b84851499031606282c2836706d411681b3035e17a42ef82e9155617bc54f40c5818a0a162de8a42818b0af44ff81b513ba08b42b985310aca149c54d85bf0336040c51084b705820a1454f8e710876253406288fc850b18bc1a2842b05d20a1453142c193ba14c429381f703d22a7c53d862f0c262a2c22942bd8aca149c089810f0b7d0aee27e8410836b300415e81ff14f6084c54f82bb13ba2b3c2f4801f188230a40da877d0e96012459f82c101be01a421d8be28577310459f8c01042224ac52e82bb13fd31060f282bd967e0af460045b78b6e290a61dc10314852cfe61b8c00959f2aac59f84fd0e122b3a61bc3eb14852cfe4528b3f151d17be27f84fd0bdd30ce3048622980330045444c318a0a28c2614c4fd05d20bf40a38a3098032a3c12188a497f30a0c553418d850206325f4c4ff0bda385a1f4ca4307d22a4a5f1ca9b17bf04645214b65805e14c4293807b00ea04342284411885610e421d8a9708222a6a5b0c04701ce01a25afc109148506360228a2081c303840768a21148606345444a5d849e2a3a278c02f0a02022452e44cf89e2133c54d4b4f89fa14040a24b3f84a208dc55144a181d211c42504b2d84622dc2120cb2d04822d3c11f8b5e848309541208c66965b2d94637823d191126ee11682c087cb348c5018ae0831b063408183e5034119f62e485cb0cf9169e26989ba895f169c29884af0afd2abe3f48b211aed1f6e009801501a517be2f786bc81df006c07780688943178c21b8d190fb61282485c90b16c12a760bb8e10931f022407e84ad1659256e0cc8e9490c3022454e48098b1635ba2b0c02d0ac119b62748aae8bcf179c59f43f9805a0fe22f1c5e30cd916de08a886087f717ac1fd43e184be16da17ac2f507c11b3e31c8af88d1b179c40443cd840a0f322e7c6f50d9d087637c821c8b1300cc4c7446b84d21a3204bc09708d5000e6a185cf000511e62c48478903b165c40e44078b2a101a49bc17b12b51b3e3678936943f163c50f43fb805a0fea1d3cd2d09510d4e1d383528d371bd434d45618bd637642b04bcb87de0d12202c247049a2cba200c4050802166a204c59508112ebe5d78bcb188607bc62b4bcb83d6079c6494baf98ca31740fa8c30975b16ac2bf8535032121d626188749757179475e4925893613d4200849c924324843508924974b32ec2a08b1697430edc0668cb2912f066c2758896973b0f9c187856e8a2f1b240aa87e686232b84188851696f7094c49547178cea0e7438b483b835232ca3fbc02b17ed16c626185850a3e16c43fb883a96f30e541ed4ac782ee2b1a5abcb7916f60a3c5c14ae998ee31b41218c3a95cb1acc0a14ab78336288a1a6cc05069a2ffa288c511156d))))) (q (q (q (ReplayFast.packedGroup 6 0x92c00d801f14ca0bfc5468575061a2aac2b2870f130606e400489dd005e2a7c00f8a65007200b454484fd0bce2a5c2ff8079015e2a6c0798854805f27740168a89003e299430f81f90576026c4aa40299462002400d801f14ca13f413f8a9705fe0c3454685e71555008e51883cf0036007c53284fd05fe0c3409c8a8d155600b45448a8f0012007c532846b1546092c37d85e100360ba427e85e707122a5c3d885ff0e8a11b432c400980362a3c00f8a650aee15d42b984fd0aca0024011804500520bfc1868a31151a0dac555802f152e17fc68f84471a1a126c33388f10d42239a017c4fd0a0a00bc4654045801213f409c4023801213f409c89dd003e299400d802d15122a3c4ff82490012008c0e08271008a2a7c3c18d2909b10116547801f14ca006c2ba857705fe0dac5468009005a2a240fc8893005f0d241f44023805a2a2400f8a65125607e40f68a9f14f617cc30983351c1a071a004c02d15122a3c4ff82490036007c5328009001606fc01981bd125626044ee81f903da0f4454f8a7b15260c9c0a6400989fa14040a28a8f146215dc2b2801b003e29942ba857309fa0bfc1868a8d06d62aac0178a970bfe347c0048447041a126c686866711ae23c41b988ce801313f400f8a65151e28c42bb89ff00360bfc546857506d60c34555802f152e17fc236868b024e008c0168a8904920ba44ee80ed01461d3c3a6879705a20b3c1a48315152600240228a42801327fc4ee8a21008e020c004402f8a0a179c465837311a9006e28084ff0aea15dc00d802f06d5006e280801f14ca13f42af8a8f09fe14041728a8d00362a4c1a48a3105da22a200dc4ff0a020b945468a8f005a2a2400f8a6500ee0c5403389ff04920c9c53d801b006600f44ee8a3103da0bb445081bb111d006e4ff802d1512007c5328a8701c2083454f89dd01da006c0344067951a019c4ee801f14ca10b45518039062a00b454480e1064e2a7c53d81f90bb20aec02486090f0e116a03bc4ff0a020b945468a8f003e299427e809f09fe14041728a8d00ee27fc033801f14ca00e406280e1841e0722062c9dd003e299454f82bb1316026e27e85310a4e115c22c84870bfd019e547801f14ca10b40338aa3151e007c532857509fa159410685890052351c555870f14622a5c37d85051325019e00f8a65041a019a03bc02d003e299404d807713ba00cc1068a8680ef13fc28082e5151a2a3c03b8a7b018a007c53281fd005a2a24547824901362284447887d03f2002c0a68a9e818b007c53281fd00cd01de547809b09fe14041728a8d003e299427e8077013f0bbc7588aaa80ef00b454481ed09fa01dc04f8139005a2a240c68a42813f2a7c030801f14ca14c42938d47152e115c21c892c80ef007c53284fd0be601dc10785ef140a2a5c4978c31155501de016801f14ca13fc27e85ff1a3e33846a386250cbe09c2034c02d151207b4024801f14ca13f422d87850e9601a421584391a3e2a5a016c01f14ca081c00f8a650aee15d427f8501005a0bfc172802f85c60c7c1b4402d803e2994017826515462a3c13189ff005a27742bb85750ae613f42b28a8d06d601dc185830d14622aac38786fb11a2179c1a48a97152617fc68f80e1093613a442a4077803e29940178a8f151a019c1328aa304c627fc6a38a9708ee15942b98d47093a22ba033c01f14ca0bb41778a3114062aaa017c01f14ca00bc406801f040e2992017c01f14ca2aac0178207003e2e8c532402f803e29942bb857509fa28c41038d0d152e14140178a9f04160bfc5478a8d06d6179c4658379114500be518801f14ca081c6868a970a0a14c4293802d0c3e115c4ee8a97087215cc27e856500ce290c087811913fe2a6c24b8473137100b600f8a65006608245168aab005228c401685630e0a34342fc82ff152e2a8c5478a8d0df6179a016c01f14ca00a45188033041228b455585750ae613f42b2826304ca2a3c551870f0df623a42828a970bfe347c223849a805300cc27e85010616052200fc01f013e28c200fca43003e00a4108811501d100a600f8029144206d40d58a8904d600bc084828101d629ea014c029005a2a7c2ef801f036a06ac2988527009a03940628a4301ee2a240fa81b30efe1ecc135802f16ca01dc2158e990a261f5c55385bd1cf503de00f81ab036a039410880e987d60b0a062c01f018a2aac026802909fa00d46f9842b0b6e00b454f85df003e2a240fa81b30efe03a43d98a7b0a26080c20740e5820203dc13540c5803e039406280ff148503be01a86da818b03940da822d005200b454f85df05fa06dc3be8819003e03140778a970d1a10d454d8117148503be00f81b50aee15cc280803501d229ec028890d1b7d031607280c5003d03960da822d005200b454f85df05fa06dc00f80e5152e03bc53d80e90422054a074c02d153e007c01a877f0f6606d40d584fd15120a045108215082a10ac07442158bee13c4137415382a628841408a89052e17045494153803e00d44e940ef803e00d4075c2030f2103a62ef81eb186503960da822d005200b454f85df05fa06dc3be8819003e06ac346842b00fa08441018a8914f60a045108077005e09aa016c09f005a28c204fc01f00622d3a016c0e9003e08540168a9b089e01f2016c0e9003e08540da81ab0ae614c425f802d1512) (q (ReplayFast.packedGroup 6 0x12c5df83ed17de03b4602872b12de25a437d87610fea1fa459086d90d9223043f08335120a24c417b8d8a81db079c0fa81f3182e2f3c13d8aea80970fb41dc8bef004a30640e48729079e0d1c60280f1009603b44068c1c81e30ba40788c1d0df60bbc17d8bff1732281409785c90b9a0b8c190896f03822f3a078c2e9140626945cc82ed17fd03b61dc8c0517de009460c81c90e520f3c1a3804b183a0c342c485fd0d72283457f89d915d601440d9867f04ba305c5088b3703f203b442d404b8df60e143d68797132a0c2c17f8b9905ea2ffa012c72907721bcc0128c0500962efc12f85f906c6337c1b482ff134a30740788a0513c6351c5cc8b2918260bec28288b081e306ec73782fb0e822e62025c3b9180a1ca40258c170bda014473782f901e23072028c3b90c5635043688df680970ee460281c90e520fb45f78051009603c617482eb1d021a545ff404b83ea177c1e7834703621dec025838280a30ee41f68bef03ea1cac60281c9183a0be43e387770f1e01442158e6f079e35544b482b1066a3a3c460405183920f3c1dc8c05183a0be41a383ed17de07d43e3877b00960e143bb878f0e5214a43508c1b07f218e460985f70cd212442428b3701e23052012c1c90772293c39486f30b52260c337846d03f62efc028863f10b203a43358af91b8e2cdc244848f0bae305c60e80250d463054609850b086a3762028c3b903f62efc39481c90cde11b45ee82030c721b3c3358c170b9217dc33f8c1300a22f3c0f58561086a305414684ad16fd01461dc8c1703921bcc028832106c501465098e4303ca01442b0843915d5080e1dc86f314a2306c1478295179e3adc5bf41fb87721ca437985f907c219ac5ee863914a2306c147827d179e2fbc0fd8a1283931ca41dc81c91832080c1f082030772072460c8bdd040e2cdc11e8c04840f11ac19d842c84070ee45df820317ba08dc602420387722efc0e48c1910b22cdc1278c0483930ee40e48bbf04a230120e4c3b9005608b46028255166e00e404682270b96189c19d81c68383079c0f78bbf182e17cc31541b597220a2c5c741ab83560a6c5ab41b38dde1a4439241ab97ce2f541468b82831b05dc1b4415386c639cc1b4414d8b32153a0a4c57b0ad6098c538412b8af605e43ab849c80d30d341a7806906962f62093c2e91cde01f208bc2fb1b4d040648288931132205c46040f78aa61c4a079c19f144503ae1558395127d03a61138e1f044a05ec2bf40e5922603941d083ad1231039649e891481c3089449b8226818b15bc41980068147208c0b440a187862a72048c09101ad027e1f78634813708e411e8a6c8107002c20b40798b2a289a034c34f17f9019e0068dd2808b1a8c53a8da6805f1cf445f4023805e23ac395802311ad00be01780230de60114463873d1155011601786f300f222a402289b511010116033857d0089019e01780790de622a403385870ad2229c0aa8817110201a40cc876110961fd42848b3b0a8e22b2034c079114e1b240aa80670dde1bac2be8569077a01a40c8869d0a5e028409b8d5e80f300bc379873d119d01a62be8569032239942978d3680cf22d401786f30e7a2eec465404587de1bfa011c0450dd626540118792805b0e3c65040238afa020c37f815f078a065c379804500460f3c378806703521e5408186f10de61c6c016806918ce0a4c645406984f20a1c63e406781060f14379804500461bac377856900f201a46848067013501a62be86ff0336057c1e286d3008a2f2c1998a1b00d1026e35d8a0b194101e602286f300f1020e02280830c762202041c6f3008a22a203cc38f131100b60168c8280ef13943e4406983fe320a022c6eb005e0df402286e107ae1edc3c4876d0b1a162c35182cb0f721fa438d86ef0e3a1a8c36f85d906fa328464f86b912c218cc30185fb189a32641fd87c30b8e1b0c68b4045805e15f43c980450dfe087444440478dd61ce2022c38b0f261b4c023815f008a00bc1be86eb0de60f3c37786e10aea15a42d487390b7601dc684814706660f2458d85f503fa01a203bc0a110ca239a034c6d307161bc4379833303fe30bc24f8779071e25f2023c045005e1bac37983cf0dde1bc40d281a10b7a011c4b0855b13ae01dc08782b5044a1444034407786fa30bc24f8076808f0f3c0d285bb07161e4c02286d3005e0df437986f10dc215d42b485a9008e001c6d68d3715c20054007812b06660f240ff81fd163608ac4e584030bee104c03bc77900d3195c487404790ca011a033c5450141011e4658391110900b664f827d051200b2022c3cf068900be37588f0805b2e2c3ca8c72805300743a1402386e622a200fc5010f51006e1a483171175002600f8a6500360c2c004801b151e007c53285770aea13f4518802900460dfc1b982ff061a0dac55586fb154609a413f897b0a0a2a5a011c029004628c4004801b151e00b4544801f14ca15dc2ba84fd005e06e44c0824b06f22a8c13f8a9705fe0c341b58aab0a0a268a017c0290df2008c00f8a650012006c547802d151213fc27e846b1546092c37d89811556070435b4029805a2a2454780291546092c518801f14ca002401c801b0aea13f42b282ff061a2a34555870f130606e40178a430bce042454b80750896014454f8a7b03de2272017ca3100522a8c0168a89151e) (ReplayFast.packedGroup 6 0x1322203c1390676101a080c101113915965628ac10a0a28d22b1c2a910a515865de82471819144e21c85128abf1504429425b8c72096c09080e90dda1bcc33e866a8ab7084c2abc3ed0585144e01085dd16c22014289454f8a9e13442d3455190ea21c22a7c86f10e1150615588d680cb214c03288d883a718042f281d28a5314a446383a1117914a61c783951175149e38a889c8a172294284c8df0ca223c227cc5cd0ba619aa279c1430e8227aa278c02b181909161228bbc89b317d41fc43ff9d520ffc0e14253845a094a26bc1990fc10abe0d682af1771133e26f84611522289a129c2531cb617d468e429d87c60a72257ccdd134214bc0988d3683c30fb40f044ab8f46194a0f4cce303d101ee46086c902aa01ea254c1d5042d128e30f86dc882f118426f80cb082d12863508bfa893f165c585448f845a08bc1198bbd1c322cd2047c0b70b2a023a245ce0704e912263da87b70f721f543c487e90aa212ac28f8d1688fb205430743b18d9228f20f4ce3d06d103162a2858f15c2031469185f1042d055e1d8815683a707a40e9447780421282239c1f114c11076271841c88e304ec5194467871a1e72073c00b03b5038e56e8ad901ce038a22dc58f0a8a09d4136808d0ab9113e07588c0889704dc4f844458cea1f6438b44298282102220bc285023909f6275858f09fa118413e8a1902f20a145378328862319d41884413856a155a208c38f0e010b5616a8640881f130c4d88e76881700dc28d440589fa17d469d44039182073c4b443ff99c220921fdc4030a350fe631e866a87d3166458243c987d2126424d83ff1bb901762a183c900b90fde275886887d7166465f840b09290fa6332873487cb1ab4347429b878a057c14d8d6a87af03344728b1487a32e5c603850518210f3636983c5008d0e9e1d38b16808f011c39243a7878615046ea439182ba241a1c4cbcd17ea07c4573438588fa122c2bf434f84da283c13843278ba20c9a14fc29f0f1a1eea1a6c9a713590c9e2e9867e863b033434442f5819a20ba0e8c59b088103ae155839502aa1b243b183db01d628f43da87b90f361fa4590831d0dba392422281d10bb60c9c17a434b88763722193ce370f310c5e19b88c08623030c25442fd8192017a17dc3c310750be60cd8cbb0a5e3362177cb1906510bb6233864a85d707e46cb42d79d2209b2168c83119610b3e4ae84f285972c8422242c18af215ec1b342bd9c8e194a15dc7190cea030c1d342b18e46303a14ec3ef18090a6e16986f315790a4e2d6872e851f0fbc3f04285814e365213fc48704e909e60cc8ba083c30fbc5f640f386320b1c050407b872a0c62033c5351ba9012e0a88e22807f067c4ac85450b1e03cc149803f051e0a1201fc3ed0b1e0a4c13f80f30e5a151427e85a5007e1b1c02580530cde094c4ba833513e5014e13a805304d5012e2c78545007e20b40cf86c712b20a4c31780f30e5a112413c804b04ea014e2fa89e0809719bc5bd403f833e256407989f1007e0a4c395872d0096019c5b6807b00a6339c18789f680cf012c0cf895901e627c401f829304fe1cac396830f00cd077e34082f280cf18bc2a284fd0b4a28344fb81e10539012e0cf895901e627c401f858f0c6a139439684fd0b4a0ac403381df13b2012a0efc19f12b203cc4f8830f007d019e0cf863509ca1cac2e485cb0cf600fc35a895901e627c414980670286004c73081df05e500fe01f833505350ac61dd864e8537151414d819f0c6a139439580f312b203142e485cd052618bc39684fd0b4a1b5c0f084491182255c4b8896f12be128c4a9403f853615142c780f3033e256406285c915c2001c01f82930c5e09fc0a1801303be0a7622489308537067c31a84e50e56163c0798959018a17242a285cd15c2001c01f829316da01ec2148ce700261b5c19a8d36852709fc737428f9a460c42025c693009509fe39588f3033e18d427288e304fe1a8c37186750e250a1e04b857e850b3a2c1f289730f5509fe39688f084fb1644513409380b214c42bf84af012509ee3e683fa84f3396c135892a84ef13342da40b98196118405c42638d9235a212ecae904c608dc12e426384c6313a137c73306aa046a05cc00b002202e2024c0490c1239fa134c52b0a5a1872133c6ed06d5098e57482311885097663b822f190d085610a8241848208dc1218bd684832ee41188bb6842b2ef4107cbdb045e2fb2106c779041a083c118824b187d083e623823f186908363bc8e5904a2245a105c2d706b50826638820916e608cc63f4209849208c45ae41ed841207bc0f68ada84132b4c0fc8b4c84072b545a581f116c507ee12081fb040608cc596420383f631ec1248b5a83f7092c126823516a107ae27e8b1e83cf174436a8934838300ac0e481c117ed07260158be4838308bc5e341b3836610145e38245167106ce5dc89ab166506c62cb851c826704cc0be40f1801e04cc31840ed8066070a025c0670e8239aa012c3b9180a0ee40768bbf0096009460c81c90e5203c460e86fb130606e40dd8e6f05f60bbc5cc85c517fd03c60258e6f077203b45df804b149e1ca437985a905d226944ec83631ab20d9c5ff80e902f20bb40dd8143173103b61dc8c0500960ee40768c1d05f239ba076c3b9009639bc17582f706722ffc3548b9880970ee40128c190e52))) (q (ReplayFast.packedGroup 6 0x306c33e86811a821e2c4314287804a06de39580ef11e5009e01283b90076049c55c84e70a92009c04883ac804f00ec1dc80250e560d5455c8a09024e06dc1e7802711cd06de14c8bcf17de0a045bf4027957228241aa802705fe0b041b240ef91e2074446040279572139c73c854914120d541748347045a09d413586050c9a2a84077896d0bae19f44798027062612ec1b0835f10a610042dc82870aca0e0c3d68d0b036e29cc517850514f110062df8baf0b0213140fa88e0877300ec1a043ad8b1e1032069c86101a50d9666a81de850f169447d8286860b0aa443b42b395722822147c6c51a2d07d636286e30d421bf471841f39106074632983af0f3e20fc6e04025804a1cba0c0c89f060a2242048c30b061a0bfc6ac8b0a810b13bc26083fa80a300c4279404f802200344bf4025804a0fbc5d2817719ba14d404286f30b520ee465981d1029e0284147803b058e0fb4027895b0cda244444d80510d922302028c6dd103e1e6c46081cf0635013e012817707de337429a8ba5010a1bcc2d483b9196607440ae853f0a5e33ac050828f00760d0417f8301146e0fb457a8091144e12b4028804f0892226a027c53f0a5e049c027840108a1014657a821f00a2177c264416b93de054e0fb81f503e62bc205dc8e3111206044294025810a009405d4117917e265c44340bb810a00ec473811707da02ec30f88eb11ce32d43fa87e90bce1b7a098c8e71b0623c2012c8e707de0cd4388802511820eb42ff8922822f22645dd888e81770fbc35d88e7141630ac5fd81f9116a05ac478408587721bcc01d808501422bd410f828f0682082c16c830306020bfc05d83ef077233746598ba50a5e057428d8513012102ee57a822103320adc13c8cdd174a19fc297815d0b9214644868604810b222401d808511d6226c47888530b0e018c30340858076021419a8a5107da02ec339889b11d622d4478894b0b0e1d8428a8607026e1fd446c806110021fa42a38d9111be345c2d888e281771bcc1dc80bb00a217cc3c18e4109e502161f78609111100ee01d872d00760f8c09c809f06760ce439580851ca20d8c39582c1007e163c1598177033a2b1c5d68cdd13421bd40ae81531cda2c2404881bb1d021afc22d4085807e163c2a28e3b11e60214461888306ca2132042c7ff111100ee09c811702ee0edc01d85970dda188a01dc1170e5e0fbc09c80a10de612bc2ca8af5043e0edc2d584fd05660cec65d8ceb19661fb42fb852f0a7e04c44cd8085037600ec2058274822f045c31888ea8c67151c1ad463191121ca419c862b8c560ae4462462b9a6223ca08bce6f0672045c3158883111622341d788268c5718ac0a8863111861fe446246319a62011447a462b91de22fc3f188ec822f222437983b91cde0ce408b8151117e23b436483ad150a207c661879b06320b1c1b3816d0f81045e46083ad0d3e0a743b58829022d188e1b384af87de0cec25781388bef1bcc3f682790d2d0d6e6d6835b1a6d10362ae8052807717dc206803b0c0917de05a82d70bee1812309c05b13d902ee31780510b9202ea304c025075a23021fdcc2517a607bc5f940bb80a202ec1fd460782a21da46d4460584d609d411086688c03015409f4495892a216424b443d8b3210f22ffc9290e52360c49345f18b5a23fa2efc6650e7e177a2e8cd210bd90b5e16b8274881307342914269998a0b920acc5970362010c20485d50c5e09a20a9c17702b2370c10f815280f313f403c45378b320bd42988a268a27370c2068e08891728a4189440f81fe06a21f5cd2309150bae6e480611b2e187c17583ef07110bae1758dc886bb2e942e88af483e307e428940b982c20d72059c0b9016506c635781b081e317241f5406b80d6364a00ac01501e104ae2b5812a809307c402442d5803e0b52101c585081d024e29b809283db07b4101414984ca05222f7c765118116ce39981db02ba3752259c675136506c620681b08523118426f85b301960a12014c1651b9232d401441c182320a440cb41b3838212cc0d9417f82fe2c8a1a9c17106a6383a2f6c0cd05ea14fc0ca43fb8a8e0fea2f5c59511f1131626288e287a70aac1e945c58b8a03aa2f4c6c508e1179e35086a5116d0f4e0aa838d07a50aee36282ba81ef1b1423886a501ed0c4646c89cd0622238a2f2c5450b1e17122f1c6f90e61178614284988bbf02c46be45d982da1dc22e9c8f31112240446741f795ce2fd40fb8bb889b313f426c45d19a0232ca2e3c4eb14fd171659d87b91319148e36487ce8913195c44443dd89120f7228fc8b511be148c47340078d3a1a8400388e68947106428f84a308b116de20c854908a510e62c58a1681470544051428d851a10e211cc23915ad169e0c481a4898326f44df89c5098227222cdc99d0cd510e66538b110872328a11ccb0304722bda090c159156903a631f81210dda03a22c6cb2b16d614145b9409b8012026c503458998a22dbc11c8c788afb3134639823916d115e65b38b348167002c0594227845a089a2bac1091cf111ce5d58d3908e515ce2b589c6852f07140e185cb1c950a462b58df4810b1324042428d8522329421d8b0e85170a2c1464291886a10dc589428b85222e141458b8685230a5c1488c58851b2e2c630828d18e515a644e81cf11850a9e15388d6844b08b411244c98b56) (q (ReplayFast.packedGroup 6 0x13e055814310d9010e1ad854700a20152018c0050d360cd400c84d7004a0adc39686ed029a00ec021832d06420cbc6ac836306ce334c110826104be15dc2b881790cc605bc2ea805d03b22b24027854b0062300c13f4031806201565c6851c809f01c408d811f09c60372021c005066a009400c82b70dda053401d80430b2e0d6c669852d0a5e151c199862f05b6013c0a1803d00a21122027c7ab00aa1472021c005066a0094396872911ce1bb40a688eb11ba010c3628bbb1171010e23888b4800b006415b80250dda05341dc820b000a05dc13c8cb306d20d9c04b80c905fe2eb4486870d04e9001601286ed0772006415b872d0e5200ec0218597152a013c1378005022d013e436826106020d8a002c02507721bb40218a95000a006415b804f029a1ca401d805706c6098412f8313026e01d40308a3900c6059a03ac4fd0236047c224862f102a183c226860080c71d7c3cd88c1132e222202bc59705fe0c0423a851d0c5e01565c684488087009437683b90416001400c82b70e5a0534394803b022e010c6ac836306ce334c2bb826104be09bc18981451d5a00c40b1811f089218bc40a84428087045c47382ff0602009c0ee83550a76076c2e48078804f239c71d8a39004e1b74579806100e900661f680250e5a010c19a80250dda1ca401d805500320c0c689811680330f8c01286ed029a01540218335000a0ba4394803b03e605dc2d9836706020b6417f83ef19ba0064297849f11cd0066376817706d208840a687290df20d1c1e78cb319d6337429a853f00321c3433184410baa187430f8afb113e0e1c44c4019845a09d416b8e93003227bc1e88081035d01561f1804300aa0c0c01286b3066a1bb41b3817700ad01561f180250dda05340218335007601540bb836700c6021454a406380aa0fbc4738cdd029e214c03180759a7e23aa02ac0250dda013c0a68043066a0014394803b0346020c54a808505820d8c12f8261062604fc02a81dd07be0d5429d873300b618644ae82cf02a627b42608bc280ab13f45128547084227a403a8a090122015203aca25034601d40718447096e077a03aca250532111c57e8deb096e1a042a88074810b165c18082ff08ea14744368a2501ce0faa041c043066a015a03cc08302d5015e473885311d628e4705404387da015c1dc83b5004a1bb4394803b07de1cb438587090fc20d3c021807d03e61f8444780d306ce0c841af8079051101f604288e68087015c01d80250e120d3c110872907720fbc3f0872d0e161bb41da804f016a027c4a1851f09fa1abc35585d50daa010c1968321067a170c30d82c106ce0b3c25e857100ba12c4286807d0982309c6128b8117e6307c0f88aee808704ac5018033008618bc27b838907f6153c182412b84ea28942a3855c816b015c01d80250e120d3c110872907720fbc3f0870b0e5a0ed437680b50d5e1aac2ea812b0642250419e861b03b20b041b384bd065202c4492412b8d560d3c11086af0baa1b54376804f02b20d9c19981790a5e056c745812a82b31aac1a782210dda0b6c1af80790d0204ac5168a0302b104ae13a8a250162050c40040d386be034c2798037025502d61da81470fc222d406983210169034e1608b951a8e283c24e40b58d2a33f435e8a250cfa12d41414085913e223c1f8889880af0094376814d07721ca401d83ef0e5a1f840f983b907de1f84042894300760094376814d076a013c05a887d01a6015c28f85970302334a042c3b907de1f84012872d0dda0534394803b010a07ce43f8849112a227c1688898810b00941dc83ef0e5a1a6c376814d076a00ec0f98d5906c60d9c669808504be15c44fd8cbd065a05bc30d8c030a3e12c403e827f9aaa054c5e241f3804a1cb41dc83ef0dda05341da803b064202142cb851e810b1bb40a68cd303020da42bd851f06b614ac2a3862f09ee12dc042418184be2894319851e822f060444c409f945a0b5a048c47d089101d6439887b096621aa013c81f10521e6c56f8cb5022d00960138025033a1cac01d8347050e024401f807481230094013819d050e0fb4395803b068e024403ac07511cd0246012810b00760edc0ce834119ba14bc0bb809f173a024413f81f2850f009c012810b050d07ce2c781f2843f1cac47941f38b4a0244202845a827b018c1594027804a00ec1a380270e5604f401f88e7033e01d657d8074827b0094013872b007e239c09e8335017f23c42c588f3017e17a4440413d804a009c39588f1007e239c10f81f3007e04f210fc88d118a265c3cd881f05e504f647380bf87661c52013c02500761cac013889f109221fc712889c804f009c012872b066a0cc44448151017e04f447a40bf843e239c04f84bf02a2018c15480bf01ea25943a942b3855202fc57382b316f9087e0a886a7043e0ecc45c43319096215c423897910a9009e1f7802685e738ec718427f890a09fa013c3e3004d0a66224878305e50a2606c81de85070364179421f916e1c5445c40758a4e227a013c3ed0772009401d872b004e0c041858d5906c6087c03a82890662112414c8bef05062f3a198c1dd03b60cc430c8ead00b6339a144c62f09ce32ac55440758616009401d81270062139c2a48075081a3ab2013c0250e5600ec013828705322fbc14c8283179e0f7c3998c1b05122dfa141caeb0506) (ReplayFast.packedGroup 6 0x8c40e44003803600141da806300e21ca44648a510de6260c19c83ef07da22740018057006213e474088e7116e051c03a400381da070c74d8cf90072000a018c3ed07de001402b866f1352048c2ca803100a20152038c339066a01c41da8293000a3aa474d8cd3052e337a038c335008a0a4c03888e7028e0fb41f785ad00ae1c2403e88b500eb1f7c5ca8323064a0c840d68081147610fc4f74071852622d41da83ed00e21bb41f683ef000a015c3848c03064201d4317889b010306b45dc8bc503de2ed202bc3ed07de015c03cc079048609445fb40799772092c5e340758c7e2072038c59706c6396c10682db0e12182c436400383f6046c001838903da09241268c0c80c70cd419c83ef000a229400282bf00c622d4376800500e23aa40e181c5059a1a6c2e481b1087a147a038c853055e226a031c01b11e101765998b3504862cba00dc01b008b0014452401b8036239c02286a100b901162f8801b000a23241f786f9008a239a02ec05d06f2233a02ecda5119d011635d86a1008a304202bc56103c1006e19a801a809f0b5433f401b800a229400d833907de013c2a3862f116a0e041fa404f876a0ce42f88a5107da0fbc37c800507fe013c0d940558c72166a027c66f0b2a13e44d48e810bea36b469b85d519c605e431f836c808b0e0445a404396ce3a9c2bc403b918234c4444402f9d161b1c13a402791e634c44754025858212541b1401b80ae233a00cc0bb11d5002e379832906d100161f7800b003639bc19c80050e52233c460884111e5002e00d8019027200fc397800500360ce47378019027200fc19d8025077a002c055895a804b009c017802700ba0092017c02f1175002e15b895b1cca002c0dd806f19ea104a00dc89b00760cd400d872d036d00ee01d801900360d0401f81470e5a00fc47386bb008a18bc4888043116e1a9409d8bb2808b1cac01f88e7033e33a41f1883d017d010e37388b506ee195201dc01b000a010c19a872d11a21cac01d40438032006c01f88e7000a22a4395813b11a6393c39688d0803723ac00c801b00860adc00288cf008a06641dd8acb11e6238c32786c5075235b442189110cda237a022c0050036174a021c8c11136006c00288cf057a23ca00dc729000a01c402183350036018c022889d118623d42558dce808b226c02183350036011407788c4808b006c0e888f28037006415b8043008a001400d404580860cd4002810100e2006415b804511da230c4458db307461dbc0c287e90f3e1024175404591d60cd402289b51105011640b8888808723ac478805700e1009602a88c2803706641de864f001a06fc0558aac8033006c00c80250e5a0ce400288bb1cde230c3958a6b1189009600d872d0036006409c83e31cde0cec19c80051ca2010c39582c9108223d41bb80251929010e468872b11a60094413402f808a234200dc0190672230400c801b1cde001446788410e5223ca00cc0191135006e00c801b0676226a00dc0050032010c19c8e6f119e006c01788c28037001400c80430672233c73781390d92013c02e82c9000a0f8c1f78e6505be01d400d8bfc80eb1b2416481551d1e2b0c5fe88db1cea200c2c288e080bb3454444404f90aa2144731884e8087223c449889d0e7a226200cc0430032001419a8729119e23cc429804f1181010e1f6805d00e201d41f781e506820eec4798563008501d602e807111e61b144a2888880e30014467405d8e520062027c05d0f4d00661f680188077234c0e888ba8033013c00c80050e560f8c19a856300760cd4077403b83ca00ec462404f803200141f1872b11e2158c467804f19060ea4479404f809e233a031c0250752231201dc025007500661f6801880bb0b2c41f40578e7a22d202acac31181006600c8005066a158c46788f103c2013e1bb88b480870ea45f7403b839e316c69583df0e6631a46488295171100961d083af11a5006e47688cd06ee22ca00cc8eb0e5e00142b1802503ca16a400c83bd00aa0d0418181e107de2fbc5e6801b17d500660f281a306820064021830d14ee00ec51240258e5e0f8c0124027910e23b445f88cd0f5e22ca012c5a903ca0014013802500aa158c027405587de08ea027c1e1000a0fbc0f28e65179a2fec5f785690df62fdc4cd82e717d60d24467402583ca068c0128043060a07845fd8bef00aa1bec5fb89df03ba100c5e640438076214c1548042807707940ee835503b61864309803a808707945e688530ad228e402185871c29010e26888de804f0014021804f160e079448881e506822c1c09383ef03ca2c1c3178026809f239c00c830507de013a02ac9af0742267a027c1e5047612844d78e9f133d010e0f28341034600945838127007707943178911004f0194578402591ce00640d181e5004a2484350813d10f100961828bfa803304c44604005804a1cb401287290032001426b88eb11120ae44794005804e001401286ed0e5200ec1a083031a261cb408b402780760d040028303004a1acc1868019056e1bb439483e307de1cb41b38177004e0d5429d803183ee054c57181f9178900161f183ef004a006415b86ed0e5200ec3968005066a00c4447807d0b2e0d6c2a38cd30c5e010c190836304be300a021c6ed029a165c669804306b614bc296852b0d360ccc16d804f0236047c584861d1979)))) (q (q (ReplayFast.packedGroup 6 0x21408d800c81df02dc00186eb0786037438f80ee81c335ac6ea8cc50a7e0b8c17a832680cf000c4a880ea802319140cc806701c100362d58683129e004400681750afe14d4403411b9a660102077c5fd015e000c2d58177014206ec1838cfd0c2a1fb407784fd031604142a1850d093103ae001872301d6031c0988185016a010602080f902060242020c0c90236193c73280410122041c2f04131800604e4020803302621ce40ec815d0b8d04e6391864f0263066c39c40eb80061c8c44b87388103118426f80cb00061664375853702ea020205ac5f903b902661338369077e0d6204bc0a702ea0262040c5ab0eb600ee00b82850082125a013c30b05fe04d2002c5dd086a180c3e24003813a001400188c102aa009c473858311e600ec1d780810fe236a2040c00311821b2c3cd88130632373c6e682c7119e1b84689402791e6027400280031182011401388b5012e22242d581551c6a020446788f1076e05dc37681eb035a0da204bc09d000a000c3154027813a001400188c10b5a025c0138888812f025c04e800511e223cc00185ee812f02740028003118205544798097119e02d471c40978d66165c2d584fd008a025c0748cd2813b235c04e865d000d027604e88f3073a037c4c38138813b23cc47580eb0e620274227809d119e173c37686c50b1e151427e85a503c222d448e8889077e05dc0af8d6b06b607ac1b480bd0d3a1abc22e86490db2175440f891f083e1f5409841e18d3215040f440eb91e6078446080eb03d9078647981e103db027446741e18bc623c4479854103c21a640f4c8391111078647388b50d4a1b141ce8a3c83bf08b440641dd845a1cea017c02f1149076e1e488a483b30fdc45241d199ea22920e7cabf1149072e24588a4839329f445241c7845a0d720e2c22d135103a611680e8838708b42b641bf845a101a047c22d011d06ee0f488a4837308b41fc40b3845a02ca0dbc22d1c5d05260a488a4802b08b400a40e1845a03820d9c22d159906c61168626835f08b432341ad845a387a0d1c91b1149067e1168998833b08b41144199845a3a820c6c22d1a0106161168cfe830308b46fc416f845a341a0b5c22d0589059e1168d0c82c708b4657415d84ca22920acc1bb1149055e0df88a482a708b40e540b1816222920a7c257114902a605488a4829b06e44524141845a071a09fc22d038504f61168222824b09ac452410b856a2292052c0a5114902ae05588a481d70d1c07540f7829a229205bc6671149027606f855f0725014e0af841e8097094c02988a4800f214c003800511d6012c0cd88d711e622242d086c5073e3584500891d02a218dc44d88b5103e1d7c36e8d8b02d2176c09b801d12720cdc47388c109f625ac0ab852508660122025c8eb000a0494025809d11ad02be05788a4813b164c67488f31112236436284cb11c602dc27d809c816f236426588e308361b142d0839d088a10bc38b88df122220fc422891b0a4a1efc4528155054a23041ea8b3d013f0dc4467404b800a23ac092859319d222d446b88f31112236436284cb11c6012c04ec8e7156e111446f404b8996238c33a80f6800f1cc4002c8eb007e23cc396804b033a23c43718853000a229400388b507021954147809d11ce207c46f85450faa139c188400791e21b8c0028007107e20d404f88cf0dee333446040078d8a06744788005114a1fa400388c1021625dc2ec88ce813f23c400288a506f21c0c21c88df016e239a003c6c5033a23c400288a50b4a027c6d38e31119e001c47383b702ee2b1c66e89a1028215142c784d91bf2057471683af16e9012e01f88f30e5a222447886e30096214a09cc55f07b504c647184a511b104ae004812b046208bc536412b956608dc53441279666092c59c4123847e31a208fcc2d173e2e6a028c6ed000a217a018c209006224242c682331752141463a40318062014448540978dda025a08dc0ad0c9d01e603c8c0d177a091c5f640818d8a1b8c1c08080807f0fb4479803f0272226c01f88e7033e001408d8ce909ce1cb42c0850b03ea23c208dc11b033e00fc09c862f17ea001415188a4823707944884117800a38aa080c781136d03be6628d6b06b103b6296853d08ae121422c40e78e120bc2071c26d041a229206ec75d1149034e2e48e84817f066c1e187ec8177093c61e40b78a8a214c39588f30d8a2514444819d139a139c47182bb11b1027e04f8d5d043d027e47881550d3a1a8447380bb11ae0014452809f06f223ac01f800710a604dc04e88df160e01940b3875f10261e9c10f409d88da0274328866f016e2dc205dc6a111ce0eac2f288ea816b0e940aa86c90f4e20fc3cf8319058e38d445a8d5d0d3a1ba418a8137016a235c24588a506e20e6205ac3a502aa1e9c41f879f1c6a22d42918b2104b20cec4e0889a80530554014409f8006230447883a1000a22941bc829c812f0edc0c6401b803613c2048c1fb010b09c4452402b805630345ed848f17d9020e1398511114901f61c68d0505921ed43de87a515be01f46d440818d46203a03ec5550aa60d4203ac32b064a0d8a038c369063e099a031c8d7116a0dbc467405786ea0dec4634055824a2222028c231164e14145aa4031849208f45d3850518d5000e00288a50672226c151833503c2000c1ba88b48007000c467401b8fee) (q (ReplayFast.packedGroup 6 0xf1445a80f715022e5202bc0b7010602bc02280030e4e06a2009c0b7008a038c00980dd06060d8c02d8d2104ce05dc04181790d66015c295852f0a9612d41b180af0b8208440ff80d900be073a02bc0dd00260c0c05b8083015e0d8c07185c1016e1bb4231801301ba0c0c041804500b60d8c04380e30162084c32182670aee1bb402b80591489016e00980dd0606099c0bb8363016e020c05780e3008a1c9c42e85c080b3109c2a1805b0c39004e376805902f20da405b80830162004c02b80dd008a33ea02cc0dd002202dc04180af039e023c04a8099008a06844b18075116a0d140b08071172a07542bb85710d2a0c7c0ae85430d7a109402c828b01a602fc17b8bb4813302dc04180af008a037404781a1012a073c00880e30a5622d45ca8695068a1af410885fb06b202e406c80710ae6137426d854a812b037404780b7010600440578045012a0d640d08b951169025605b808301ba1aac3578011011e02bc02281a1012a0f9c2438634812b1cdc5288e09003319cc00c408f8dda05dc04c406781a2382440d4011808a019c04a80b701060044058808e812b372c07b40118022019e0228038802304b409782670a02004c05b8083016202a405780e3008a166423680670b521bac07b8967070a15fc2408095034e035404f82c303ca156c0ff830f08aa028c369813d0e46051c008850304f6308c6108c1f15da11cc5e840a381ca0f1c5758c150272304a04fc04501190256009804501ae06a4090408f95ca0512046c2110585022e10d8379068e1be40458b43011a14244738c7b0d4208944e88ca8811b2d0c04a850918f5022e04588e7156e0d4c444408b91ae0e3c15283d913c90226046808b025204ac2414081834e085200dc3ef003501e63ed80d902fa289a03bc67705d9014626185b10ce101262d28ce900ee16fa01bc037009213b427281b2809300dc3ba858f0a8a17d427e85a50c6a00e429c819b03722d0c43380ef017623c444488d711b20dfc21d80a2807f10ec11c40398e4e027201bc5450b4a023c4dd807c804302246d581808037008400d885907da00fc01c8a4900360084022803700f100fe010801b011a0fb4022803f01d602040248078807f041c01f80450042006c1f680391726027c0288bf10676059a04fc03f0042006c3a485eb02290146473850517f6274408b403f87da008400d8185008900e6010801b10b2008400d83ed008a01e40f1809f006f011404681b7007e00e4185874102c60674316803700a21cba04fc02100360fb402280790e9200e404f811502ce04fc0ef85eb11ce0f44125811e803700841f68045003603a41078207177903a61f6804500360084103824080430fb4022802101d20444124823d17ad04465a48bec81d32d145994021808a0fb40c58111024e00841f080450e1a03a20c5c9f5148e09245254127824e30345fb82491671049e0c58255024d062e5f6824d1669061642c80788093172c0d8401d803a01220b5c22b0d0639720aec1b5173105660ac821681271c7404941578e3e299a0a9c54d0951014e1e28052829f18341e6873682971c942b382e0829335ac134405382be009a01bc147011a05ac2ca80370e82052c01180528283056c013413d82b60cca08dc11b0af904e621b88d8822b00e408a4131872a00a2092c10f1375048e11b89f88237048c61c824f0235048e2be823d023715f45a9823716810456022815306760502070c0e10c7a06e426a8707090503863868493168500ae070802a800b29544ea8a5714a6001452f41078e52000a078cbe1181208dc5e1405d8a6a14c4280805c8177162405d823d01e102562d284fd0b1e0252078c237168d02560d681af012a04f2077c1c50c5102ee05d8b5881d718fc04040e180360384124824304622edc2168b3081c32f5c11e8237166610b45dc401180222f1a014c15507b60ec43da87b90f7a1e6c3f48b2115be0c6436e87610bb600a2063cd6b081e1f8205fc1cd035502d637980be80e31bb4038409f837e0112048c5cd01e100fe395803e8103089c022407d9cb60492033c0450e6d0056280801480bb017c00b4021804201741248244804301745f6824f17710016010800480af0ca41b54053835a15fa020c3c3038d00f61b7807c8067015c4548371115500c62d58052804f1b4c199401197922f045bb8ae308ee2f0a007c09f11ad0036075800d00061c8c008802715ea1c7c04083270062046c0cf8cbf001e185c1728033007900c60408327000600343918011004e00c457a871f198a0b9401981fd007b0ccc19f403382be0cfa013c18d03320384050401180061c8c00680670b5a009c0c680110b321ce2013c0030e46003404b8033006206f401e8639016a020433f86150c2e009c042403d80061c8c01881bd0c9e2bd400683370a522dd4087803d0082323c1188c808083092c091403d993a31cc11a8c82806300340018723012e00cc37280310082024466281c3082e034a018c1670bf202d4384846b02821664594803d0062239a019c0331b86193c0358115021205042fc8090810b370c17e8016801b000c057800d029e057404281570e46025c6e180410382193a04bc0c7012d0216001800d021605740578d470292126408c81070e46064a006c06714b200343918002801b020419380ef016e000c3758599015e) (ReplayFast.packedGroup 6 0x41c78009106e239a004c0090e4e1bac00088d911d6004454a801906e202dc46f84cd0b0a098c28a8a15118100663758a950032226c18b801f9b2e33b468240198a2a2abc2c287b911be0ab405b40118036165c375800100120d1c031872711d622d401e88c1078a0f34008870f071e326c0a786288023036c1c78c9a8013006c3938001068e236448888eb001223040af83c5066e018c1c7801b0a0e301421d81a900d62c32004c6eb0d920e3401e8155116a1acc54a8009058e0c643d08adf04020d2c2da4009807a22d41c686c900520a9400d8315016e072c46f813704ee331c7244001801200044a84009803223c2000c01b0b5a1ce446780a1058e002c00480010fc201ec6bd85b480030004004c5ad119e236400484cd003e237a000c01b119e00ac00585ad01420b1c57a88d90b6a1fc43cd800100f635ac0b78011018e0b6c06680c9020638b47438db102b100062da87f50fd21fc43ea83c301421bcc6fb83a70d821b3436880bd019a041407f86d90dba238c000869d0866290421e88de8057214c00d88cf0b5a2364269893b0ffa1d541e1883b017a157c03280f48033233c01588530032002c01c86f90b52057c36987e11ad60a6c52885bb1a7a22d40ab8ce706fa1a8c35d8ac48073113c005403780360d0a015c8cf0df2001c00d83c315ea066c26582f9167a01045d2864f0156339419389df016a07241a1402180360a9a00fc01b078605dc379853712ce118417d85330a0213fc02380cf1c1212b404840198036287200bc57702ad005614d88f71169004e00d81a88023006c6bc80a08017006c46b400991b2238c26388ea800f006c39c400580360044330800b000a007c3848707002600242468491015a029c00a800708aa01b400b4007800a002c00886610012001c00f80130042006402a4015810e140400a80e080331cdc0538491091a021c57a80f1005600642e8831c805714040b980e080330d3408083711816006448840218e6e02b4248848d010e043c07c81090256097407081a515ea0624010834d02020dc414688d8804312344c24007803e037c2d68727000d002601c8005003e004c05d802b00fa1b94004806f0e6e008457a807d0086046400788d9007e14e2004c00500fa1b943ba800b001202743938337118223ac019c6c90261006625f800f11b2153414640098056001400480110e0e007c00580870066006423f848508de00dc29c81010042032c04b8173002d0066015800500fa0044384801f07d215bc00c4033800a01f40158011003e198420a83e9013a1c9c00cc101003100ae002801f09d2004c004807d00221c1c00580870dca01cc22a80ed08de00ac04e8727008e169c021402b8022007c2748013000a01f4372807308aa11fc004800b1602348408d833700421a1c2944021834a010a009c00500261b94109801380221c1c384801f0016021c002807d0256004c04480ad0906005414280210c5e18a42a681d70c22021401c81a50429008638480ad0e0e005414280b30922196c5838933150601b422983130a921cdc0108d790f060d0c1e6817c804301b44998625040a0cdc1f28085078e1a5a00ac087025a0054189401f807200144dd81a9042900460718083000a0494008400b8016000a00cc5390232010a009c07d091a038a004c009013608f4091401195a20012005c7290dd600142cc801100fa038c044812b0cb6198469a80190016004c38488b5015a16a4241801f02fa050c26782f106ae3a24171401f802a04b4178401380320044009400b803200440058013800a1c9c040400b802201f400280e30dd602240568019025616a42418013078229441b1800b02f20b7465f860d02a60d12009c0e3154a04cc0094019802201f40718005025616a43758483091a05cc19f83c500fe1c9c45a8709003202b43058021130a0bc41938148803306a4015401381ce22d2008c33f0032004c0088019000a1b9408181ff15ea0f14019828a8033001437281ff00221bac2d485990e4e006457a83c500fe057c0298e650bda079c0274019800a1b940ff82110426004437585a90b32006405380ad022603ec02e80f115a2120c248874108aa007c08084cf097200cc09986730562050200fc8b5172a0dec18f828a8033010c00240138e4e0692008c9bb000b011405b8083015e000c39381a90026001400186eb01ee00441818069119d004600186eb01ee001400980110032399402d88b48033000c3758727000a004c00880b7010602a40578599116a2e5400f81330296289c00c400580ae000c37580f70d5a1ac405b8083009a00441818135000a019c0e7400580061c9c05b8083015e011402b80e3009a0b0c00886eb01ee0c0c09a81ff0422156c3918463152a1c8405880a90b32001402c8391039d016606b84210c3a2912002c1a901c60b0c0f287230e4211b427a8df30a9615cc00280590126132202ccdc3031d01362cc8045016e004c02b8083015202bc02c83cb0e4e1bac3918077034e03dc358805f13fa01343e98079078e1f9451d8a5b147e275418a81d280bf37b42118a4480b302dc04180af11120e2c001885311c61c9c06088ea80af004c00880b701c6020c022805700b2354c3424059808a354c02287370dd603dc45a8b95063e2a0202bc0130022015c02c800280b734445ca40598dd6))) (q (ReplayFast.packedGroup 5 0x16a427e858f0a8a16f459d876f0f72060c3f78465072e05b42ac88e305420084140857f080a07242918469005e15d43d0879b04021fac40f8d8b0946112a002c00d000600142c8801b11121c9c478847b00150036002859109d6000c2d486f3001e239c27e854504fa362400c8429003e230436983c105a600340ad87c90279007e00788e7000a000c2c8801b0de609f4471854511122cec3b7818680330014001872711e2164400d88b50912002a007c003000a140c00788b5028e04ec39388b50d4a140c47886bb17620df4005400f801e000c37980050b2213ac2d48031118229441e0875905a6279c10585770af605ec00c8db1004e05040b080ad066e00ec24b849b113618bc01a825b0891006652883c113ce1d640bd857b0aee1bcc10582d30b2213ac2d480cb0cf200641488025050a00ec314825b006a0cdc08e801f113500c600180050b22006c0188cc30f36005c41587bf0016276c4444031800a207c00bc0030d9238c439388f0801f13ec002800309d6152439388f10d4223dc45a800d1182369c3648e211052202403083f309c2114c0aa88e30832167c3f5400d8da629441e0875905a6279c2bd817b05de2c6409e8ebb1b6100160058031119e00b4444801711d6000c02088e7000a2304364838d104223c401e8837116a003c0d18036800b1b4c1e2802b001a010c0ba816b000a001a021c15f078a1bfc0cb8d33020603e403e40418b5213f42ca854707fa219c20e850f11821b4c015815f0f9500c60168889002e13a400180a102ee0b1c02088e709fa165458388010a8e1a5435483090c5a05bc01881da808323ac0018cb517761fc445a879b0eb201ea00bc003002e00fe016888880372a64000400f8036003a006c01b001900e600d8062805b006c0bf402b80360f3200fc1e51a86112200cc2c106ce286419440118da6057c3b340098336204467480018036235c00c88c100120f14000801f00360dcc2af8065071e320c0468b0c80130f140af8001003e005c004819b09962c94008832701a6151435b837311ce1a8401640198032007e00488f0803323640008373002e00640cd80388033236401586c90f6a000400b801f1136119c45a882106e600e426580190036238c045859f0836042c558851680730f4c429402b931a000200cc2a1002e0024000834711ce0a9427e85450b1e18d455b814d009600640528a1f015604342d78dc30e42012418780c4803f0dcc310801e803303f40e8401780361ce4004c00b0e4e002447540118b52065400b819080130004008836f116a167400488d911ce32d427d85830fe21fd428a87e91642226c4e183168023) (q (ReplayFast.packedGroup 4 0x28ac002400180220002002c853001200fc00180070dd6003400785670ce61b4c004800511be23ac2c28da90fea2c843f98cdb0fa21fc43ea85a90002057c1eb88e308be130c6f484a70832148405e84b1032e239c2b5847902ca1414028400f8012001446f88eb0b0a000c6d487f516421fa43f8879b0016003c46780df118210c41c68da71b2e22242ed8001085625246e4801d0a45003e00488eb0006001446f858501be005c4448001014210ac1638da90fe21fd43cd87e91642006446086c91b2e05544a48da71b92003c18d4019801223ac00b88890006001446f802b1ad619cc05e80cd0406238a00bc00900590036005800911d6000c00683c30782222421888c0801b0e2c00288df001223ac2c2800301be00344448001078a10ac46081551b521fc43fa879b0fd22c842918d9702ca05a46d3800f8bb60072006c8cf0716001446f800911d616140b887728013000c3938007800623c400688890002001c0048a991182163c0aa86c911ce38c4005881f072a20843cd80f3119d0036478800b001a195c45a400d80160e6c00588f108f60544001800d11821d640b68990801b23c401685a30d92003447384fb002e38844a38809103e018446c83f30a2e13b42db400d800a237c478800b0d92000c10e847b02a2202c379802d0b46) (ReplayFast.packedGroup 3 0x160014000800700060024007800d15ea2e943f08cb3043219cc46080bd05560e5414f8b78801b003c00080050012002c467801105560e3c6028bef001a00e2008c00b119e000400288eb11820e3436482ab0051003e0038003000223ac0058005078a230415580328003002c00280070002000c473872711e21a842c582ab0822233c00a844e8003000c39388f10022003c45a854509fa002c0028007078a000447180230ace19cc1be82ab01860f72008c00b000a001c007829b078a233c155838f06e6320c006c3370019003e460858f0a8a002c2e28004801b037c2ab400981be004a003c00b1112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22787 : (runProg 6 (evenMask 217) (s22787,get4 s22787 0) p22787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h56 h60 h64 h76 h78 h87 h92 h94 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have good : Claims4 f s22787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,Z6052,Z1022,Z1022⟩,⟨Z1770,(R Z7348 u16 16),Z1770,Z1770⟩,Z2575⟩,⟨⟨Z194,(R (R Z5060 u14 14) u78 78),Z194,Z194⟩,⟨(R u23 Z1154 23),Z6360,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1976,Z7608,Z1976,Z1976⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z385,Z5201,Z385,Z385⟩,⟨(R u92 Z1336 92),Z6801,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3181 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5469 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1537,(R Z7062 u16 16),Z1537,Z1537⟩,Z2329,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6118,Z1077,Z1077⟩,⟨(R u107 Z1819 107),(R Z7378 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z272 u14 14),(R (R Z5089 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1201,Z6432,Z1201,Z1201⟩,⟨Z2006,(R Z7774 u94 94),Z2006,Z2006⟩,(R u60 Z2958 60)⟩,⟨⟨Z406,Z5298,Z406,Z406⟩,⟨(R u92 Z1388 92),Z6872,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u43 Z2223 43),(R u128 Z3244 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5701,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u23 Z1583 23),(R Z7193 u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z6240 u16 16),Z1105,Z1105⟩,⟨Z1867,(R Z7425 u94 94),Z1867,Z1867⟩,(R u113 Z2718 113)⟩,⟨⟨Z309,(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),Z309,Z309⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6574 u94 94),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,Z2050,Z2999⟩,⟨⟨Z505,Z5366,Z505,Z505⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),Z6938,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,(R u107 Z2240 107),Z3322⟩,⟨⟨Z927,(R (R Z5812 u56 56) u120 120),Z927,Z927⟩,⟨Z1611,(R Z7300 u16 16),Z1611,Z1611⟩,(R u49 Z2492 49),Z3620⟩⟩,⟨⟨⟨Z141,Z4793,Z141,Z141⟩,⟨Z1131,(R Z6284 u16 16),Z1131,Z1131⟩,⟨(R u109 Z1918 109),(R Z7531 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2777⟩,⟨⟨Z354,(R (R Z5170 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1302 u81 81),Z6758,(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2080,Z3105⟩,⟨⟨(R u107 Z558 107),Z5401,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1510,Z6975,Z1510,Z1510⟩,(R u45 Z2312 45),Z3433⟩,⟨⟨(R Z986 u81 81),Z6000,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u92 Z1657 92),(R Z7326 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u49 Z2527 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3810,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1027,(R Z6068 u94 94),Z1027,Z1027⟩,⟨Z1775,(R (R Z7364 u16 16) u94 94),Z1775,Z1775⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1158 23),Z6402,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1983,(R Z7656 u94 94),Z1983,Z1983⟩,(R u49 Z2898 49)⟩,⟨⟨Z390,Z5207,Z390,Z390⟩,⟨Z1343,Z6824,Z1343,Z1343⟩,(R Z2178 u44 44),(R u128 Z3195 128)⟩,⟨⟨Z753,(R (R Z5604 u56 56) u120 120),Z753,Z753⟩,⟨(R Z1545 u14 14),Z7110,(R Z1545 u14 14),(R Z1545 u14 14)⟩,(R u45 Z2334 45),Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1093 u81 81),Z6148,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1833 u97 97),(R Z7386 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z283,(R (R Z5116 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1207 23),Z6440,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2021,(R Z7792 u94 94),Z2021,Z2021⟩,Z2971⟩,⟨⟨(R u1 Z420 1),(R (R Z5309 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 Z1392 92),Z6905,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u107 Z2227 107),(R u128 Z3294 128)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5734 u56 56) u120 120),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u23 Z1587 23),(R Z7218 u94 94),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4752 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1109,(R Z6248 u16 16),Z1109,Z1109⟩,⟨Z1877,(R Z7435 u94 94),Z1877,Z1877⟩,(R u113 Z2726 113)⟩,⟨⟨Z331,(R (R Z5140 u14 14) u78 78),Z331,Z331⟩,⟨Z1255,Z6620,Z1255,Z1255⟩,Z2056,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R Z509 u76 76),Z5372,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1467,Z6942,Z1467,Z1467⟩,(R u107 Z2273 107),Z3353⟩,⟨⟨(R Z933 u81 81),(R (R Z5843 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1620 u87 87),(R Z7304 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2506 113),Z3637⟩⟩,⟨⟨⟨Z164,(R (R Z4834 u56 56) u120 120),Z164,Z164⟩,⟨Z1140,Z6302,Z1140,Z1140⟩,⟨(R u109 Z1931 109),Z7570,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2781 u120 120)⟩,⟨⟨Z360,(R (R Z5181 u14 14) u78 78),Z360,Z360⟩,⟨Z1307,(R (R Z6770 u16 16) u94 94),Z1307,Z1307⟩,Z2088,(R u45 Z3121 45)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5408 u56 56) u120 120),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1516 u94 94),(R Z7001 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2316 109),Z3439⟩,⟨⟨Z992,Z6008,Z992,Z992⟩,⟨(R u128 Z1661 128),(R Z7330 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2531 49),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1032 92),Z6080,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1779 u97 97),(R (R Z7368 u16 16) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5076 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1162 23),(R Z6416 u94 94),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1988,Z7664,Z1988,Z1988⟩,(R u113 Z2921 113)⟩,⟨⟨Z394,Z5221,Z394,Z394⟩,⟨Z1353,(R Z6850 u94 94),Z1353,Z1353⟩,Z2197,Z3211⟩,⟨⟨Z773,(R (R Z5639 u56 56) u120 120),Z773,Z773⟩,⟨Z1575,(R Z7175 u16 16),Z1575,Z1575⟩,(R u109 Z2357 109),Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1097,Z6182,Z1097,Z1097⟩,⟨Z1843,Z7405,Z1843,Z1843⟩,Z2681⟩,⟨⟨Z292,(R (R Z5121 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1227 u56 56),(R Z6457 u94 94),(R Z1227 u56 56),(R Z1227 u56 56)⟩,Z2038,Z2990⟩,⟨⟨(R u65 Z446 65),(R (R Z5348 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R Z6919 u16 16),Z1397,Z1397⟩,(R u107 Z2232 107),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z905 u17 17),(R (R Z5749 u56 56) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1591,(R Z7263 u94 94),Z1591,Z1591⟩,(R (R Z2457 u16 16) u44 44),Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4763 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z6264 u16 16),Z1113,Z1113⟩,⟨Z1884,(R Z7456 u94 94),Z1884,Z1884⟩,Z2754⟩,⟨⟨Z344,(R (R Z5146 u14 14) u78 78),Z344,Z344⟩,⟨(R Z1279 u17 17),(R Z6715 u16 16),(R Z1279 u17 17),(R Z1279 u17 17)⟩,Z2064,(R u107 Z3042 107)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z5385,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1489,(R Z6962 u94 94),Z1489,Z1489⟩,(R u45 Z2299 45),Z3378⟩,⟨⟨(R u23 Z954 23),Z5956,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1627,(R Z7313 u16 16),Z1627,Z1627⟩,(R u113 Z2512 113),Z3672⟩⟩,⟨⟨⟨Z180,(R (R Z4879 u56 56) u120 120),Z180,Z180⟩,⟨(R Z1145 u94 94),Z6320,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1955,Z7576,Z1955,Z1955⟩,(R Z2786 u120 120)⟩,⟨⟨Z369,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),Z369,Z369⟩,⟨Z1315,(R Z6774 u16 16),Z1315,Z1315⟩,(R Z2098 u120 120),(R u109 Z3145 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5414 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,(R Z7005 u94 94),Z1521,Z1521⟩,(R u109 Z2321 109),Z3465⟩,⟨⟨Z999,Z6032,Z999,Z999⟩,⟨(R u128 Z1671 128),(R Z7336 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u113 Z2551 113),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z1042,Z6096,Z1042,Z1042⟩,⟨Z1784,(R Z7373 u16 16),Z1784,Z1784⟩,(R u113 Z2616 113)⟩,⟨⟨Z244,(R (R Z5083 u14 14) u78 78),Z244,Z244⟩,⟨(R u23 Z1166 23),Z6424,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1992,(R Z7769 u94 94),Z1992,Z1992⟩,(R u113 Z2937 113)⟩,⟨⟨Z399,Z5258,Z399,Z399⟩,⟨(R Z1383 u28 28),Z6867,(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2204,Z3237⟩,⟨⟨Z811,Z5662,Z811,Z811⟩,⟨Z1579,(R Z7180 u16 16),Z1579,Z1579⟩,(R u109 Z2363 109),Z3561⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z6227,Z1101,Z1101⟩,⟨Z1853,Z7415,Z1853,Z1853⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z5126 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1244,Z6472,Z1244,Z1244⟩,Z2046,(R Z2994 u124 124)⟩,⟨⟨(R u12 Z474 12),Z5358,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u92 Z1444 92),(R Z6928 u16 16),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u107 Z2236 107),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z920,Z5790,Z920,Z920⟩,⟨Z1602,(R Z7295 u16 16),Z1602,Z1602⟩,(R u128 Z2475 128),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4768,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1124,(R Z6276 u16 16),Z1124,Z1124⟩,⟨Z1888,(R Z7492 u94 94),Z1888,Z1888⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z350 u87 87),(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1287,Z6725,Z1287,Z1287⟩,(R Z2075 u56 56),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u107 Z551 107),Z5395,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1505,Z6966,Z1505,Z1505⟩,(R u45 Z2308 45),Z3415⟩,⟨⟨Z982,Z5972,Z982,Z982⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7321 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2523 49),Z3684⟩⟩,⟨⟨⟨Z190,Z4896,Z190,Z190⟩,⟨(R u23 Z1150 23),Z6342,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1964,(R Z7600 u94 94),Z1964,Z1964⟩,Z2830⟩,⟨⟨Z381,Z5197,Z381,Z381⟩,⟨Z1325,Z6787,Z1325,Z1325⟩,Z2102,Z3158⟩,⟨⟨(R u109 Z663 109),Z5453,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1528,(R Z7054 u16 16),Z1528,Z1528⟩,(R u109 Z2325 109),Z3491⟩,⟨⟨Z1008,Z6042,Z1008,Z1008⟩,⟨(R Z1755 u33 33),(R Z7340 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2555 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1023 92),Z6056,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1771,(R Z7351 u16 16),Z1771,Z1771⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z5061 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),(R Z6368 u94 94),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1979,(R Z7652 u94 94),Z1979,Z1979⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z387,Z5203,Z387,Z387⟩,⟨(R u92 Z1337 92),(R Z6809 u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2155,(R Z3182 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5504 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u14 14),(R Z7065 u16 16),(R Z1540 u14 14),(R Z1540 u14 14)⟩,(R u45 Z2330 45),Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z6120,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R Z7379 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z273 u14 14),(R (R Z5096 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1202 23),Z6434,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2017,(R Z7776 u94 94),Z2017,Z2017⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5303 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1389 92),(R Z6885 u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u43 Z2224 43),(R u128 Z3246 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5711,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1584,Z7195,Z1584,Z1584⟩,(R u45 (R u43 Z2395 43) 45),Z3579⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1106,(R Z6242 u16 16),Z1106,Z1106⟩,⟨Z1869,Z7428,Z1869,Z1869⟩,(R u113 Z2719 113)⟩,⟨⟨(R u23 Z310 23),(R (R Z5136 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z6588 u94 94),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,Z2051,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5367,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),Z6939,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,(R u107 Z2241 107),Z3326⟩,⟨⟨(R Z930 u81 81),(R (R Z5819 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1614,(R Z7301 u16 16),Z1614,Z1614⟩,(R u49 Z2496 49),Z3632⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4795 u56 56) u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1133,Z6296,Z1133,Z1133⟩,⟨(R u109 Z1924 109),Z7543,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2778⟩,⟨⟨Z356,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R Z1304 u81 81),(R Z6764 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2082,(R u45 Z3108 45)⟩,⟨⟨(R Z559 u76 76),Z5402,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1513 u94 94),Z6977,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2313 109),Z3434⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6005,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R Z7327 u16 16),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u49 Z2528 49),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z6070,Z1028,Z1028⟩,⟨Z1776,(R (R Z7365 u16 16) u94 94),Z1776,Z1776⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z5071 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),Z6404,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1984,(R Z7657 u94 94),Z1984,Z1984⟩,(R u49 Z2902 49)⟩,⟨⟨Z391,Z5210,Z391,Z391⟩,⟨(R u92 Z1347 92),Z6833,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R Z2179 u44 44),(R u128 Z3196 128)⟩,⟨⟨Z755,(R (R Z5621 u56 56) u120 120),Z755,Z755⟩,⟨Z1572,(R Z7137 u94 94),Z1572,Z1572⟩,(R u45 Z2335 45),Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1094 u81 81) u87 87),Z6156,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1837,(R Z7390 u16 16),Z1837,Z1837⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z285,(R (R Z5117 u14 14) u78 78),Z285,Z285⟩,⟨(R u23 Z1209 23),Z6442,(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2022,Z2978⟩,⟨⟨(R u65 Z434 65),(R (R Z5323 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1393 92),(R Z6908 u94 94),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u107 Z2228 107),(R u128 Z3300 128)⟩,⟨⟨Z883,(R (R Z5739 u56 56) u120 120),Z883,Z883⟩,⟨Z1588,(R Z7229 u94 94),Z1588,Z1588⟩,(R u109 (R u107 Z2421 107) 109),Z3598⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4755 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z6258 u16 16) u94 94),Z1110,Z1110⟩,⟨Z1879,Z7442,Z1879,Z1879⟩,Z2731⟩,⟨⟨Z333,(R (R Z5142 u14 14) u78 78),Z333,Z333⟩,⟨(R Z1275 u17 17),Z6640,(R Z1275 u17 17),(R Z1275 u17 17)⟩,Z2058,(R u43 Z3018 43)⟩,⟨⟨(R Z510 u78 78),Z5381,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1468,Z6947,Z1468,Z1468⟩,(R (R Z2294 u76 76) u124 124),Z3357⟩,⟨⟨(R Z934 u81 81),(R (R Z5848 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1622 u87 87),(R Z7305 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2507 113),Z3639⟩⟩,⟨⟨⟨Z173,Z4844,Z173,Z173⟩,⟨(R Z1142 u94 94),Z6304,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1939 u97 97),Z7571,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R Z2782 u120 120)⟩,⟨⟨Z363,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),Z363,Z363⟩,⟨Z1312,(R Z6771 u16 16),Z1312,Z1312⟩,Z2090,(R u109 Z3134 109)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5410,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1517 u94 94),(R Z7002 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2317 109),Z3460⟩,⟨⟨Z993,Z6012,Z993,Z993⟩,⟨(R u92 Z1668 92),(R Z7332 u16 16),(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u49 Z2532 49),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1033 92),Z6084,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1780 u97 97),(R Z7370 u16 16),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5077 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1163 23),Z6418,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1989,Z7673,Z1989,Z1989⟩,(R u113 Z2924 113)⟩,⟨⟨Z395,Z5247,Z395,Z395⟩,⟨(R Z1358 u94 94),(R Z6851 u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2201,(R Z3232 u64 64)⟩,⟨⟨Z774,Z5641,Z774,Z774⟩,⟨Z1576,(R Z7176 u16 16),Z1576,Z1576⟩,(R u109 Z2358 109),Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,Z6184,Z1098,Z1098⟩,⟨Z1847,Z7406,Z1847,Z1847⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z5122 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1238,(R Z6458 u94 94),Z1238,Z1238⟩,Z2041,Z2991⟩,⟨⟨(R u65 Z449 65),Z5350,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z6920 u16 16),Z1412,Z1412⟩,(R u107 Z2233 107),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z906 u17 17),(R (R Z5757 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u23 Z1592 23),Z7285,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z6266 u16 16),Z1114,Z1114⟩,⟨Z1885,(R Z7457 u94 94),Z1885,Z1885⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z347 u87 87),(R (R Z5147 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1281,Z6717,Z1281,Z1281⟩,Z2067,(R u107 Z3044 107)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z5386 u56 56) u120 120),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1490,Z6963,Z1490,Z1490⟩,(R u45 Z2300 45),Z3394⟩,⟨⟨(R Z960 u17 17),Z5960,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z7314 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2515 113),Z3674⟩⟩,⟨⟨⟨Z186,Z4884,Z186,Z186⟩,⟨(R Z1146 u94 94),Z6322,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1956,(R Z7597 u94 94),Z1956,Z1956⟩,Z2787⟩,⟨⟨Z372,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),Z372,Z372⟩,⟨Z1316,Z6779,Z1316,Z1316⟩,(R Z2099 u120 120),(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),Z5417,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1523,(R Z7007 u94 94),Z1523,Z1523⟩,(R u109 Z2322 109),Z3467⟩,⟨⟨Z1001,Z6036,Z1001,Z1001⟩,⟨Z1731,(R Z7337 u16 16),Z1731,Z1731⟩,(R u113 Z2552 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1044 23),(R Z6108 u16 16),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u43 Z1789 43),(R Z7374 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113)⟩,⟨⟨Z247,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120),Z247,Z247⟩,⟨(R u23 Z1167 23),Z6426,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1993,(R Z7771 u94 94),Z1993,Z1993⟩,Z2942⟩,⟨⟨Z400,Z5267,Z400,Z400⟩,⟨(R Z1384 u28 28),Z6869,(R Z1384 u28 28),(R Z1384 u28 28)⟩,Z2205,(R u128 Z3239 128)⟩,⟨⟨Z812,Z5671,Z812,Z812⟩,⟨(R u23 Z1580 23),(R Z7184 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R Z2381 u78 78),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R Z6234 u16 16),Z1102,Z1102⟩,⟨Z1856,Z7417,Z1856,Z1856⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z5127 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1248 u87 87),Z6480,(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2047,(R Z2995 u124 124)⟩,⟨⟨(R u12 Z475 12),Z5361,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u92 Z1450 92),Z6933,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u107 Z2237 107),Z3317⟩,⟨⟨Z921,(R (R Z5792 u56 56) u120 120),Z921,Z921⟩,⟨Z1604,(R Z7296 u16 16),Z1604,Z1604⟩,(R u128 Z2480 128),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4786,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,(R Z6278 u16 16),Z1125,Z1125⟩,⟨Z1889,Z7504,Z1889,Z1889⟩,Z2768⟩,⟨⟨(R Z351 u87 87),(R (R Z5163 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1292,Z6726,Z1292,Z1292⟩,Z2076,(R u60 (R (R Z3076 u28 28) u44 44) 60)⟩,⟨⟨(R u107 Z554 107),Z5396,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,Z6967,Z1506,Z1506⟩,(R u45 Z2309 45),Z3417⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5976,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7323 u16 16) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2524 49),Z3691⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4897,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1151 23),Z6350,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1967,(R Z7601 u94 94),Z1967,Z1967⟩,(R Z2834 u120 120)⟩,⟨⟨Z382,Z5198,Z382,Z382⟩,⟨Z1326,Z6788,Z1326,Z1326⟩,(R u45 (R u43 Z2103 43) 45),Z3176⟩,⟨⟨(R u109 Z664 109),Z5458,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1530,(R Z7055 u16 16),Z1530,Z1530⟩,(R u109 Z2326 109),Z3493⟩,⟨⟨Z1016,Z6044,Z1016,Z1016⟩,⟨(R Z1756 u33 33),(R Z7341 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2556 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 Z1024 92),Z6060,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1772,(R (R Z7362 u16 16) u94 94),Z1772,Z1772⟩,(R u49 Z2577 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z5067 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),Z6372,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1981,(R Z7653 u94 94),Z1981,Z1981⟩,(R Z2839 u87 87)⟩,⟨⟨Z388,(R (R Z5204 u56 56) u120 120),Z388,Z388⟩,⟨Z1341,Z6812,Z1341,Z1341⟩,Z2175,(R Z3184 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5594 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1541,(R Z7086 u94 94),Z1541,Z1541⟩,(R u45 Z2331 45),Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1090 u81 81) u87 87),Z6124,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u107 Z1828 107),(R Z7383 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2664⟩,⟨⟨Z276,(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),Z276,Z276⟩,⟨(R u23 Z1203 23),Z6436,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2018,(R Z7777 u94 94),Z2018,Z2018⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z411 1),Z5305,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1390 92),Z6902,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R (R u43 Z2225 43) u44 44),Z3263⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5716,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1585,Z7200,Z1585,Z1585⟩,(R u109 (R u107 Z2409 107) 109),Z3589⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1107,(R Z6244 u16 16),Z1107,Z1107⟩,⟨Z1875,Z7429,Z1875,Z1875⟩,(R u113 Z2720 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z5137 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1253 u120 120),(R Z6594 u94 94),(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2053,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5368,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z6940,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,(R u107 Z2269 107),Z3328⟩,⟨⟨(R Z931 u81 81),(R (R Z5828 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1617,(R Z7302 u16 16),Z1617,Z1617⟩,(R u49 Z2499 49),Z3633⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4798,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1134,Z6298,Z1134,Z1134⟩,⟨(R u109 Z1925 109),Z7552,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2779⟩,⟨⟨Z357,(R (R Z5178 u14 14) u78 78),Z357,Z357⟩,⟨(R Z1305 u81 81),(R Z6766 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z2084,(R u45 Z3113 45)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5406,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1514 u94 94),Z6978,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2314 109),Z3436⟩,⟨⟨Z989,Z6006,Z989,Z989⟩,⟨Z1659,(R Z7328 u16 16),Z1659,Z1659⟩,(R u49 Z2529 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1029 92),Z6072,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1777,(R (R Z7366 u16 16) u94 94),Z1777,Z1777⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z5072 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z6406,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1985,(R Z7658 u94 94),Z1985,Z1985⟩,(R u49 Z2908 49)⟩,⟨⟨Z392,Z5211,Z392,Z392⟩,⟨(R u92 Z1348 92),(R Z6848 u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2195,(R u128 Z3198 128)⟩,⟨⟨Z758,Z5623,Z758,Z758⟩,⟨Z1573,(R Z7173 u16 16),Z1573,Z1573⟩,(R u45 Z2337 45),Z3540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z6160,Z1095,Z1095⟩,⟨Z1840,(R Z7393 u16 16),Z1840,Z1840⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z286,(R (R Z5118 u14 14) u78 78),Z286,Z286⟩,⟨Z1212,Z6444,Z1212,Z1212⟩,Z2032,Z2979⟩,⟨⟨(R u65 Z437 65),Z5343,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1394 92),Z6910,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u107 Z2229 107),(R u128 Z3306 128)⟩,⟨⟨Z894,(R (R Z5743 u56 56) u120 120),Z894,Z894⟩,⟨(R u23 Z1589 23),(R Z7239 u94 94),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2435,Z3601⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4756 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R Z6260 u16 16) u94 94),Z1111,Z1111⟩,⟨Z1880,(R Z7453 u94 94),Z1880,Z1880⟩,Z2734⟩,⟨⟨Z335,(R (R Z5143 u14 14) u78 78),Z335,Z335⟩,⟨(R Z1276 u17 17),Z6676,(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2060,(R u107 Z3037 107)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5383,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1471,Z6954,Z1471,Z1471⟩,(R u45 Z2297 45),Z3372⟩,⟨⟨Z936,(R (R Z5858 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1623 u87 87),(R Z7308 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2508 113),Z3641⟩⟩,⟨⟨⟨Z174,Z4870,Z174,Z174⟩,⟨(R Z1143 u94 94),(R Z6314 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1943,Z7572,Z1943,Z1943⟩,(R Z2783 u120 120)⟩,⟨⟨Z365,(R (R Z5185 u14 14) u78 78),Z365,Z365⟩,⟨Z1313,(R Z6772 u16 16),Z1313,Z1313⟩,Z2093,(R u109 Z3141 109)⟩,⟨⟨Z618,Z5411,Z618,Z618⟩,⟨Z1518,(R Z7003 u94 94),Z1518,Z1518⟩,(R u109 Z2319 109),Z3462⟩,⟨⟨Z995,Z6016,Z995,Z995⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z7334 u16 16) u94 94),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,(R u113 Z2549 113),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1035 92),Z6088,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1781 u97 97),(R Z7371 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z5080 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1164 23),Z6420,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1990,(R Z7697 u94 94),Z1990,Z1990⟩,(R u113 Z2928 113)⟩,⟨⟨Z396,Z5248,Z396,Z396⟩,⟨Z1360,Z6857,Z1360,Z1360⟩,Z2202,(R Z3234 u64 64)⟩,⟨⟨Z775,(R (R Z5648 u56 56) u120 120),Z775,Z775⟩,⟨(R u23 Z1577 23),(R Z7177 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u109 Z2360 109),Z3555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R Z6198 u94 94),Z1099,Z1099⟩,⟨Z1849,Z7411,Z1849,Z1849⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1239,(R Z6460 u94 94),Z1239,Z1239⟩,Z2043,Z2992⟩,⟨⟨Z455,Z5355,Z455,Z455⟩,⟨(R u92 Z1440 92),(R (R Z6923 u16 16) u94 94),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u107 Z2234 107),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R Z907 u17 17),(R (R Z5770 u56 56) u120 120),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1599,(R Z7293 u16 16),Z1599,Z1599⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4766 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,(R Z6270 u16 16),Z1115,Z1115⟩,⟨Z1886,(R Z7459 u94 94),Z1886,Z1886⟩,(R Z2757 u56 56)⟩,⟨⟨Z348,(R (R Z5151 u14 14) u78 78),Z348,Z348⟩,⟨Z1284,Z6719,Z1284,Z1284⟩,(R Z2072 u56 56),(R u107 Z3045 107)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5388,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1503,Z6964,Z1503,Z1503⟩,(R u45 Z2301 45),Z3399⟩,⟨⟨Z970,(R Z5966 u16 16),Z970,Z970⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7317 u16 16),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3680⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4885 u56 56) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1147 u94 94),Z6332,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1961,(R Z7598 u94 94),Z1961,Z1961⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z378 u16 16),(R (R Z5192 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1317,Z6781,Z1317,Z1317⟩,(R Z2100 u120 120),(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5439 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1524,Z7012,Z1524,Z1524⟩,(R u109 Z2323 109),Z3488⟩,⟨⟨Z1002,(R Z6038 u16 16),Z1002,Z1002⟩,⟨Z1742,(R Z7338 u16 16),Z1742,Z1742⟩,(R u113 Z2553 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1067 u17 17),Z6112,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u107 Z1815 107),(R Z7375 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626⟩,⟨⟨Z263,(R (R Z5086 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1168 23),Z6428,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1994,(R Z7772 u94 94),Z1994,Z1994⟩,Z2946⟩,⟨⟨Z402,Z5270,Z402,Z402⟩,⟨(R Z1385 u28 28),Z6870,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2206,(R u128 Z3241 128)⟩,⟨⟨Z813,Z5692,Z813,Z813⟩,⟨(R u23 Z1581 23),(R Z7186 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z6236 u16 16),Z1103,Z1103⟩,⟨(R Z1861 u44 44),Z7418,(R Z1861 u44 44),(R Z1861 u44 44)⟩,(R u113 Z2713 113)⟩,⟨⟨Z300,(R (R Z5128 u14 14) u78 78),Z300,Z300⟩,⟨(R (R Z1249 u87 87) u120 120),Z6484,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,Z2048,(R Z2996 u124 124)⟩,⟨⟨(R Z484 u14 14),Z5362,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R u92 Z1461 92) u124 124),Z6934,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u107 Z2238 107),Z3318⟩,⟨⟨Z923,(R (R Z5798 u56 56) u120 120),Z923,Z923⟩,⟨Z1608,(R (R Z7298 u16 16) u94 94),Z1608,Z1608⟩,(R u128 Z2481 128),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z6280 u16 16),Z1127,Z1127⟩,⟨Z1890,Z7506,Z1890,Z1890⟩,Z2769⟩,⟨⟨(R Z352 u87 87),(R (R Z5166 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1293,(R Z6732 u16 16),Z1293,Z1293⟩,Z2077,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u107 Z556 107),Z5398,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,Z6969,Z1507,Z1507⟩,(R u45 Z2310 45),Z3418⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5978,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7324 u16 16),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u49 Z2525 49),Z3694⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4899 u56 56) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1152 23),Z6352,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1973,(R Z7602 u94 94),Z1973,Z1973⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z383,Z5199,Z383,Z383⟩,⟨Z1327,Z6794,Z1327,Z1327⟩,(R u109 (R u107 Z2129 107) 109),(R Z3179 u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z5460 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1532,(R Z7056 u16 16),Z1532,Z1532⟩,(R u109 Z2327 109),Z3495⟩,⟨⟨(R u92 Z1017 92),Z6048,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1768,(R (R Z7344 u16 16) u94 94),Z1768,Z1768⟩,(R u113 Z2557 113),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 Z1026 92),(R Z6066 u94 94),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1774,(R (R Z7363 u16 16) u94 94),Z1774,Z1774⟩,(R u49 Z2578 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z5068 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1157 23),Z6392,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1982,(R Z7654 u94 94),Z1982,Z1982⟩,Z2893⟩,⟨⟨Z389,Z5206,Z389,Z389⟩,⟨Z1342,Z6823,Z1342,Z1342⟩,(R Z2176 u44 44),(R u128 Z3186 128)⟩,⟨⟨(R Z749 u16 16),Z5602,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1544 u14 14),(R Z7098 u94 94),(R Z1544 u14 14),(R Z1544 u14 14)⟩,(R u45 Z2332 45),Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6140,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u107 Z1830 107),(R Z7385 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2670⟩,⟨⟨Z277,(R (R Z5115 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1206 23),Z6438,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2020,(R Z7782 u94 94),Z2020,Z2020⟩,Z2965⟩,⟨⟨(R u1 Z414 1),(R (R Z5308 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1391 92),Z6904,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2226 107),(R u128 Z3293 128)⟩,⟨⟨(R Z827 u78 78),(R (R Z5721 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u23 Z1586 23),Z7215,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4751 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z6246 u16 16),Z1108,Z1108⟩,⟨Z1876,Z7430,Z1876,Z1876⟩,(R u113 Z2725 113)⟩,⟨⟨Z328,(R (R Z5138 u14 14) u78 78),Z328,Z328⟩,⟨Z1254,Z6612,Z1254,Z1254⟩,Z2054,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5371,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1466,Z6941,Z1466,Z1466⟩,(R u107 Z2270 107),Z3339⟩,⟨⟨(R Z932 u81 81),(R (R Z5833 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1619 u87 87),(R Z7303 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3635⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4830,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1137,Z6300,Z1137,Z1137⟩,⟨(R u109 Z1930 109),(R Z7569 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2780⟩,⟨⟨Z359,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z359,Z359⟩,⟨(R Z1306 u81 81),(R Z6767 u16 16),(R Z1306 u81 81),(R Z1306 u81 81)⟩,Z2086,(R u45 Z3115 45)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z5407,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R Z1515 u94 94),Z6980,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2315 109),Z3437⟩,⟨⟨Z990,Z6007,Z990,Z990⟩,⟨(R u128 Z1660 128),(R Z7329 u16 16),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u49 Z2530 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1030 92),Z6076,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1778 u97 97),(R (R Z7367 u16 16) u94 94),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5075 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R Z6414 u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1986,Z7663,Z1986,Z1986⟩,(R u49 Z2911 49)⟩,⟨⟨Z393,(R (R Z5218 u56 56) u120 120),Z393,Z393⟩,⟨(R u92 Z1349 92),(R Z6849 u94 94),(R u92 Z1349 92),(R u92 Z1349 92)⟩,Z2196,(R Z3209 u94 94)⟩,⟨⟨Z772,(R (R Z5628 u56 56) u120 120),Z772,Z772⟩,⟨(R u23 Z1574 23),(R Z7174 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 Z2356 109),Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,Z6174,Z1096,Z1096⟩,⟨Z1841,Z7399,Z1841,Z1841⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z289,(R (R Z5119 u14 14) u78 78),Z289,Z289⟩,⟨Z1213,Z6452,Z1213,Z1213⟩,Z2035,Z2989⟩,⟨⟨(R u65 Z440 65),Z5346,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1395 92),(R Z6917 u16 16),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u107 Z2230 107),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z904 u17 17),Z5745,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u23 Z1590 23),Z7246,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R (R Z2456 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4757 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R Z6262 u16 16),Z1112,Z1112⟩,⟨Z1882,(R Z7455 u94 94),Z1882,Z1882⟩,Z2742⟩,⟨⟨Z341,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),Z341,Z341⟩,⟨(R Z1278 u17 17),Z6696,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2062,(R u107 Z3041 107)⟩,⟨⟨Z512,Z5384,Z512,Z512⟩,⟨Z1477,Z6959,Z1477,Z1477⟩,(R u45 Z2298 45),Z3375⟩,⟨⟨(R u23 Z941 23),Z5903,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1625,(R Z7312 u16 16),Z1625,Z1625⟩,(R u113 Z2511 113),Z3656⟩⟩,⟨⟨⟨Z179,(R (R Z4872 u56 56) u120 120),Z179,Z179⟩,⟨Z1144,(R Z6316 u94 94),Z1144,Z1144⟩,⟨Z1950,Z7574,Z1950,Z1950⟩,(R Z2784 u120 120)⟩,⟨⟨Z366,(R (R Z5186 u14 14) u78 78),Z366,Z366⟩,⟨Z1314,(R Z6773 u16 16),Z1314,Z1314⟩,(R Z2096 u120 120),(R u109 Z3143 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5413 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1520,(R Z7004 u94 94),Z1520,Z1520⟩,(R u109 Z2320 109),Z3463⟩,⟨⟨Z996,Z6020,Z996,Z996⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z7335 u16 16),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,(R u113 Z2550 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3845,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1038,Z6092,Z1038,Z1038⟩,⟨(R Z1782 u97 97),(R Z7372 u16 16),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z5081 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1165 23),Z6422,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1991,(R Z7703 u94 94),Z1991,Z1991⟩,(R u113 Z2934 113)⟩,⟨⟨Z397,Z5257,Z397,Z397⟩,⟨Z1371,Z6863,Z1371,Z1371⟩,Z2203,(R Z3236 u64 64)⟩,⟨⟨Z776,Z5653,Z776,Z776⟩,⟨Z1578,(R (R Z7179 u16 16) u94 94),Z1578,Z1578⟩,(R u109 Z2361 109),Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,Z6220,Z1100,Z1100⟩,⟨Z1850,(R Z7414 u94 94),Z1850,Z1850⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z297 u78 78),(R (R Z5125 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1241,Z6464,Z1241,Z1241⟩,Z2044,(R Z2993 u124 124)⟩,⟨⟨Z459,Z5356,Z459,Z459⟩,⟨(R u92 Z1441 92),(R Z6924 u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u107 Z2235 107),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z908 u17 17),(R (R Z5779 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1601,(R Z7294 u16 16),Z1601,Z1601⟩,Z2474,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4767 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z6274 u16 16),Z1122,Z1122⟩,⟨Z1887,Z7474,Z1887,Z1887⟩,Z2759⟩,⟨⟨(R Z349 u87 87),(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1286,(R Z6722 u94 94),Z1286,Z1286⟩,(R Z2074 u56 56),(R Z3047 u124 124)⟩,⟨⟨(R u43 Z531 43),(R (R Z5393 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1504,Z6965,Z1504,Z1504⟩,(R u45 Z2307 45),Z3412⟩,⟨⟨Z972,(R Z5968 u16 16),Z972,Z972⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7320 u16 16),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2522,Z3683⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4894 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1149 23),Z6340,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1962,(R Z7599 u94 94),Z1962,Z1962⟩,Z2827⟩,⟨⟨Z380,Z5196,Z380,Z380⟩,⟨Z1324,(R Z6784 u94 94),Z1324,Z1324⟩,(R Z2101 u120 120),(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),Z5441,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1526,(R Z7053 u16 16),Z1526,Z1526⟩,(R u109 Z2324 109),Z3489⟩,⟨⟨Z1005,(R Z6040 u16 16),Z1005,Z1005⟩,⟨(R Z1754 u33 33),(R Z7339 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2554 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6116,Z1076,Z1076⟩,⟨(R u107 Z1818 107),(R Z7377 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628⟩,⟨⟨(R Z268 u14 14),(R (R Z5087 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1172 23),Z6430,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1995,(R Z7773 u94 94),Z1995,Z1995⟩,(R u60 Z2949 60)⟩,⟨⟨Z405,Z5276,Z405,Z405⟩,⟨(R u92 Z1387 92),Z6871,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u43 Z2222 43),(R u128 Z3242 128)⟩,⟨⟨Z823,Z5700,Z823,Z823⟩,⟨Z1582,Z7191,Z1582,Z1582⟩,(R u45 (R u43 Z2393 43) 45),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R Z6238 u16 16),Z1104,Z1104⟩,⟨Z1866,Z7419,Z1866,Z1866⟩,(R u113 Z2714 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z5133 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6572 u94 94),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,Z2049,(R Z2998 u124 124)⟩,⟨⟨Z495,Z5365,Z495,Z495⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z6937 u94 94),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,(R u107 Z2239 107),Z3320⟩,⟨⟨Z926,(R (R Z5807 u56 56) u120 120),Z926,Z926⟩,⟨Z1610,(R Z7299 u16 16),Z1610,Z1610⟩,Z2483,Z3619⟩⟩,⟨⟨⟨Z139,Z4788,Z139,Z139⟩,⟨Z1128,(R Z6282 u16 16),Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z7507,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2770⟩,⟨⟨Z353,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120),Z353,Z353⟩,⟨(R Z1301 u81 81),Z6742,(R Z1301 u81 81),(R Z1301 u81 81)⟩,Z2079,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5399 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1509,(R Z6973 u94 94),Z1509,Z1509⟩,(R u45 Z2311 45),Z3432⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5980,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u92 Z1656 92),(R Z7325 u16 16),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u49 Z2526 49),Z3707⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5057 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1153 23),Z6356,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1975,(R Z7603 u94 94),Z1975,Z1975⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z384,Z5200,Z384,Z384⟩,⟨(R u92 Z1335 92),Z6800,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3180 u64 64)⟩,⟨⟨Z724,Z5463,Z724,Z724⟩,⟨Z1534,(R Z7060 u16 16),Z1534,Z1534⟩,(R u109 Z2328 109),Z3496⟩,⟨⟨(R u92 Z1020 92),Z6050,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1769,(R Z7345 u16 16),Z1769,Z1769⟩,(R u113 Z2558 113),Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22787 ok22787)
