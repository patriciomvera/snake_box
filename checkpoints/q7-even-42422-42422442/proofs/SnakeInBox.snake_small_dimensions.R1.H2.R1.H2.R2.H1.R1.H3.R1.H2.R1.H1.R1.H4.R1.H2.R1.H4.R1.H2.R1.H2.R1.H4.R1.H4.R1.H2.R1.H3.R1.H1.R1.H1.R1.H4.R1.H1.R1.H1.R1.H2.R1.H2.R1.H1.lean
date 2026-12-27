import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37911 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 6198817656675055681552) (lf 303139) (lf 303139)) (node (lf 101716973658265) (lf 8265006135112823734324) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 1458226) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3260741) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716705222823) (lf 7822176175558769311768) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7010555472807673069606) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2886000655) (lf 12080021532) (lf 2886000655) (lf 2886000655)) (node (lf 13893197963) (lf 101164197019656) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413527748780) (lf 127555295051826) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954862087049461892) (lf 864790095440904244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363716797751741530148) (lf 9298077834343338311710) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5436448841) (lf 7010591488410552565774) (lf 5436448841) (lf 5436448841)) (lf 17114783927))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 9297933711458680799248) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 130854635290686) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 9371810764144247308312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172895966150788) (lf 9372081008709192351820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8560145025396877279270) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750796) (lf 9664225296) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 13690830876) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082885) (lf 96766418878476) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 114361960628286) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282224791) (lf 12885426211) (lf 12282224791) (lf 12282224791)) (node (lf 1098977826827436180) (lf 9371756729744811786280) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 96766955749396) (lf 114912724066449) (lf 114912724066449)) (lf 14020088513050675347548))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 7527172381168909221904) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309023) (lf 9371900852629469298742) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8781397866791225835556) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 138548666662936) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 139654889193596) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 107763548586026) (lf 7315742795) (lf 7315742795))) (node (node (lf 936845489248256140) (lf 113260637044764) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 92369580261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 8707628891700623392780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846348531) (lf 7674728344649111994430) (lf 16846348531) (lf 16846348531))) (node (node (lf 828746454143238280) (lf 1135023665269669972) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841239) (lf 9371954888128416448552) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573102740) (lf 91270471270436) (lf 990910679573102740) (lf 990910679573102740)) (lf 1720444884563640382))) (node (node (node (lf 13745036271623) (lf 3178809) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 711652306021744664) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047669808) (lf 113262583201856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 104464611000356) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 918826688060915740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107668971721) (lf 7010501413119470108680) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389500973) (lf 107763951239216) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 810740302842593320) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089971177462849698) (lf 7084369466302363254814) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 936862535504150670) (lf 96766553096206) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104664461493)) (node (node (lf 1279072873654468628) (lf 7379382255796850196496) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 31339772715033) (lf 7600977387255553949740) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 130853024677926) (lf 2023575) (lf 2023575)) (lf 16913268928)))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 9297870661063897497616) (lf 1351843) (lf 1351843)) (node (lf 833265998702641304) (lf 109963242962996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 614427) (lf 114361557975096) (lf 614427) (lf 614427))) (node (node (lf 92919001391241) (lf 3408201) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222821) (lf 9371702677753190219800) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 123158724870216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 6789203551122010554406) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394254614662) (lf 3539327) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449436175) (lf 1008906378532012060) (lf 7449436175) (lf 7449436175)) (node (lf 59928820162635) (lf 114358336749576) (lf 59928820162635) (lf 59928820162635)) (node (lf 909391) (lf 8781505960878864318514) (lf 909391) (lf 909391))) (node (node (lf 3691192343) (lf 1144021519816441908) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 8265096195010743402526) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 8781505941087655018510) (lf 5436448785) (lf 5436448785)) (lf 8523849851))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 8264952072126085890064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 130855037943876) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3473749) (lf 11476787339) (lf 11476787339)) (node (lf 876587) (lf 7600977376260437671960) (lf 876587) (lf 876587)) (node (lf 4899528711) (lf 9371954909019137376334) (lf 4899528711) (lf 4899528711)) (node (lf 16040911015) (lf 8781587019075087368230) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 107212584484888) (lf 97316511015053) (lf 97316511015053)) (node (lf 532529) (lf 1144027563506122780) (lf 532529) (lf 532529)) (node (lf 130305886871693) (lf 114358605185036) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726385) (lf 114362363281476) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 9297978760649094119464) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 6789203541226405904404) (lf 941365585509941392) (lf 941365585509941392)) (lf 1711436585663037532))) (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 7600977371862391160848) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691372703) (lf 139650191573046) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556802128) (lf 6789194542823244169252) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 819741997224149020) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 90169080578056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 130853293113386) (lf 15906726091) (lf 15906726091))) (node (node (lf 10109040946669330530323) (lf 123156241842204) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 105564995944592) (lf 7527046288075924013086) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322785372643846045710) (lf 101164465455116) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007157) (lf 8707908142365311565886) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 15033172035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 6715425585324827770924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 104464611000356) (lf 729159) (lf 729159)) (lf 17114816703))) (node (node (node (lf 40134926016521) (lf 3506491) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 10200776728) (lf 57727649128485) (lf 57727649128485)) (node (lf 175926222979120) (lf 9371900858127027437632) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 1062944631225090188) (lf 1134999473395925020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 6567788562548890320904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 130853695766576) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7379562407478526738462) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 127552879132686) (lf 1712209) (lf 1712209)) (lf 1135041812513980596)) (node (node (lf 1302559) (lf 83572547584016) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 9371864818334892130348) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 107763548586026) (lf 5973385289) (lf 5973385289)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 8254808107) (lf 9298077846437966217268) (lf 8254808107) (lf 8254808107)) (node (lf 2056413) (lf 1605700) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 8265069198701746569292) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7010591501604692099110) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 774708755769425936) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328850567661961254) (lf 12885426204) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535388872717) (lf 8560145008904202862600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983758) (lf 129754720993336) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691175943) (lf 12214362166) (lf 3691175943) (lf 3691175943)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 129752305074196) (lf 6510223377) (lf 6510223377)) (lf 1007723))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8264961079325340647440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 109963377180726) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 129757942218856) (lf 8389369885) (lf 8389369885))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 113259898847256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 123159530176596) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 7010555475006696325162) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559503) (lf 13087473688) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477613) (lf 1144030862041055260) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 134149814779916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 129756331606096) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10330573028832560988168) (lf 13690830915) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 9298059825442386935848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 9002839851673342902292) (lf 1744981) (lf 1744981)) (lf 16980549869))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 113259361976336) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565935550622) (lf 8265042170506912530496) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709823844560) (lf 8707655926492527198244) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 927828389891653660) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 104462731952136) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 97868346441776) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 139648916504604) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 9371720695450234617886) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967751) (lf 129751768203276) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329300533) (lf 8707908152260916215888) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 237595) (lf 16912769148) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 130852890460196) (lf 581655) (lf 581655)) (lf 1148555360443678910))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 6346391613663047041048) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953526449) (lf 139650862661696) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 8781505953182282924068) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686607) (lf 918828887084204060) (lf 3288686607) (lf 3288686607)) (node (lf 1663051) (lf 7674593206973476683784) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 8560226095687728234544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 105563719991326) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 7010501416418004992014) (lf 44535523155985) (lf 44535523155985)) (lf 2023543)) (node (node (lf 1288063580368977934) (lf 810727101253779472) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973286937) (lf 97868346441776) (lf 5973286937) (lf 5973286937)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9371702673355143708688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1414197357364723738) (lf 9298086853637220974644) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 2056347) (lf 1949806) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 9297978751853001097240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 9298167931624653324364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 104464745218086) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288703017) (lf 13422362652) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 8781695088973470040072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017630414) (lf 8560172056890246201400) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12282175639) (lf 927847087293972544) (lf 12282175639) (lf 12282175639)) (node (lf 828761849185206420) (lf 139648580960286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573321) (lf 6789140490831622602772) (lf 123709085573321) (lf 123709085573321)) (lf 17114816755))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 6912663591) (lf 7527136352371890192400) (lf 6912663591) (lf 6912663591)) (node (lf 8523341879) (lf 9298086854736732602422) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 6789149506826970382372) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131661) (lf 9298113859841822457880) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 139652204838996) (lf 15503777927) (lf 15503777927)) (node (lf 128108541542600) (lf 97867943788586) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559497) (lf 98966985670684) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288670225) (lf 1144052852273938460) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 8707601870102859120652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 130857453863016) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 14227767331) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 116559507521576) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200349672429617172) (lf 130851816718356) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 123154966773776) (lf 31339370061863) (lf 31339370061863)) (node (lf 139650796011678) (lf 8265060184905422045248) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925349) (lf 101166076067876) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1134993975837704220) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 130851011411976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8560118009296671146032) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 10603749406) (lf 15944596496403) (lf 15944596496403)) (node (lf 133602945179827) (lf 7600869293167915466782) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 8781713105571002810380) (lf 113813078204559) (lf 113813078204559)) (lf 13724936101521842143284)) (node (node (lf 86871821664394) (lf 684626310076760080) (lf 86871821664394) (lf 86871821664394)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 1359910) (lf 2023641) (lf 2023641)) (lf 16980385985))) (node (node (node (lf 110511187370119) (lf 3522881) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824421) (lf 7822131139562495524888) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 7822347338732888768584) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 93469628776486) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485351) (lf 11543085084) (lf 7449485351) (lf 7449485351)) (node (lf 13893214411) (lf 6789194527430081380360) (lf 13893214411) (lf 13893214411)) (node (lf 1135037413930598572) (lf 101167015591986) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283269) (lf 11543085091) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 9371846796239801221150) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 96766553096206) (lf 6510223439) (lf 6510223439)) (lf 7986798647)) (node (node (lf 104464276209814) (lf 927820693310242832) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115288719513) (lf 9372080991117006307372) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 114361021104176) (lf 15101272265) (lf 15101272265)) (lf 3211529))))) (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 6641539514444890226704) (lf 319523) (lf 319523)) (node (lf 106115288604825) (lf 105565196386356) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 104465550524466) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 8264898033328603856920) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7674638259462424887334) (lf 15906709733) (lf 15906709733))) (node (node (lf 927820697673220230) (lf 3441023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449436199) (lf 1135006070465789980) (lf 7449436199) (lf 7449436199)) (node (lf 15772246155) (lf 7010591485112017682440) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 129754318340146) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 1008905283517022260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11363716797751741530132) (lf 9371864810638310735902) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 44535388905489) (lf 104463134605326) (lf 44535388905489) (lf 44535388905489)) (lf 16577781943))) (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 9371720687753653223440) (lf 125906229469349) (lf 125906229469349)) (node (lf 532543) (lf 9371954894725486215220) (lf 532543) (lf 532543)) (node (lf 8389402717) (lf 114362363281476) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476770955) (lf 3375445) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 7600959361861928157208) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 116562057658446) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8781505954281794551846) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750792) (lf 13087408144) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 1135019264605519900) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082829) (lf 1146892) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 129755123646526) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296204436) (lf 7527091329569755938856) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085556881) (lf 8560081965106489327636) (lf 123709085556881) (lf 123709085556881)) (lf 1711436586065756268))) (node (node (node (lf 13221798021) (lf 3506477) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 7600959357463881646096) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 6494019616045590200356) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 139648178307096) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 76974940848136) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 114360618450986) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248256136) (lf 113262784528412) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751733905) (lf 9297915704756752678942) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898083468) (lf 96766418878476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 8781532989073698357310) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 1135023667417153620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322675) (lf 138549740404776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098999269854716052) (lf 96768029491236) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 14093884496544902529086))) (node (node (node (lf 13745036271621) (lf 3277113) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 774702701744455704) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028280) (lf 8265096213702441074752) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 107763145932836) (lf 1990887) (lf 1990887))) (node (node (lf 43431850270727) (lf 3178869) (lf 43431850270727) (lf 43431850270727)) (node (lf 1062946280693907620) (lf 927833887449874460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 8560027915313891016712) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 114361021104176) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 819747502097350696) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416656526) (lf 1163278) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104664330421)) (node (node (lf 1279072873654468620) (lf 7526956208386795044880) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35737953542185) (lf 8265060173910305767468) (lf 35737953542185) (lf 35737953542185)) (node (lf 135254427353238) (lf 96768432144426) (lf 135254427353238) (lf 135254427353238)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 9371657637358869921808) (lf 1368227) (lf 1368227)) (node (lf 864792845495894168) (lf 9371846808334429126708) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007643) (lf 127555697705016) (lf 1007643) (lf 1007643))) (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 6641602569237720039448) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 9371954905720602493000) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 97867675353126) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 1597475) (lf 1187857) (lf 1187857)) (node (lf 7449600039) (lf 12214255644) (lf 7449600039) (lf 7449600039)) (node (lf 44535388921869) (lf 127552476479496) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 104465953177656) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080563219) (lf 1008906383028650038) (lf 2080563219) (lf 2080563219)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 8781713106670514438158) (lf 6510223433) (lf 6510223433)) (lf 1024123))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 98965710602256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820701) (lf 127557308317776) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3490133) (lf 13624270987) (lf 13624270987)) (node (lf 94569476931722) (lf 112160387203096) (lf 94569476931722) (lf 94569476931722)) (node (lf 6912860231) (lf 138552290541646) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 8707908129171172032550) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 878307490654584856) (lf 114908697059469) (lf 114908697059469)) (node (lf 401425) (lf 1008922871206674460) (lf 401425) (lf 401425)) (node (lf 130306155323589) (lf 127552744914956) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 127556503011396) (lf 7315529777) (lf 7315529777))) (node (node (lf 10330573011789929414664) (lf 1144019869408149568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 9371765736944066543656) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322190992) (lf 97866467393556) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980599029))) (node (node (node (lf 9597689991) (lf 3162419) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 8265060158517142978576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 9372080996614564446262) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556769360) (lf 96768029491236) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 112711552835723) (lf 3228003) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532859376786292748) (lf 864777994168942620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 99135164195684672269221896) (lf 96766150443016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 134151828045866) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 123158389325852) (lf 10134659219) (lf 10134659219)) (node (lf 105564995911824) (lf 8264916051025648255006) (lf 105564995911824) (lf 105564995911824)) (node (lf 12322920481182758551566) (lf 104463000387596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727329415253) (lf 8781695118660283990078) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850651272) (lf 15033983072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 7527082324569524437036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 114360215797796) (lf 974937) (lf 974937)) (lf 17114783983))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 1134990677302804504) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 130852890460196) (lf 1925315) (lf 1925315))) (node (node (lf 2080497675) (lf 3187075) (lf 2080497675) (lf 2080497675)) (node (lf 1062946280693858444) (lf 1144006672784883740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262138234951729288) (lf 6789149491433807593480) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 134152230699056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 7600923336363444011038) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 129751902421006) (lf 44535523156041) (lf 44535523156041)) (lf 1135041812513849524)) (node (node (lf 1288046537603203086) (lf 9297843639466133225488) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 94298575369917379513745432) (lf 113261241024556) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 114360618450986) (lf 5973385241) (lf 5973385241)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 7822176171160722800656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1414164371210584090) (lf 9371864822732938641460) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810587) (lf 1704016) (lf 1810587) (lf 1810587))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 9297969744653746339864) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907571875973) (lf 113263388508236) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 878296495001272336) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567661961230) (lf 1144019866924613660) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928820162573) (lf 8781505937789120135176) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 130854232637496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 9298167906335885885470) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858317001) (lf 130851816718356) (lf 114912858317001) (lf 114912858317001)) (lf 17114833147))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 112162400469046) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 130857453863016) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 128654337392778) (lf 9298086838244058185752) (lf 128654337392778) (lf 128654337392778)) (node (lf 13490512007) (lf 9298167936022699835476) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 8560081977201117233194) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316510998665) (lf 1135014318682636312) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702993) (lf 15033171996) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 6272631652368769122316) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260282928) (lf 130855843250256) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10330573028832560971784) (lf 13691805772) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 104463537258516) (lf 64327403610133) (lf 64327403610133)) (lf 16980484317))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 9298086833846011674640) (lf 31338833174565) (lf 31338833174565)) (node (lf 139650863194294) (lf 109964048269376) (lf 139650863194294) (lf 139650863194294)) (node (lf 942183) (lf 6789203550022498926628) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3244397) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 954849988058529820) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 114358336749576) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 7674647272159237783600) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 139651063988252) (lf 12013756563) (lf 12013756563)) (node (lf 7717969971) (lf 6715425577628246376478) (lf 7717969971) (lf 7717969971)) (node (lf 114912858267791) (lf 130851279847436) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 8781713142954398154832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 16913031292) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 93469628776486) (lf 974871) (lf 974871)) (lf 17114833121))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 6715326495137909162008) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115624272048) (lf 7600977402648716738632) (lf 106115624272048) (lf 106115624272048)) (node (lf 8929278100447367282850) (lf 8560226089090658467876) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431691) (lf 3416479) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449485355) (lf 927836086473162780) (lf 7449485355) (lf 7449485355)) (node (lf 5302231115) (lf 8560036922513145774088) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 8707800048277673082928) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 9298023791147809767454) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412361) (lf 91268994875406) (lf 53331750412361) (lf 53331750412361)) (lf 8523800691)) (node (node (lf 10551816850382935736334) (lf 819734300642738192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974313) (lf 123156845821996) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272277) (lf 101166881374256) (lf 15101272277) (lf 15101272277)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 7527046280379342618640) (lf 99517413531813) (lf 99517413531813)) (node (lf 1414197356559417370) (lf 9371873829932193398836) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 137453719077018) (lf 1998964) (lf 137453719077018) (lf 137453719077018))) (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 9371765728147973521432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 9371954907919625748556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 127554489745446) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 918823943845543952) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 927853678659469340) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 78074720927756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976937) (lf 8707908139066776682552) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319140) (lf 9372080983420424912926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912858284177) (lf 90169885884436) (lf 114912858284177) (lf 114912858284177)) (lf 17114816747))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 7600923328666862616592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516127) (lf 8265096208204882935862) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 91270471270436) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 9371900836136794882072) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 9372081013107238862932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542568) (lf 7010564482205951082538) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 792713258540826760) (lf 107214597963804) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477585) (lf 6715371534432717832222) (lf 4362477585) (lf 4362477585)) (node (lf 8117504253868195217548) (lf 7674593209172499939340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 134155988795496) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 14228414548) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 9371900844932887904296) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230484) (lf 134150351650836) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1720444884832141422))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 9371954874934276915216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8560118002699601379364) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401546) (lf 3441009) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 1144001175226662940) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501035) (lf 8707691961886615994416) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (node (lf 133602810945683) (lf 98966650126366) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 9003074034455920082956) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576213)) (node (node (lf 15944730714125) (lf 5829855753602429288464) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813337) (lf 9297978762848117375020) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 104464745218086) (lf 1777815) (lf 1777815)) (lf 17047716064))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335525) (lf 86871619387416) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 8265069196502723313736) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 7010528451209908797478) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955787) (lf 3539325) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228259855) (lf 1144008871808172060) (lf 4228259855) (lf 4228259855)) (node (lf 15772262603) (lf 96766150443016) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 9002839868166017318962) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810731505810817156) (lf 11544059948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 7600977379558972555294) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 7010555459613533536270) (lf 53331750412305) (lf 53331750412305)) (lf 17114783987)) (node (node (lf 104464276209806) (lf 1008885487810871312) (lf 104464276209806) (lf 104464276209806)) (node (lf 101717107875993) (lf 7600878312461798129716) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 127555160834096) (lf 15101272217) (lf 15101272217)) (lf 3293449))))) (node (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 7084261372214724771856) (lf 352291) (lf 352291)) (node (lf 864792845495992488) (lf 9371810779537410097204) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 114361155321906) (lf 761883) (lf 761883))) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289447) (lf 92369177608216) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 9298113886230101524552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560081975002093977638) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764490) (lf 3473791) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228210703) (lf 918834384642424860) (lf 4228210703) (lf 4228210703)) (node (lf 8634004080183119200394) (lf 8560117987306438590472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735119) (lf 130853829984306) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 113260301500446) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 129751902421006) (lf 6510223437) (lf 6510223437)) (lf 1144050111280365750))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 138550545711156) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 368683) (lf 7822320290746845429784) (lf 368683) (lf 368683)) (node (lf 5302198343) (lf 9371900865823608832078) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 8560226090190170095654) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605734408) (lf 1135014318145765392) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401449) (lf 1008919572671741980) (lf 401449) (lf 401449)) (node (lf 130305886871749) (lf 104463000387596) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449747505) (lf 130854635290686) (lf 7449747505) (lf 7449747505))) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 8707655917696434176020) (lf 123709085524113) (lf 123709085524113)) (lf 1711436586065756252))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 7822320286348798918672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216672799) (lf 9371954895824997842998) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401323098192) (lf 93469494558756) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 9372080980121890029592) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 127554758180906) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248239752) (lf 116559171977244) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995944616) (lf 9371702681051725103134) (lf 105564995944616) (lf 105564995944616)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8707800055974254477374) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850667668) (lf 15033172003) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642742935) (lf 139649252048936) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070629994644) (lf 101166076067876) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114816759))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 918817891967795224) (lf 31339370061861) (lf 31339370061861)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 114360215797796) (lf 1892547) (lf 1892547))) (node (node (lf 2080514063) (lf 3277173) (lf 2080514063) (lf 2080514063)) (node (lf 8707655931444491223180) (lf 1008898681950502940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 8781388844198808289288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 127555160834096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465157) (lf 864783498371137576) (lf 29139004465157) (lf 29139004465157)) (node (lf 1089970077883973778) (lf 100066161770526) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1071971074416623758) (lf 104463134605326) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 134705544077493)) (node (node (lf 10478164980977407000588) (lf 7600743184681767469072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953542169) (lf 112161729380396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 1392682) (lf 1777753) (lf 1777753)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3358995) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 6715371526736136437776) (lf 1400995) (lf 1400995)) (node (lf 864792845361676440) (lf 7600977391653600460852) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1558312547454107674) (lf 129754720993336) (lf 1558312547454107674) (lf 1558312547454107674))) (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 94568200896536) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713432342661) (lf 138551887888456) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 7010564480006927826982) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 89619861569552) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449403407) (lf 1135007169977434140) (lf 7449403407) (lf 7449403407)) (node (lf 42336231399437) (lf 134149546344456) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 114361557975096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 12214255651) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573477) (lf 9298113863140357341214) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1212436) (lf 53331750363153) (lf 53331750363153)) (lf 1040507))) (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 7527091316375616405520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956087) (lf 9298023804341949300790) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 129756331606096) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476885643) (lf 3539285) (lf 11476885643) (lf 11476885643)) (node (lf 128654404575394) (lf 9298077831044803428376) (lf 128654404575394) (lf 128654404575394)) (node (lf 6912794631) (lf 139651802185806) (lf 6912794631) (lf 6912794631)) (node (lf 15503777959) (lf 8781695105466144456742) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015049) (lf 10200834072) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 14227767324) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 129751768203276) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 134153572876356) (lf 7047094321) (lf 7047094321))) (node (node (lf 10330573028832560988180) (lf 13423370312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 105564391079976) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322158224) (lf 9002812830075578630164) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980599021))) (node (node (node (lf 10134560903) (lf 3309875) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 112159850332176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117023) (lf 7600959383852160712768) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305041) (lf 7674638258362913259556) (lf 15101305041) (lf 15101305041))) (node (node (lf 95117487743109) (lf 3309923) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 900806791724777500) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 101164197019656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 8781505956480817807402) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094675) (lf 1335324) (lf 10403094675) (lf 10403094675)) (node (lf 864788446778294416) (lf 94568603549726) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12322920481182758518798) (lf 114358605185036) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 64329148440629) (lf 8560226106682844512324) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269787) (lf 1144037461594194016) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 7600869300864496861228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 127554355527716) (lf 729111) (lf 729111)) (lf 17114783935))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1143997876691763224) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575609) (lf 9298167925027583557696) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 134151425392676) (lf 1925283) (lf 1925283))) (node (node (lf 2080497671) (lf 3219847) (lf 2080497671) (lf 2080497671)) (node (lf 3288686631) (lf 810742494416699420) (lf 3288686631) (lf 3288686631)) (node (lf 8560262142083443769480) (lf 91268592222216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 8781505959779352690736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 1134999476013858856) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 7822284265248361283614) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 130851414065166) (lf 53331750412365) (lf 53331750412365)) (lf 1103514964915290292)) (node (node (lf 1288063580369010710) (lf 711647907975233552) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11511056563710617616408) (lf 9298086849239174463532) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288969) (lf 129753781469226) (lf 6510288969) (lf 6510288969)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 8264898028930557345808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1414197357364789290) (lf 8265069185507607035956) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2056395) (lf 1900648) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 9371756720948718764056) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 8707691956389057855526) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398543) (lf 819744752043212816) (lf 44533509398543) (lf 44533509398543)) (node (lf 11142328850567661928462) (lf 927851479636181020) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928551661581) (lf 8560226073697495678984) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877774) (lf 134152767569976) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025301) (lf 9371954882630858309662) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573325) (lf 134150351650836) (lf 123709085573325) (lf 123709085573325)) (lf 16980599027))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 3691323431) (lf 9371765723749927010320) (lf 3691323431) (lf 3691323431)) (node (lf 516151) (lf 9298077847537477845046) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 130857722298476) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559947) (lf 3391835) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 9371954912317672259668) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 8707655929791062081578) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697043081) (lf 107212987154460) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416572945) (lf 16912449564) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886822541) (lf 6493992581253686394892) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385142991847472) (lf 134154378182736) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 84122774184073) (lf 1135019269370642508) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 9298077839840896450600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527069))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 9371873810140984098832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019871287656606) (lf 9371846814931498893376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 97867541135396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 1008893184392282140) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 127552476479496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 101166881374256) (lf 15772246187) (lf 15772246187))) (node (node (lf 801725406134829203) (lf 10603487262) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 92487031301390908245950482) (lf 7084360459103108497438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 8707745985290935238668) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936101522781798452) (lf 9003074071839315427408) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671579283) (lf 17046986878) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 1540295949652901910) (lf 96768163708966) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17114833089))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128457) (lf 7379409281792660979736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 8265060189303468556360) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 8707908128071660404772) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259879) (lf 954857684640038940) (lf 4228259879) (lf 4228259879)) (node (lf 7181295691) (lf 8707610875103090622472) (lf 7181295691) (lf 7181295691)) (node (lf 139104127393965) (lf 8707908134668730171440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235077) (lf 918841537910636588) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 9371810767442782191646) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465225) (lf 7010510423617259749390) (lf 5436465225) (lf 5436465225)) (lf 8523800679)) (node (node (lf 105014032031887) (lf 864770297587531792) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717107974297) (lf 138550008840236) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368585) (lf 1441840) (lf 14564368585) (lf 14564368585)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 7600833256674315042832) (lf 95119098552453) (lf 95119098552453)) (node (lf 11585104751532353863706) (lf 116560312827956) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810525) (lf 114361960628286) (lf 1810525) (lf 1810525))) (node (node (lf 5033517067) (lf 3457359) (lf 5033517067) (lf 5033517067)) (node (lf 8560118005452542083208) (lf 7822284261949826400280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 138552156323916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 9663963152) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 954875276826345500) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 81373255860236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 8781713129760258621496) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 94569274638376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085573265) (lf 9002749779680795328532) (lf 123709085573265) (lf 123709085573265)) (lf 1144052860663513322))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 8265006115321614434320) (lf 100616656707719) (lf 100616656707719)) (node (lf 1040447) (lf 116560447045686) (lf 1040447) (lf 1040447)) (node (lf 16980353229) (lf 7674593222366639472676) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 138553498501216) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 101166478721066) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 936828446616682632) (lf 105564055535644) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751766697) (lf 7379454321087469649950) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707800064226900869260) (lf 6494019602851450667020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846332147) (lf 130857722298476) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007061) (lf 14227767363) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 123156577386536) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 8707800032884510294036) (lf 134704470204565) (lf 134704470204565)) (lf 1720444884832141374))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 138548129792016) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 8707691955289546227748) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 3457393) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 810740295393411100) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 6493992579054663139336) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501029) (lf 8781478938181588418608) (lf 8389501029) (lf 8389501029))) (node (node (lf 46731190509587) (lf 1144003926154002462) (lf 46731190509587) (lf 46731190509587)) (node (lf 133602945163411) (lf 9297969747952281223198) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 91268994875406) (lf 131405532684431) (lf 131405532684431)) (lf 139104664576181)) (node (node (lf 1279038238836817932) (lf 6198790635077291409424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953558569) (lf 105564659515436) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 114360350015526) (lf 2023623) (lf 2023623)) (lf 17047716032))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 9371657641756916432920) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 113263120072776) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 6789194543922755797030) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485327) (lf 819754091852234780) (lf 7449485327) (lf 7449485327)) (node (lf 13758980235) (lf 8560081958509419560968) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 104465550524466) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 8265060166213724373022) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 8560081961807954444302) (lf 5436465169) (lf 5436465169)) (lf 16577880247)) (node (node (lf 104464276177038) (lf 9663905808) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564270233) (lf 129754184122416) (lf 14564270233) (lf 14564270233)) (lf 3326217))))) (node (node (node (node (node (lf 1204357) (lf 3440913) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 864792845495992472) (lf 7527172400960118521908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007691) (lf 1507384) (lf 1007691) (lf 1007691))) (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 9297915701458217795608) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 9371900862525073948744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8707655927592038826022) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764486) (lf 3506559) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600043) (lf 927841584031383580) (lf 7449600043) (lf 7449600043)) (node (lf 1679437) (lf 8707691939896383438856) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 134152364916786) (lf 1040495) (lf 1040495))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 9298086841542593069086) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 130851414065166) (lf 53331750395921) (lf 53331750395921)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 7600869285471334072336) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 139650057355316) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 129755526299716) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3424597) (lf 10403045515) (lf 10403045515)) (node (lf 352267) (lf 109961363914776) (lf 352267) (lf 352267)) (node (lf 6912811079) (lf 123159127523406) (lf 6912811079) (lf 6912811079)) (node (lf 16040911047) (lf 8707800042780114944038) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 1144003925214478352) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477585) (lf 13825064988) (lf 4362477585) (lf 4362477585)) (node (lf 112713566560397) (lf 107761535320076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 134153170223166) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759285257) (lf 13087801408) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 100066832859176) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 9002803822876323872788) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1711436586065690716))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999074) (lf 109960827043856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8523341855) (lf 138550679928886) (lf 8523341855) (lf 8523341855)) (node (lf 193520556802136) (lf 8707628904894762926116) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 774706000279355420) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 81372987424776) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 129753781469226) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 97318323159184) (lf 6641602572536254922782) (lf 97318323159184) (lf 97318323159184)) (node (lf 12322920481182758551622) (lf 8707655913298387664908) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1126035163149394098) (lf 8781587032269226901566) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505322663) (lf 9372080988917983051816) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653250196) (lf 1343524) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114816751))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 1008889885857382424) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 9298113881832055013440) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 127554355527716) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 11274616860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7969930299079227113608) (lf 6494001586253917896712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824868412175078228012) (lf 129754184122416) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190509573) (lf 900812295390167080) (lf 46731190509573) (lf 46731190509573)) (node (lf 1089971177395601554) (lf 9371765731446508404766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1071970524325265550) (lf 114358739402766) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1135041812513980628)) (node (node (lf 1279072873654419468) (lf 7822104113566684741648) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 31339638497305) (lf 9298077842039919706156) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 104465013653546) (lf 6510288981) (lf 6510288981)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 4228276267) (lf 112162266251316) (lf 4228276267) (lf 4228276267)) (node (lf 1810635) (lf 1556542) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 7379508360984463310872) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 139651399532616) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 101166210285606) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 107212047613968) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600015) (lf 1144014369366392860) (lf 7449600015) (lf 7449600015)) (node (lf 59928551710733) (lf 7674701293364533772296) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 127555697705016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 9371900839435329765406) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 104463537258516) (lf 5436416017) (lf 5436416017)) (lf 1007731))) (node (node (node (lf 4630814725) (lf 3473695) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 7600878292670588829712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 9371810780636921724982) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 130855843250256) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 7822347312344609701912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 9372081009808703979598) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 96768432144426) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 10201096216) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 1135023662652096540) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301325) (lf 130851279847436) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479568) (lf 127557308317776) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 84628054252196339615170568) (lf 1135017070347386952) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93694038668630720082395158) (lf 7822320299542938452008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 101165002326036) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 139105067245805))) (node (node (node (lf 11208302727) (lf 3326259) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9298077826646756917264) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 7822320312737077985344) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272273) (lf 8560081973902582349860) (lf 15101272273) (lf 15101272273))) (node (node (lf 112709673787525) (lf 3342691) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 918821190502694940) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 1114120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 8781587021274110623786) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 1597468) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 12322920480632667160590) (lf 127552744914956) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727329300565) (lf 8707800059272789360708) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080612379) (lf 1144037463741677664) (lf 2080612379) (lf 2080612379)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 129753378816036) (lf 974919) (lf 974919)) (lf 17114718399))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 138551351017536) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 8560145024297365651492) (lf 1990851) (lf 1990851))) (node (node (lf 5301854223) (lf 3375485) (lf 5301854223) (lf 5301854223)) (node (lf 4228259883) (lf 900814488306286620) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443753096) (lf 7010510420318724866056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127590605) (lf 8560172052492199690288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235091) (lf 1144006675268616232) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864371) (lf 8265006123018195828766) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 90169483231246) (lf 5436465229) (lf 5436465229)) (lf 1135041811574325428)) (node (node (lf 1288063580369010702) (lf 756683904920027152) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11511025036863824265240) (lf 9371873825534146887724) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288921) (lf 130853293113386) (lf 6510288921) (lf 6510288921)) (lf 3326211)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 92368640737296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1414197357364789274) (lf 113261777895476) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1663131) (lf 1933420) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3490125) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 100065759117336) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 9002839861568947552294) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175837705) (lf 878301992559493136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 1008916274136809500) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 8707908112678497615880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663182) (lf 8781505964177399201848) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858316945) (lf 6567779561946705330196) (lf 114912858316945) (lf 114912858316945)) (lf 16980599019))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 3691307015) (lf 7379562399781945344016) (lf 3691307015) (lf 3691307015)) (node (lf 4228309023) (lf 113261912113206) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 6494001601647080685604) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143932939) (lf 3490139) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 116558433779736) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 138552693194836) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 8781442906086034505770) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844559501) (lf 92369915805724) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477609) (lf 17046683676) (lf 4362477609) (lf 4362477609)) (node (lf 130306960629901) (lf 90169349013516) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657384043480219696) (lf 129757942218856) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 113260972589096) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308438262711230532) (lf 129752305074196) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650863194270) (lf 7600977398250670227520) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892581) (lf 9002812838871671652388) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125901) (lf 10603446300) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 129751499767816) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 7010591507102250238000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 100617462112403) (lf 7379508364282998194206) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 8707800028486463782924) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724904574675183108148) (lf 8781713156148537688168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671579275) (lf 17047249022) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558581) (lf 7527091331768779194412) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 101166210285606) (lf 1777863) (lf 1777863)) (lf 17114603713))) (node (node (node (lf 92919001325703) (lf 3506497) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 7600770210677578252312) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8781695104366632828964) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431687) (lf 3473789) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288653839) (lf 1008900880973791260) (lf 3288653839) (lf 3288653839)) (node (lf 99740291179273090748661770) (lf 8781397851398063046664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 8781695110963702595632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136316053) (lf 954870334929666092) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 109961766567966) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 93468018163726) (lf 44535523123217) (lf 44535523123217)) (lf 8523800631)) (node (node (lf 87421510402190) (lf 900799095143366672) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368537) (lf 104465416306736) (lf 14564368537) (lf 14564368537)) (lf 3178761)))) (node (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 94567664025616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 9298113875234985246772) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 129755123646526) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 105563317338136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 139651667968076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 134151559610406) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389073414974177288) (lf 10939924496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 401453) (lf 1008918473160097820) (lf 401453) (lf 401453)) (node (lf 100344827939109294114897932) (lf 93467883945996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 107764890763326) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 98967321215016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 93468420816916) (lf 123709085556937) (lf 123709085556937)) (lf 2072701))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 105562780467216) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341855) (lf 9298113876334496874550) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 8560036937906308562980) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 9371954879332323426328) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 139653010145376) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108407095464) (lf 104465013653546) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7674638247921714299016) (lf 112163272884252) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 7527028273677414498334) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898132620) (lf 93467883945996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 134156257230956) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 14228676692) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642841255) (lf 9298167911833444024360) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716100) (lf 9003074038853966594068) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1720444884832075838))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 139647641436176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047669808) (lf 8265069192104676802624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 9002839860469435924516) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 900812289282998300) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 90169080578056) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501005) (lf 104465416306736) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 1144021518340046878) (lf 29139004497941) (lf 29139004497941)) (node (lf 819754100241744018) (lf 9371756724247253647390) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1071971074416656582) (lf 93468018163726) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104664461525)) (node (node (lf 10478164980977407000588) (lf 6715299469142098378768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558553) (lf 109962706092076) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 127554489745446) (lf 1630359) (lf 1630359)) (lf 17047486656))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 9371873840927309676616) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 96768163708966) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3383707) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228210727) (lf 864790088797028380) (lf 4228210727) (lf 4228210727)) (node (lf 15772278987) (lf 6789203534629336137736) (lf 15772278987) (lf 15772278987)) (node (lf 9298226494919463764140) (lf 114361155321906) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813074) (lf 1135014320024813612) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363446580124630417428) (lf 112160789856286) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53331750395977) (lf 97866064740366) (lf 53331750395977) (lf 53331750395977)) (lf 17114783975)) (node (node (lf 855771350710796430) (lf 1143993478645252112) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703129) (lf 9371765743541136310324) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627771322520) (lf 130853695766576) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p37911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ea852c86f10ee23fc4628829118642940f650ed8e0e1cd2875c16d003d439621390e4a1d341ec0c390e7918e07b4419c87b1065439645d88c311fe231443288fd10ee10643df82f308c9438e7038e1b06f2371a870c6350b46194286fc3b310b723a442d50dd8c4a17bc83d81ad21b722fc86cc8e9102d41fe7be907ca0ef10b483b907ea1af410c47e50b38c4a42ca86ac189086e435284ac1d30c8a22ec47f81870876425284bd097105143562f781d321a73e0c0f650d18aaa1c52867c79b0f3219ca866c03902f6432e00a80dca10b1e643a348319062421423250c981f21582863c6390b85431624585bea187165c860c4f90a7542fe6ff8de30606375285ec62310de22ec47784650c921cac3d350bb90ee413c0f750b98d061be285bc8c5118542d60a7835ea16717bc843d0870c8d42c60e881e0a15f0784856d04b102942ae0e78187207607b27c1cf83035902660c3906a812f025c0018098a1530c9c23250a781ca07c2852c5cd0c8d428e43d88c6a1430ca4233509d874a10dc84e509f8f161e9284ec36906c2426e1a88efca1330f6c1d9509791fe22ea84ac82903d9424e2249091834207e2847c647117623fc846c82911fa415a845c1d701e207da82cc5eb20b1217e43d885ea1133da4843c463118642164628876a10722ec840c8ff11f941fe3bb842d0f7941f63bb84450f7941ee2f78646a0f31ef483bc8fd11fe21bc23150758e0e1efa839c1d30f16063c1a88437082e219c479882b03d941c61948464a0df12bc276506d9f361e92478c8f311e141ae21281d303d941a647a88a70b75419e45e8f68a0cb22ac46288f90f4922962678889914a23cc44450639f363da2453c8e9114d41862f3905f8b763ea47b4505d91e2416e4798900a0b316ec0d688a511e6205282bcf9103d941562dd9053914e23a441081e09f373e6c478505183320712827c8c5106141367ce81e0a09723cc40f504980be048a823c42b1ede118c822c829208723fc437504183321e041e6503f8f121e9281ec1cf1ede40ee0f09039905240de47f881ca06b075c0fc4217805e085a819c63909161702818c0a31fa140be35686ab0bc5405e3688712a00b082c3569004877b082c20283bd0bc61ab480b502d8cd219b40a98364a05700e406e4819918a2062814c0a301a9409e34186baa04b04a406a42b18d96028c16b82b0a0031a8c8005023a0260b82810c6a90e25037e056861a81b7036c00280dea03f1b2c156501b841e406a80ec6910ed1406e0a7838f1fa5406631985c2a02f016c124501581520aba441c8b9110520d641e8834a02714a429b861aa02300e40bd46e78d861b9a807c46b06954036259801ea01711dc2da8486a01317d42f15007808216f40c0500580b6092a53bc04114ed400e36286f8a00301541264fff829e05ea7fec6690e251f8e3f180008fcb1f940004ffb8d1e1be27fcc6d30c35128623d85350941203e40788e70ffd3fde2fa85c28a6714cc292861a909723ac425481b83621fd63fa881a9feb1a8c35d4ff388f612827f8c05b0bc53fbe44088e591aa23927f6c05504913fae1228247001a19841594fcf84123f3a41ec8eb10793fa610480430d2a08ba467c69d0d751fc632a87f1119d3f9e23e80570aba1a9c25d4fe58dee1b1e36386c90c353f8e3628712848719cc00f82430ce6007c3c18fe183460f427eac27904123f8411686570cb23f527f0c003000a092433082ae9fbf1b2c1574fdd909623ac4304fdb88f6010c34a849c9fb31f3c3ef481188f6010c34a849e8fdb05ac3f688109faf1b2c37d4fd58492003415745438bb60f4229ec5430c1e14f2400c8b910013f4e39f836491a708240218695045920de46988e7106d232e36a80af05611fa63f488cb0ca93f4636882ae9f9f0d7c1b080070cb608c2380c6330be6194237ec6fd0cb21c027e6c8031f9723fc4144fc98d3a3dda083c6870d710416082800d020d3f1e39f838d0ed93f165158a570ea629727e1cb9d0d662f7a7e0c29f05321a2435c4fbf8e7e1a143b34fbd81521b2c15946bf8d7e2dda7ddc5f90b4a194235fc6b316811af635f86570d793ee62f985e29f6f09741288ce29f6b16547d9c4f90ac1137e05182cf01a9134e26f84d30bc53ec636887149f5f3dec0ff84ef83ae007a274c4ef0bae13a253bc47b0b7a1a4425046cf81ca29da366c6cf0d9a186a7d6c5fd038d29de0748a769f5717f40e44fa9917a3e9e47988a49f4b18ac2dc81df1f47229c47488209f4318940ef8f9f8c8a3e7640f8f9b91e622f27ccc4f30a313e5e104820b0539227e2f187c50c351fce3f9889e9f2b1a743894f93880205dc0e34f918ba61ef27c7c4af09f2164c2b04f8d895e15927c5c4af0b3215827c4c40316813e1e3a283649f0b339c67c826119f91c6636882b28e2f1c6433087169f0720a447f88129f03074c3c681ef1eff1ef47bec831118a241a0e5c1d1082d07060e585db03813dee0cd81d503fd3de638681029eef1a1435c4f758dd21bbc3394f6f839e3dba375c6eb0de219ca7b9c3d708420d441d9438386a20e0a7b8c987130a19ca7b7c42b1ec93db6390871d1e6d3dae0e181c5011210127b4c5e70c3e191a7b3c1f903aa05ea7b2c18f03d93d8e2c885ef0c953d862f786429ebf0284052861a9ebb053c1b14f5b8402085a7acc03901ad) (ReplayFast.packedGroup 6 0x80e101823aa3ef0ab433482ab23eb00541b250c58bea18e486251f3832a07e28b4c63b22d147062fe91c0a16b083c85a50018416400280ac20d20293fb61058feca06308348184fbd841a3ef27e3c6931f8d3f4e1078fd29f0f083c7c34719841a1c62118c209046108be104822e893311ec24c449f88f6127a115c209045508b6104822c84530824114424b8416092a126c20b04990aae10682aa8493082c12442478416091a122c20b0489141623f8504893711ec24d51c781423d6224ec47b093912ee23e84ba8567083415942ad841a0ab2157c20d055d0d96107836486cf083c1b34363841e0d8a1afc20f06bd0d8610783609ebb083c7ae50858bf2471a7eac77b21090ac610682b09197083446542cd859a3f528f8c193038547be25885e2a3db12bc2cd84eca3d706248f4c5ef0362436c7b051e789f214fa40dc81b118d4796845801ea3c7113c84851e18cc61aea8b4c75f22d1477e25785e2a3bb0dec1be8e58a3b7448441551d9838a07240b79128a3af13c4059853ea0d31d4c83451c78c6a167c32851c587c245aa8e1c6312161457e3a9915e91b7073c879488b8e6a236c44551a191f2225e4628896a0d318c4834519d915623e2834c7a502d241a28c4c889099145c607880f5003d20a647f88292221457e3189054a263073c88851138bbe13b2872d0af0351428e27c88fd8c6a165429c481787ea05dc89a4335902e0cd447e48c3830e07b243cc62b02c242c219ac33517ba2e748d0833708d22a3443c90a321dd0cd640b8bdd066a17642f285fb0bfa2fcc3c98b9d0c4a0cdc32388c3118a21dc4708465083e1f445ef8fc30e06162c39a508d8412423219acbdd102e0cd447ec7d317e50cd65ce8625066a0f8c5e883372312230c4628877103f108c23243358c4a0c8419a8469143e21bc438887711fe23cc4628829103e230c85886430c8e055c5ef85cd238241ac5a6481797ba2e7447e881723862fcc2fc91c6902f47145f9881717ed410e0ab85c2902f18dc8d0878d084e2a3419b845f20f221cc2e985cb11d245c440b8bd1222606b45f88157226123f682188fd0bf62fca47ecbdd173a23f41ea83dd07c62fdc5ec8bd1084e0cdc0cc915f17e218ac232887111e6207c8588157038923f65ee9043173a46745fb878d084e2fcc31b833708d221bc47f88fd0f7e1c14328859917d5410e5ee8b9d17ee1e3421390e50b961ef447e8337208547564378464a3a71e5c3ca8672a3a3184c30c87b6a39f23a444551cda1b606a28e5d19f08bd472646390b1104f21ec41351c78be646845468bdf17e201ac3158161035242b485851c5951a2fdc2f790e4a38746845468bf7084e42ca8e0c1950116070a8dfc8ff11fa1ef2872c1d10c4a1e348728646a37b43bc8ddc8bb237323fc47e91b58f1a46d28dbce83200a178a8dac43d20e946ce3c684390eee1ef282dc777235a451c433d05b10cd46c6312878d235f074421f908fa11e17342e59136a35b1e3421c9108a35702f469450c9895e166c86451a9864608d46ea51a78bee457a8a3c78d228d4696067801ea34702f40f1517182be45c423451a187d22a328cfd04b10e1467635e8b9d066e3f0c1a28dfa900f222c4748806899b1294266484791be211c18a519b9132200a8ccc62f227d236e47488daa32f08241cd51958f6214f282ac16920a9464e24184c8a32305a40f0518f8c261eda8bfc39b22fe0e728c6c37503c11fae00088b90fd5462e31281cf21d146263238f690bca2fc48afc76322bd3f461068fd0a30f061c0d6511b8c76446a8c2c15703c1460e2228f64a303055c2dd517f807e08b28bec1c103860664202517b8bfa022c0a28143013e037401e803909ce45e62ef81c29fbf412c40248ab918a22aa405c87b101533de02b810299cb3464672825719ed226647f8898836708347ef41a9836617340d451778886456a8bad08111ad45ce305860303c145c60d6916fa1b221ca8b6c0bd0ae2048246ec8df11b945ae0c490dca2d3123c2df4ff78c761d8c7fb4335866a459e234916590ee231446191638b2219228b0c5eb2225457e31d9106a2bb06540fb81c9038a03c48ae4f859d0a09dc7c2515d82da44a2424c87b1091456e11a83b4a2b324148abc8df108d45560b081e0a2a70fd48205151864e039485dd0bb08c9453e4788870a29b18c40af90fb215a06b28a5c43f226d45260bc8171003d451e21e87bca28b074487d51438bbe17741e651418c761eda89fc0bd03bd44f627c861aa27705bc00f43cb868e11ca1e4c3c90bc20f2a89cc825118a23e289bcf7f03d944d60cc91338bee0712898c7630b8544be3e98456a08b07b48228466a25b435c23250918c264242895c08b1f5544a603e8073003d449e1d99125882e448e42c912191e6219a88fc4830b6d215e47f8856a23b182c83e511b8bee170a88cc87b10f1445e482889d91be227288ac0670361444e0b081aca1e71114879511188823d92887c0bd1a5944361ff81c0a2171084231510986a2072a883c1770b85410e8218464a20b111c83a510386f606aa321c5ed0b16190a880c0f91f1d43fe7af801ea1fb1e2483e50fb82be078287cc06703554236344822aa06f073c3c4843f03c240dc84650f7889243d402581fca1eb1124849903503aa007a879c78920ff41fc7b250f18bda163432250ef8c4a)) (q (ReplayFast.packedGroup 6 0x4c62857d0af035546fe8df88baa6bf20944345067a12e4c920c1d04b20cd05fe0c1800702fd4d762c380bd1f414d6e0b090dca6b34ac42a648398fd620e47ad53578d4609329aad04b23854d4e90088f110554d460028090a1db235c876534fa306413c48384450eee481a9a6c5e924694d2e82581e0a6931f5c5fb534780760352876c32b21d94d16054801e89ef1fa427b53438f1241a2414c82911753fee3658ffaa6831a8c0d18248a67f470c99ecf9d21dd4cee939854ca6730f6c0d6533781460aba99ad11d11754cce01b8ff2a66311fc30d532f81de07aa996c06902454cae05984810a754ca646393279016048a853c447214d4c9630f8644a647425c7b453219efa1f0298fc32b01ca048a98ec753213d4c6e35887349e53120c79453198882429a98bc43703a622ec7e58f64a62b074c989c43b03dd423e0e9843f0f1a423a457c03b0461220e457888309094a9e07392a70a954c463fa81b0a61f074c21d88c2a52f074c94b530d8dbe2bc2985c065203d20ee442883aa6131c3c3868672a60f1a3424e5305803e4c0e0eb80fb03ed460e0e79182a60322642a452a58e0a1e2484092a50f7e038420f81fca5ff073c0f652fd8976178a89bc18f226d23b6476851c9a4f02f42418d26a5f7063c87e85d58eee175448152ada55a07aa97cd16d0e3e147297bc0e503dd4bd63428f7725e7198c3b452f1882e21ae43588faa5df13f42a052ed9f3a191a975d0b70c8d4ba639e8768a5cf065c04952e5813e0352971c19903914b86257855ea5bf422c47552dd80ee065c0e152db8c0e147296cc1cf03c14b5e85b8648a5ab13cc43652d38bb217840e152d1807a126a967c5e103894b3630b853ea5971a4424f52c9894a47ea917c61f0bce15fc241922ea58f03dc00f52c5893e1a3429f52c380aa0932941d2830f6d4b0684b8644a57f02240e052bd8112072295dc5d70bbe071a3f7c777244500063f78000a57313e42b352b7894a1dba95ac6951fe53efe1cc8fbf07454ace2f081c8a563227446052af832a0722956c5d10a914aae7ba87b6a55310dc0e98f64a54f18240f552a5a10222643c487050f76173c2a652a38d8a1bea950c04f05354a7e22781f8a53b04347d0529b8c2a1eda94cc89d120a1f02452c4830c4e22942dc5297887e230a94ac03d09394a4e25c8fb8a52346743d0528f83121ddc40689070f75497e92f8904a51b151c88b87baa5173fac1505289a39e132a943c62902c61d4c2dd528583421e0422783cca50718542a05281806e024293fc0b30a8149f63c0844f0fa149ee4498822a26f074c89b52798096024293bc09124eb003c0bd5273913a20ba938d1d30c3546063a49180a4df1e243dd526d806e00c429e526b8a7200f424f4887a102221a6a2c32b1a8949a601c80d4a4cf1df41ac8746a4cb181c3dd52639ebe0362930c49109cd44767e59081223a460a92fc89d0a953dfe07284471efe07c292ec0330121496e00a817a8feb1fd44845259806214ea92bc6851eee49563318766a4a722642a647f38fe623e2928c70b0f81410e3a490428ab71b342ad8504a49f12bc2b0524d8f261f7a925c4fd0a75492601b849aa48f3fac04852458656048a921c68b0df123fe0d188fea32b43142459194a483111c8c5523f830e073c0f5523d9f5216da91dc6250c8e073c91cc8bb1f9607aa91bd03903d5420e8418646a46b120c2dc8517112622a2919c0e10a9548c62a691170f7d48be2dc922d9f4e22f432251898c4e120c8c485b8a4571c24397c5470e5e48a63f988e0a44f05340fb52258336007a911c7890f7948860fb86170acd487e36f8732a43b1d8c2e3521b8d22127290cc4f90abd485e07084a50a991dbe384854c8ed71dbc32d876aa26f1e3421b9136a42b13cc2a452138c8a3ea42dd521183360552444c8890995483e354824ca41b1b3438a520b8b8e3f6c1d152098fd622ba903c7070f814816343849ca4071c6c2a352018c62427a7f0c23d1fc147fe05180dca3fb010c34a8230a3f713cc2a351f9871609fc1e751eba09622e27b0c6251ec147662df85c302f212728bbc6070f4d43ee2df90f78082127282ad055018543d604d87e310c142563828546a0c31e2488250558fce1ffa81bc157218d407e1f091ea9fd700cc01b85c09f6f068c02885e29f271c243994f8182ae171247fc19d003d23ce2b786df0a2e151c476c899112123ae2fb91d891d318ac82a48e7834243d246fc1a121ed23563189036919b1ddc8bb48c98bde4252462c61f20c122e631890fa916f0f5c1c148b5887e3e0210bc681042d22ce1068fea9163083480f489584b63eda43dc5f71f250d561038354890b11dc242448788ee121a244c4770911085610082148433080410c486b90f621aa306c8c50c192036462880c904b231441247e791ce1f9a3f2c8ed0fc921fe476887e9127237c44a480991be20222eac8e90ba9214e4748852911b23cc446488f91e6224a428c8f310a121b647f888e829323fc0a4486591fe2192422c8ff10891fbe43687ee910b21b444247fb91721fea431c8d510c5195647586548fc723ac3f1465591921952457c8cd0ca9183645b860c911f22cc306488d916a18322eac8af0ba9203645885d489ef223427b47ef911e13da0a4c80d029100063f780008fcf1f9c000514b8f1a074c8a5423b8d36) (q (ReplayFast.packedGroup 6 0x52560548718a927073c31281dea64b179c9924e6f8d523fb2688c0a900aa0422670c3771cd90ec61d8826d04d634421d8ce6f04ee33821d7c3b10ba60eba868c6c50d524342a48c4dd1fb5448e1ed9122a91f17ec870548d8e161efaa45c7090af2152aa44c5fb03890d8e39f8362a82f00c4093941698e716146394c758ade15d463a4c738af2162c63954878d8a1bdaa42c55f0ace04bc2d75483809a06d47325481890616047a752718c7a49c2a3fc5ed0ae61912a3ec14d014e007aa00c5ed2801501e02a9406a1cf17242e890e70c8951ee0d0844903f951e62bc870528ea1eec2e585cf0c8a51de9588546a8eb2414483889d216e151c2e48644a8e71c1484a8777253151c62fb807d02ea070a843c625210d46fe2f6858b237d51be6a18e4b05923b9aa36c2ad0566028c175546b8d961a3c16a86faa8d338d46ff87291c65519e169803b01b951961ed8c42a8730acc1704ce791ba230266ec009002e035266dccdd04d2097413a8cda99bb3374137825719cd3376a1c8cdca8c73b1473382b71dc951867338d4f05863b92750c435046a3a82732c0330129353673282bd1a99517e1d1944b829e0d9a69fd45f289634fc15f8d36a8970b04a25545f9aa239a415e8ec6a8bb001400a817ca8b7000c007817ca8b3095c12e8e4aa8af3c8c75f82c11a9551560ec861aa8a71a3c11652138bce484aa28c80b118d419e2f39066a89f02f4092544d8d2608aa516c0c1017628b2a25c2c91c89512601d8228a88f369c2045445a8221022a21c43716b551067af9268a87f3e740f1504da09a191aa1ec6d1055950ee0418077003d50e61318e36a86f4cf48a25435886a08d46ed543396020d445855431851608a2a17cb5b06a22d9277dcc2106a2310a72bc0150301394e7af93dd01a936a62df81809b2f36a47298e5706f6365a729c37906ee36b26d4cefb1b520df4729542d81f21c52a15c68f045550a601c8180a58718bc06081e483cf1aa496141dd83ba18140f354278d3e1e12a12c54b0c021912a11c6210c8950863d5861aa83f11348b8541d8c421614322541b81fa03ec00f5419807a505e04f80d6a82b028c06b5413807e171aa08c3fd07ee2ff421a937ca81f184c9b485c4a81b00fc02185c0a817197c004867102f61da42e154098cb21c52a03c24d0efe1aa43e85405a1de500e45d908123654cd699a864697a72f4c37086df17952f4e60886e317a54e069c088bca803188c32253ff8c0e151a9fec905113a42529fac5f30c664fcc39f8f5d27e94fee3458768a7f317cc31993218b7e4c842e153f79c2a1c8c70c53f58ed21a442e053f38b8616fc0a79321808205ea8c1c4452642460a9f8d02f04994fbe280801ea7db185c0ff50338bea40ca9f5c2f105fa37ba9f4c2f71bc14f9e33086b8a7bb00e401e85c0a2e34f5c8b89235a7ae07f40fd819f09dd369e91a8da707fa4f7461053e3813e040a9eed23507fa4f749f151e98b1a47a29f2c65b06c14f8e1fe923508062a429f0c6150a714f7e2ed85df09d54f761fb8bfd031230741ea935b16014c8e9918f64a7b712dc07b8560a7b338046c683711b8d4f5e0ea819b03f1417e30f905ea7ab20ec242521183aa484286ec18721b94eb63ea8ac2a46b4eb420192351b194f4e37a8540a7a30d4454c53cf917a43ba9e6c18921b94f2e2aa85aaa79315b49e3c4f30a954f0e0b48dbaa0b3058c82c53b781ca0cac090537383124dca91ad235165a058c534523582be05a455b4da7a75a100c1fe83f707aa4f0c23684710fae1f646d39235183a4d9e0af8d8ca46b1dac0b09235278a36ea91ac76b246a4edc3a99366a76f05849db8c26a46b05846ca5225833e48926d3c76b165a2c045858b37166a17ac0b187770ea64a1c3c486291b4e228c453908111ea1eec38f87a0a12b160427984a52129480e2c084f3240648d29e2cc470ea62ff27c1c1610bd6073c7c153c394d22a4455b81690fb21dac56087531b754ebe0c784a508824eba9e0c70919494efe2d2808d0bf213b29dec4f311194eee0e788c2a7731b7c3c587a6a76f110c6c753b58cd21bea9d9c5050c354ec61a884371df94ebe077933ba67607ca9d6c40307fa05fa306c60d11f1416631490589f07063c7c18f648e5f1b7c279872ea0cb41942dd53ab8212167407f53a98f361f4275dc3511d754e9e2f586290ea64a1c45388f5213d4e9637287a6a7470b849cfcfbd05d54db69b683829d7710d41528ebaa73b4e749d0939f1d5d4e8615b82c31a7d4e7e15e8d42a73b392c72282b91a6d4e6e01f93998d2608c29cbc435087a3122869c18721a54e560208ff2a3d3019c8f453938eee2a5a9c8c85b271f240c8d9538d831e062453d538b89c2135c2f153898d421a7c2f153878c3e16ea9c2c58111494e0e55b85ef19614e06447851ca6e34dc470d51bfa37e19129bfc18903594df62368e0ea6f7120c2dc5379a33a40fa9bbd0b70c894dd600282aea6e7061c5b253719c020dcc6e3536f867a0baa42fc85f12114d9e612936715814db64558854a6d720640d653698bb607e29b3cc47198246cc21c818906a2437e3bb90df1205448e0c483b386a210e43bb91ad22460eca9b2c18922c14d8e0e8863103c5346e68d8cc5022e35829b0c08f07f606647d55333a66613928a6c3db229943760af90dca673057c99c5319831e) (ReplayFast.packedGroup 6 0xaca804c4b320114ed632d93b48a3f082410682e08a37146c300851eab8f10fcae2c4371889482e3b1920a9eef0a8414c86a31eed5466a8c88f6ab87086c9b755c188e6112c3ed520589b64812adfc68f045d56f636586f6ab771a1497986baab731a0c35c95b78cc21bdaadac6cb056556ce2ec85db079955f62ed85d9079e5504abe55b1896601ec27555af8cb219a43b455adab2e4fea706c73d0f3a19649744d919b223832ad5c6590cd21d9aad4c69305b252ea72ecf1b1cba09bc6834d919b22069c66b55a784ca3bd2ad2c2db0df9568e1e483d1033a0d92a36d46d05c5568625785669e3b3b6c78d87231e39567e14d9569054151b632c946cab3b565cac2559b85ba1bf2accc68b0d1a171aacbc65b0cd21bdaacac44b08e551d6279856d0e1651d43e055938ada508aac8c68f0461563e07b8142a58f028c06c40f381e64b1aac6c6d905cd562e37287a2ab133fa427455878d2608baac2c68b0ecd560e3a4834f0739560625b8566aaff12bc804557d847a007a7ccc56d1f3155ee22c8472a0cf10dc83352a1a5420a82abccf9b213d36c63b58db08a8717642a15577a9ce086c950d2a1012155d632b824caae703e40fd5571894213a2ab7c4af240555b6018847307a204cc141804f012548f62bf8483247a1912ab5c6930ed14ea6345948727521bda905c5c30bea482aab4c04f0499559e1048398aacb0a9420c50dba1b641eaab1c60b03dd55867f581c2aabf074c8a8514f88c2453c3d1555d8e12556c9148732aab71c249e35559a29e11927aac5f90b3241ba7a7c33706622e726decf551b7a16d47a755578f4e4b6e30192daaaab0d941e955538dbe1e8aaa8c3f304360a62763cf231d8e103c781554f855e1964118554d88fa178aaa5c63b0f263d7aaa4c0c7019a007a8f8c5f702de47c2aa3d0270d0652daaa2c19302a94b3e2ec92ceaa87065c02e5541841e082c1e7550d833254340e4553f9dc23bac2da8da09e3f36cc78f85b51e4d45e62eb9178aa2312cc02e54ff81165444a7f4b67884a2d9aa9ec4ed09ce1a1c7f9553b9202448420b49478c4e22324a2c945128e007aa9cc1772a6152660cc9498aa6f1c143e09117278d54d60cc80892a670fec0e4553188024afaa97c3a307321cfc1b3552d832e01e40e1524f8b36493aa95c5f90b321942a94c1fd03f6176c3098650aa4f175c32855258ade1ccaa91c59d0ca2175c2ed85610c2e07da9bdc62726f52d9e210842716cd528610594a0a0b31d4c82c53b98c5a4ee28d1c62f23454ce60c49338a70b17a49c248a58bd222928a8c42f22a1539e1fe94e698eb15e463a52138c3e484a0cdc19b03ed33861bd8ce0a5b3189496c44158d221052a33c0a328cd50c601a9430a53f02a4155528783424a7a10bc5eb250d08061008216aa431d0c33486630e2a1d143e854e18be653829cdc397273545a62fa9168aa3f0d3c20d82a305cd54761fc819929114ffe38293ff0f7d53f620b88692242413c48094fca7df15942b184b727dd546e321858b1182546646e8736aa2f15cc25285468ab7186c055855a90f70664047887a89ab014426a84ba91e713cc31688f2a9a353441d15515a2be182c8345513832a07248459128a8f31e34a3c54f58b3653d2a86c5d9079d25fea86897f0dc626d2a88c6650cba1aea832c75320c94dde9bb88f8aa1f1ddc8df550d8dbe1b844ba550b87fe11ca47ec47b08fe23f2a80c5f30c6616fa720c47f0cd611f4332859d2a01346624186e51aa9339668c8ce504c609bc72055098e0a111499d55078b4253d2a82c47b0cde19742fb85c10b7e05dc3b455038f3a186a0dac1b50bc55406389855e9b3b365c6d8836b1b3953c63598ea09d5b1c4c2b34e77851608b268ccd191d5a095473b4cdb88f611fc31d94210b7d225666d94f1112a38fc1338cf2a9ff11ec23e85fd09d53b0e9ef8faa9a9b353476154fd83a6415e21f9056a9f7174c0f654f9a8da0b8aa7bc47d29db1e04a7654f588f611f4a79c08b0bfa139aa78ccdb19fa393c12a8e84a9df187ca1f9324a0cf074c83354ed8332178aa75cf611f3a4512833d06703d953a60d083d0a9cf086c19e82a0a9cb0d447004f1382d218ac81e4e9d9e260ea474e54e384360e6a901c0f30a0215828c4c4a50c5e17c424181610b72462445188992405487e2c4921ea9c318cc2e054df817602f45a444158b7a127a209c4150c16104aa6ec00302f51ea619994da8f471e8c30187a8a9b71b8439954d9886e462aa6bc649212e07ba928c83312124942a6ac6030c1643a2a69c3a30d1653461cc873f0ecd128601e868d0941533e45e9324a99b017c0924b51887610f45a854cb98e253263858c60a9830aac156800529812e1e07280e9170d531e33082aea98b1a2411654c38076514aa60c659045952fe05182aaa97b1a24a5dc03b045952e63518246a96700d41164287850e52caa5bc6610df552d619a8af896eb10dc5ba54b38d46013c125549f8846527aa58c6a9048d52be02a8244a95b00cc04954ab809e0922a54c04f0489529e1fe8472968b529c5a284411755529e2238443167544de3bb9136a94b51d43df4c4f8bda313aa51c623211d528612480130ce546be318878b235d527e21d843d16e95276141804f0d520922101c0490405526e3cf87daa9330fd40e454978dda19ca080c09f0201)))) (q (q (ReplayFast.packedGroup 6 0x17f42d657318ce61d849555717ae2e241a34ac8d30d2a58dc24f572f8b22192aa66c0b329995cb63b89008ae57162c2c88a36ae53150429e84f90b59559e1079566ae4f01e47d6572589f2158ab91c6f50f6d4a6e29e853f0b7a4a6ab90cf9b0f4d5c7e30f85b6ae3b1e2cb8dc6e10f4d5c660478facae2f42dc32552ad91323f2c305860725595c5624b85c094a703bc52948d1a066406c862487f90fe2342b89c4fb055d4a9e07392a6883b0ccc20e52a7a54e17442a650e9887643a2989c1d326255c4627c859325c15c3e31088c8ae1b017cb1e570b83de0c4c8ab882eae131814322570789e65c1607392acae0720bc7e5889d11765092989c0e526254a262b9928928fd20a641486449a2b345473982551d495b9eb738900a5db18949769492ae0315e4626568d88025a32b7fc19721fd5bf625a85e2a5331c1494c91faadf74e2435d56f98bbe54f402084e6a8eb1884a3a56f7a5621912959c5d925655bd60b085baade71bd406896b0ade310ec8c556ef8012006c0bd4f83888a3e0ab76cf5f01b95bae0ab8ff6add3170c2e385f51fb55b9e8908418adcb57cc7cb4ff38d1a3fcab71c2bf1bc941e683c96c908c554361fd950d0532053c01f8180842b19f410a56e18f9e158ab6fd549027510560208414847b08f402e56dd8ad21c02198c33108c947e62c5864aa30f0a7c8fc8298a1b7434c8c3860521b55b6e17c8e20adb319043ef521b8b82486c2e152eba5d621dab6bc63d01a21bd4b3c56d5807e08a2955d26725555aee20096baada704ec0a2859b02115b460ab8fa0ad9f17f40ba966cad9b46142e156cb841e082c1e956c990e2412c8b956c786360cd2b62cce70e695b0e3b19018ad831d2480c445d88ba37d2b5fd3090fa1598e2d09662a2831d8c8a0520b8c76482ab5ec44703dd5aee10d968ead7302cc0f2515b831e11048ad56b78d1a1a2c2df56b5807205f2b59c8a1106607aa99dc575094a03bc99d56b184360cfc17556af8dc2385ab55c6312d555ab627e84f902115aae372968722721e9ab54c6410fc13ece2cb8fb2ad4f10dc87456a5a67a4d8ab51c6610df131e62c5857918f15a860c781f2ad3f19b437c533b88761c2499d560d8c525832b4ec5a1091614ea874c62321d15a6e1f895c0ad33476c20c569788ca5a568cf81e29f4b02f42418fa4ad2704e41a552c5a58a14eab48c5d71f695a3e044833f03920a8414c819726ad5a36041817303815a2e2d18700ad13195447156878c5e03040f15685869e105ab41cfcd02455a061868dd8ac2b58540f7480f901e030ab3fc1d329f91fb60a387ecacfb197400f567b892a171ab3cc4f90b2e14fab3bd11908c941461fa90508fdb1fb442656758f721f72b39c34904360d2a822c709208959c605d81e2acdf116c3ee56118dc21e8a3d0d3dd01ad145e28b96110f4159b62488feb27ba50340224831906207b2b35c6df0c6202f42c481e32aaf208c413889311f6555a964c56b259159a621780ef065242ea93dc4f324f61462b33c0d10a79599624585f5201a01d4273566381a20512b30d0a520e1597e3c595590f49549e31a85952a4e4862b2ec33b01ce42eab2dc5950ca159662d28700acaf17ec3285655892a5402944d289117d51de3118646a453181c252857328ed411639a92290a9927962178329208927864f0857d0b1e2a8a4f0c9e10aea279280ec5c1203a170ab29c42f03dd594622d87e0ac9f18b43d386070a2d593689c81e291ef237447b564bab5e1c52b24cfe70bc545460e79150ac8f0cdc23452158ada4852b22c80b1159590e20095dcabcf228c45490811126579c3de51ef8f0647ba963c2d3258d498e15a9262ac833fac0e3563f86a20d8477c4f4d9e9a12663468498ac7b06641fd81c6ac77017c0e05639895e166ca9e56378332023c1fd8facac6b0fec95f56338ec21d743395631a2b20c4ab17c0b305c1464e2c09192ac473f6cb11849cac5b1b54282562b867611a2b14c6570e2940662f99018ac4f17e4257859909cd403623e900cac4b160c09256238d1a0b8ab10c8030245587e1f98fe0a667166425785f926663d52341c68d0d061392b0ec6b100be3d52b0dcfcb261d58664398466ac2f1ac414e56159f9a0482b09c59d27b5584624087492a01583e2ce8700ac1b058c832560b8d061ae2b04c4f3128d1dfe3bf87d0ac0f1d7c2e156058ebe1bc43db4f8d8b363e32b01c56f01de556a9b5c56f01de07cc939955a90ab4dac42a56018cbe19c43b455ff828a155409d52f38cae4bcaafece591df20dc46d755fb8cba19bc3b455f9807a171aafbc24d096a1aa42b355b7a05e092aad3c6572b6d3c6e73a95a71e3557d6332866f0f0a5532af9c65f0cce1ae2af8c65d0cca1ae2af7d3890d7157b614c900105413ab6332847d0cd611fc75655eb8cbe199c35d55e98cbe199c10582090d720a6aaf3c6070a312a061e883c90efa0d924f3ca8100d2279a95ac043256957961968dfcabc7196433086baabc30e44271c03f045d10763718736840f138c35e4205840a081c20e55df807e5642aeec21b0745517ea2f839aabb7027c07f55d9829e0d92aebc7830efa1baaaeac65f0cda1bea03dd2a100f60a82ae9d389204d57467ed9500ab9f1cec3b486570f095736122824700b240baae5c5f32032486ca7044dd89ba3fac24e55c9815e) (q (ReplayFast.packedGroup 6 0x2e145c8856d19e238f41338e82891f022c8f883412cc617f409d974b285e0ffc20193df214e02a480695bb05d61b2c37b848f2b4e409c27555bb9fd208bc34484eaa7bf022c2fe849128e205d42e295bb27bd50beba5808b068205142cd85a50ad204ec8f896631f560704bc98185032e06640bb817528fa007c055942eadef5bdcaad542fa16a1f6c0708473083e1f243e7861b0c3a5f14a1794d7039e329c9b58c96a85f2e14a1797c2af8b2c9ca1997c38e123c12a6bc1cf29ad5d2e0458341027645a431d96cf2e963eacbc9847303325e6e3ea8458ae97469c201822f27455cceae98894ae17073c223970aa9df022c2fe84e709d604ac35d86a32a854436045910ca70313cc2b686df27021922a37d79128a35144090484baf3651ba329c83d1096080c3298354a5a73e748e14f9f91f242dc992446b832a11340fc861308d6307458089850fae30843ea8c250f16261c30c8617039a40d49eb80e11f3e28ac07c9129182e15e43849325117622f444c978f11e21534607971f094a2f4460483412cc53e7e6108c1d0bce18943c580e102161644195974b29de3e7c45e88c70166303c82588f11016470c3d3812302ae1b6402f92d30a7e070c3e885552e655efe0e481c5009600cca3e567d841259f411750d18a76150486895458fa21f6aa12c66f00160d940c088e7a59e0f32235c1952ac217dc4c3898508d6237c1fc81c888d726144c381952ac211ac515908b22e211b447548478c4a46fa235cbfd130a261c0ca95610bee11ac42381f9206a5efcaa2484781c226144c381952ac2107c0fa844d108e309c47395450f1a1ddc3ec80fb1842305c385857b0f862414483889d216e15342e4942488d72ff44c28987032a55842fb81fd03ee075c2359545039201dc0278b9f064608d4be0c46f1cfd11ae5fe846b28222e7cae691a8af7f0654025805503ea0724a089435173d211e2fb819503ee07e484980e101ea03f40258057083e11345fe8a2b182e07242f18c270e1650443b8878d0f862e7c4828323046a211a473c1952ac230943c585f7130a261c473954517fa075c81a81f7083e113407d80ab184e305c30d87770e1638343e185c31202055c9aa8b00aac317dc0ba9560aa8b17dc473801f03aa05bcaa285c32f7b1cfc1b057bb819e0512bdcc1d3031e10dc0f94f9f8c5a02f47cf9362af6f0e5c27157b5a74600fcadf822f05ce1964bd9c0a905655ec608b8cce9cd300140814d379cd234da883c5f7220d59b62fa966caf5f23ec3d257ad8da60ababd5cf071cda0dac78a57a9854a3ae2932c89921024992bd3c6292ec55e96318904b11e2470cb60909eaf47207447791c324025b060ab96c0af4308d418a579f8abe158c25b80feaf3b0e4cac34e499c92396c12e8e38a8df370c6e282731b9936666cc83751cbd39a6734946f05863542734c2c9058a350a69bce691a6e51babcdd79b04d20994705579b9bf609b46f95799a05e4bf2bcbc6d305595e560af90aaaf2706547d5570591323f2cb8257918c42161c32448e191ae238444c90b70c92192c30085c90a8d5e3e31092d4af1b13cc2b880e90a9645b68cd916caf1705340bd52078862481abc4c4532f0151160478f54880f511420357878f021f42932c54d0a96173c932578581f2548c30786130ac2177c0fb578387f244aab59c1f103de17442e986090c16153c88b87c2a5f313cc2b880e70c5e02f40e781eb2d6620ac417888f10124be2bc0c19503f919d601186750a2a5dfe2628484aefb0b54ac8405380a6015c2f181bd080d5dee1af8361001e198c1265741ae8246cabbcc10b2e56163c62848e983a223a2bbbc42b031e5dd60e78830aee74464885515da2ba0754a8951678676459abb8c6df1c2d5dbe3659014aedb0724239804f05060922bb5c19907f23eac04288deaed31894323576781b6443abb2c1a307995d8e0b090aa91070f5c22f474d8cfe1d34441570983e207bc2e69708a54f22647e592a6ae0720bcb81889d0b921532bb0c6230c915d7e45e88f12e3f188cb8e5447a88e101aaadc56f2ab54e1e2f39386ab93179cb8f537b8bd24deaa96c5fd2a59066e0ea819a8dab1b54ae45509831e5422a05c01b281545360c4914ca31315bc8c4575d8b9e1f0abadc4fb0dad5c86311957928ed3e462238f90aac7188cb90505783a642047e5878d20ad3e467e595631f215d66656911d186d558e0729562ad67039cb59854aacef59dc4635757a23a5d52a7dc28506951f067e590810f7e1f0430594faaa371acca8d50a785ce56fc1704f91a1023f2c2238f91214d34de1638d36ac231d4cb0850658c46179c832575591761922ba9d319175f425c3244a139426019c5d757518d125d3e01f8230ae7f16f4b9f574da736577c3db574b9ed2192c2c88a56acf74e64b3d8230ae931e243d35103a20606c2b44d6890ea94ffe3e085cf27fd5d1e3a488c49187204c86c8fcb117e230aba2d2b10a915096385857b284923361f088ccab0313e4ac057018b165c02ba1c6230c3e32dab9ec0652e794c2e2c8930aa9ab111c38394d50f7e241c85b904f118741ec30288c2ae834b5c483573fa486150280fc06b203d5cf61f081b0ae77111ca465739830e07c2b9bcfcb26255c6620097188d4b1a943c2556f8b3655ba963c03b258d5cd63779308ae634aac3ae9730ae67) (ReplayFast.packedGroup 6 0xfe4201952d048a022c2fe81c3032645e4a968341044e0ffc201813b091e53fc775814509d6136c68682e1008a4d12686cd0d2b7d13ae2758fe91129336e3ea846d0e2e336c5b18b9508723a7a775c341011604ecbda91c099b7571c66d4e9f9e463b7c38f8f2499b7329c77d8cbf0e0a3c225bdc08b068205142d2813b044e100ca7f83f907fe042424796630bfa2dec8e0952d22f2070c0c98bbd19b656ec686c0052da5336e66d82451129336e26d84d7008a4d141724b7b81160d0409d822708060ffcbda493585c256d4175489f9a1a3bac13a825b1e763a7c9c4824a8f6b05340ec44d7ab4e409a113c34101163eac0c9848f032e135ca7f954902760664bc981c101ee598cb6980050152060423982e105ce089c7f989352f36569a26bc08b03823eac0cc819301ee17f4b5d87b52d1d042607b808b0bfa04246d395351f5607040c984d7019a5aec0c044d78212022c1a080f709ad1ed610e818089af369c7d5819703265e4c0e085fd2a6a5aecb6980050301061638292648213123c07b808b0682598ca7f8109030a06540c981970332552409d814501c215a42cd87b509ae227c5bd8b7f170a2e2c2f396f696f705142b4813b01c22c1a44fc89f163b1f5459b47b58c3e18843128b1c89af06140ca81990f6a135c5cb47b5ae861ed2594c75327852c1e0e792390c911ed60708199032a06145838b0b0f6a2b5a583c78b03a22c1c5bf8b850c1b4ee4279860c960f1ed491d85e718791ed63c581d32f7220ac7e588bb264a32549de8ca289af311c8338cb68213022c1a085fd03860424066803f09ae0baa31fd1b11789135e04585fd0386042401f8341019a0014ada82e08213042426b87b50cb2022c1a096630bfa03dcb1c81c302ae44ac1fc83ff030200540a68b290a0a0d04b31863f113f2c2c5908b2715ae11143bb94748c7f190444f879f0c7e186c3c38b0120ca2cb244fcb3710b31f5459a4109811603dc89585fd03860ffc3da865909ae060459483412cc658e400a865707f2003c1258157160e042444a8fe90faa13a42b48cdb24f5042604583412cc603dc89587b509ae17f4b1c865907fe070c0c08b29160e0fe40848fe90faa13a42b48859016604ec0708f890c4a073c32488bb1f9607ac0c78ba68213022c1a0966301ee44ac3da84d70bfa58e432c83ff0386060400a8505091e53fc5948b0716f6003c0a6865b0c821f5431f876b0d2e0424268889e96f7195c1fc83ff0bfa070c0c0800f0496196c7ae95bf0d165ccc9b88b9e965305341a081f716525ed40959570960f1ed432b912b07f20ffc04585fd038603dc0c0800f0496189426b83412cc658e40ab8b0701c2050c09d8569016633c45bd4b078c4a022c2fe96390386055c89583f9160e456c0e780b3028a15a432488bb1f965d6495681eb031e5e3c6194b29829a00541a081f72f6a0acc095958905c52c1e1ff85fd16fe2e147c48b8b09e615b444a93252b7622ec251930089af44ac1ff83f9011617f40e187b50cb619641a0966301ee58e40ab94ff091e06040078015029a14149ca84d70286051407080b302121f5423693d7160e2ca4312915b16f72e645bf8b8509e651e2594cad7166e2c2c5908b27088a1ddca9b4b0796f6456c58397b9106624248d9857916512dee2bc858516f5456e97685cd22b504260a185050c8218fc30d879d283e042293dc62524f632dc64a938119454e562fe81c3029a0fe42f194270faa190431f889e8f6b022c2fe81c301ee0d04b3193950f6a12c49c484ea8767063c1d94cdb81665b4a42cc64110b11ed689583ff01160d04b3185fd038603dc9ca8181002a05340a787b507f2003c125822f2c72336a9efcc3d183a4ec45c5527b8c4a179c99292ed117a2d6c5cb88f12639336e059808b0682598c2fe81c301ee4e5489586410d762254274812b03ee21643ea8ae707f22e9c7c48bb9272e250e0e793228f6b08bc04583412cc617f407b963929fe123c17590a70d761b2c27585050ce61bdc2ee87950e8e1ed430d493581161aec761485d8412082c201829881ef03dc247c2090416199c32f808b06822174201848e90bb082410586670cbe0a64247c6bb112a25a207bd659011647c41a096630bfa03dc0098665003219aca7f94f52a72100ca9a8fab03825e4c959818502ae24d4a8286111396256c3ed96d30e2a02cc3e8841f091e456c077885c891f074c24749358032076466d448f926a24fc9b5894281ef022c8f883412cc617f424780cd018e5524806952d032e05dc895840307f256ec07b91690c7653bc53b92372b9a065c8958403011617f4a88812b2ba613b291bc2e30f6e1e5c1594b07960e15b4582515b839e48dca494f998b36563a07bc5fd011647c424795492a5a05dc06680c7201a065c89584032b760d04b3180f699e31894a49904b117a192242ecc37182e41cc655485997862ecc5db8bbd0c5a4e0207bc19722560fe4201808b0bfa4f7c67895cd032e44ac1ea952d02ae02cc04585fd2a22038409580f709ce1c04240885d1f325cb442c4f999866310c61b856d1b9637e41338cd290bb2f0c5d98bb715ce2ef4316856d24f64b6242cc18f0882456c42c885d111e413c0f98605039e2c9c5998f9916414f7e07a95cd2a8533c60cb912b07f2100c04585fd1f122d945bf82352b9a544409580f70e02))) (q (ReplayFast.packedGroup 6 0x467c9e15807ad1a007ac02c1952d1a1004be181c9038a16a403b816d2609600e46985c4b0035e9443857d78c4a074405d943f0c914416beb8f7d22095ffe3408487107720ec10057fd8aea5fee25292309147228c9bd54138086504abfcd52106c95fde943861924f95fd63158161084a42aabf9d2250bc55fc61fc878107a15fbe0e98830a63f3e44401931eafdb0d0c044813aaf9f12942bb854ca4631c2c91851d5a3aa4c925fdd1b317f5499e3ca9266a74b18c49d2431d863a5f3abf5c1610b71228e45197e991324b228d0d1a10f4d5f9e1a08472adeb18acb7a411b82be0f9408d81dd1042412c86c887103520474234411b82360464234916fa2de06a2bf2c31708e559b60ab966cafc718d42ca853aafc318ac0b081deafbf18ec30d57dd88b61f7abedc6370fb94b4625e84830b0634a49688e22afb317ec1ff817727020702bebc0e52d795f5621e8901224255c27c4c19521163e2489457d3a8a21922be8c2a51bc95f3e05d8124a5ef10bc97b569d82c6434ab0cd0d92c31476e8ed953ca94b18842b694a4accb5f3430b86130b4240ccb4e8b7b029a5e2c064966522915f3630b86130b421234067853aa50718f437a9282af97155438b570b81ca5c2aa77c19529dd5bee34496faaf6f1a4cbdb57c9871642d2be3c5e309b20722bbfc20f04160f228b6c6772efd08461088e3d04c63452108c21104de34522a4c4f322da15223bfc24729621dfa35ac36f0d695f1622391051efa4bfabe1c4012f73023c7d5579b86465e82bc9c3250e120c52198c423066147368e68646af1f232c36580df055d5e1605080d6aeeb1094aac57598022005c081574b83860a4c0e257438d7a0a5414b81c0a95b013ca565733832a07da822c0e920895cb61958a3e941f3d3c5ee832d0666283ab8dc709182d5bfeb7f8b5aae0f02ac08156ff972e1d4c5c556f79a42043466556bfa19e5afab69c6b3148d5b3e3a98bc29c870b0472156a38cae5a8ab5dd5ab2485598e6378c650ea6300ab2dc1932dfd3db62fd95349e5f596c7b68f2f0e363cc2b2dcf331e721c9c79e522781f251ea8eec1950392544c09692269e2b09ac12f8e3a9b5f36bc8ee8f14a32346441b783791ca9464672c83731df13f76146908c9eb70f5c823487f80e6022c0db92fc906b18ac8c846b587de3f7494c420390fe1ad2012c025040620d47ad43bb8776573292fc70b01d2497c3dd51fb913242048fd85cf0f75591e0cc83ccaba718d4b2d55c78c625c6aadfc5850c9156ee8da9599a0ba4ee2ac7c8652a79508e2ec97be9f373e6ca1154fd8f1a074c21f94fca1d3074c874533f82be4cfaac4c78d087254ee1a8953b236555c60e89564aa7b1e2cab255378f16072aa96c78920e9529638584f3294954261eb8462a5d74bac23254ff885e5dd2a7ad20102ae0d3c3a4839ea9df17ec9f4d3e92f0133de2fd81a10f02113c8f19781206a19442f1855319ed524e3bb842d20f151e68da9443921250be88c93c2a833016c12453e9af7e07e29efc2a305c94f0e194881e87c70f8cb2353bd8f164bc43d251d5a4ca22ea83bc19700f23eaa3e0c3df20ed10ce21987c123a94a262f684a525114e567f5921aa70318cc7f595caa6ff032c069801ea6e315b4a11978f11754d16bc387811cde0f4a22ece0f08ba381a805d5990b8e170c29a85f5252940163e78716948b140c36b86190161284e6c68e1b06f6381a3acc67f0eb1279e4f38a1300d6019452249e793ce2a927f7c2b50df51d662da900b1fde1d621dece0f081e37921ddc3bb0779092e802824b00b2178a980d3011bfe4fa46b65301a6020bf41868dd4a603358417c8d5ca5cf035405081f6a55b003400280929e0f371c6fa82511bb10df61be8d9b1cda0dd472a437d86fa36ac1b98dba86fb0df41b88f0682d7051c0b552998e720d5210cc6790431194e1d48652a4f75064a0b84e6a4970684bc392398c3207fa8adc3df26fd44562f89114a13b010429d5067a6be0792832c6df065255727f9c04b27c53f560ca81c92a263e2609781d503ed3d762fd915c9dd711240d091f307f20754bdf8a810bb23fb41e6866306c93a7e44c8fcb039e5c1a686c59d2f09336e0cb80f503ed2dee04585fd0c72122c81985a12d9e139c0b7900d0192492a44fc1c525ce0702373c1c109ba1c02275c2bf0dcd123e1db835e8767006400580d8844f0e3c7ae4109801e005408140f7844e042424780f701160d04b3184eb019a0ecc20194ff07f20ffc2369171181e308404585fd2c7216943eb953d09462ff46138c1728861ddc2b792988767123c113840329fe13ac1a0808b2cc603dc08480cd19b617f41ff83f916f611b41d99171192e1f642d28fbb0ed654f430885dd0e8e30cc84e8b7e876717f404583ff07f22dec20194ff07aa11b48b8889f07661f543b58fd51722427462143b39722310c65f83b31665227e04585fd2c722dec3ec85a50fae1dac0a1953d01c2177c25184b327be227c59a8c4719562e5c66081d10ade542244fc753113d336e2fe808b07fe0fe45bd8403177a1f642d28fbb0ed654f4308861308da17748f98747173e2d0484e8ba689d7089c20181090682022c0a285a5177a022c11383ff07f217f42758b7b86be42d40a881c289d7089c1ff840316f63bac0458341028a166c2d2813b07f2042466d97b5044e) (q (ReplayFast.packedGroup 6 0x65489586bd108e1e7c5ce83a50392071403e94a9216a08a4425865f0ce225c43b48e89846a0f64744484b832a07148ee884a908f06545fa8be90faa2be45fb953b07fe44ac22187770f1a2fcc4238bdeaa77110ca9d8bd0a6af0a649ab82a0ae6f09347e054a78686529ab44c63d227954ee0e8878d2a7559fe5f48bf2ac331c24a3f84a526b147562bc870523a9537e194912c969310e43bb8b49236551d63bb844328e952260fb861721914ffe0c4927ea5f3162474b527f80ce17c41ef96190361499e840920697d32fd45f487d317ed45ee2498672a21f094c76c5099817a2f2a6a2c75d24cd2fe63c6967e97d32fa45fa467fadea5fac33f968897db03a4bfd4be98fb251e45ee4be78f1a44b25f0c7171c5d2f6e30b853897af00141184b4fa8f639bcbfb4b4990be06241a8909894370c9c40f49738db249fa472d7371039219e43397908f870fe4971464da1022264382857d27fd15263268bdf0a922be484296f901b61f6437e87c311ca25cc3eb8be892e702f469687d70dbe2fe2472c7d714451f0eb7c8a1f210a5be406d87d911ca2d240ca8a1b169e25d44b98be72ed61c142be8bd7254a10e440e87c323862f2c0ab83ff29112d3e2a287b9017a288638287171a5d286e84287d90dfa286c05e8d2d169e166436f8a20969f1b7c5f64a1ba10a2d3c5f048e5a10a5be406d87d90bf6286c1fc819926c254740e48b9d02ae017c4728bdb0b32235451048e581ce1c1419c857d11c92f6e37e8d4517c1286e842982317b62f9c510818f25f260722a4cbdf0a922be450d8a1f143642145ee833b01b62f9405e8d20944328848878be697df182c8d14a1b8f725f6c7dd454997be193450d8549210a3eec31b86fd0c2616948bd8b4d30561f7250dcbdf17ba286c31b87d32a56288cbd38bee94372f7c8428a1b29be288437e9770a9bf421450d80db15f202f46914a1b97ba286c19d83491be915268428be517ba152431b90850dfa5dc45fa4d45a9be2fb22a4c5fb2a563eec328856917d6287c57c80e706764be42e88548969f42143ec86fd0b3254ac3098be5017a16246ab86df169e47cc2378d44adf3596484285fb0b4a45ec045847103925be40e0582b832a07e489587cf068a0a547975829867658ac23283d5083e53babb9d77311f519365ef864d15195e9e19d8717069246ae3848dfea25b44b43df464da10a60a43268fbb01b62f9457c8a1f17ba02f419d8d2186923482326d8290c6e19345fa50cb8072432c0be510f8b1246aa326caf9210a18dc37e864d01b62f9436f910e8c9b42145f2864d15f22f7484286370dfa18cc36f8e2d0ade2fac6868b4d2f4e2fc2c14cbdf0fb22fd4c158af930521f5c5fb86df0fb2421437e982f305a34345f5582f8dbe1f6484286fd0fae15142b78705305a169438b8f52b05b036c887d10f143d60ae8428be4b0532be454693490fb22d345fa98278f1260960c397c4b047073c8798bd70dfa537e36f90389693042c06d8b4f29be2d2437e86df1a59222631585f111125faac0ec59917d943e62f890f8af4f10bcbd35799893649240e056298d8a58a49515399a81a4e62bb3c62b22a959167f89798a35b0584033937b2c8a513a81cc10b2ecd3a5e0e780e5303907b60e792d9207207b2433cf9d23451f0e3bb878d235a219c3e14e899d2e38e41b98e88adc718a4b7142278e7e089a6e0cddf04da3702856d0ad035523360c488cc9ee7215c7b94ccd999a52a46eb58218cc61e0c1b283cca4ef00cc93b48298c4a073c414581f90f245868569160a2db009c8b6581d865602f4b0a536d8ea6058c10b83db26d9466e22583d08aef019c25280e90aee048c8cd854ca22b586488a57639d2609a473e573d849a0a7ab71c5e90b7533b678a8cecac4307ac45d85cd0c89449e21d91269af339fc6bc83011d5d56a621a8e989d1b08d4746449b8082126aa5ec52b260d4cc62f781892e79449e3189794a24b44941d750d3864a37ea84dd04f25513d9e12394af048a199400192349d1b0d4421a8e8c9bbb006400e81d9266122960358161114912462fa85bf0b8612447b348e5a54e5882442d44d282608a23acc62b2ec51d56210909a8e73073c869469b8b96449a1a6c1f5014e5e7c082402dadc6371c0168de505761b6415a82c11c2237d4469828d1c2a0d343938e12869b04dc29680da840717dc2df40d99bba0c046b3402d8cf6379415d96e30db20ad46e382c11bea00ec016824f05160a3413c8ccf1c2a376401384c50d360c046b1809f02520364283820322d900b636c96e31b8e0b0401d8de5057637d415a8229297a56a470a834d1b1a386c1b482b50e7200b43708758869b0aec6fa95a91c360ad401d94bd1c2a08a41b4838b1c020d3439cc4bd098a2214667434d8e720aec6fa82b50eaa333c099834d08de103c70747558cf6009cc0e888111ca1b843aa4653828e194a442c13311094ab60489025801a0352442d2ad01a91ff604f902480e322143fe8070b03b1b8c24242c18582348ac0dd6e31c2d606614981b9081939de01a8e76b02f379415e8dc694cb299405f80c113b129964f180bb14c9604ec0980bb017e2c82160ce1705823792c0ad80f302360446fa5813949a03044fe58119a460ae46f2580f856a036ac06d80d058e0b046f1580d9bda0ae46fe580b9a4234b415d8d1eb013) (ReplayFast.packedGroup 6 0x8a432c9374a8d34a7cb5e4117822e37e2718d4692e7e1c7c3918e30ae7f37f438d8dfaad7b07ec0eb82aa9ba7068454042f985f237841798dd285f30be41768deeaca72b7411a8afcac43387c710871d1c39478632d91e0a9af1894a6b55fb865e1192a83c5e720d1380e0c0801f032e23aa39cd3d706be380a34dc351086e074c0c783db2f2a1ce4301869aa9d7086c2008298a94b03bcb294fbf84363efaa3fc6392e7d4cbe44a905ea57b02ec09052a7a9c20e54a80526f8b7e0e5c2e0526587160e342e3505f9a6e2e727d6c47b001600740bd95fb0b89251e0b0905e8a33100c95e41dba592226c447862f09e6120c451894703b614620f7c1cf03dd36e60168dfc9aaf02fc6ab47f58fea06aa6cec1572389362693297549abf03bc3848d8a936f022c7d6411f918e202c08f4973a12e5d82498c77724dd242e07796bc8eeb1acc26647738c4a19fc7e588bb20f519fe0c381cf265d193638584431b1111d631281cf0af6039cb8192a72c4102664db866b0cca02644b98db912b61f544eb87110f1a1c146af89cb0af251fc49184751262253c71786250b5a1924ba085fd1176264cbfd90810ee21eea23ac5790faa275c382878d0f3e242c23a85ef1ec622ec45e8899210247ec932864d1f4e46cc3dd89b301c2107c4c985cf0eea1dcc31e81a10a8e253c0ff860109ea53ac6ce86190cfe261c4be89bf0ec65c8aa3fc9b71abe272c2bc809912e636e44ad87d513ae1c14a3f89310bde192c45d908124ca46cc070947b132551fe6af89cb013225cc3ea89d70f1a26dc4a78625236a10f4a528907136642dca83947f135936e64a789730132357c4e591b10faa275a6afd82b12e7274c4a7863103a226dc6dc8973306a60e44d949739b72253c4e989b7126225ccc1d89ca92e707443c585ef1abe26cc31c8972b07711ecc1d4db9929e26dc005801d137e60f44e5983f126205f40b08099136e19ac33287d713ae1c443828db8b07f26dc4e9894f03a218c4c1c89b3013260f44e586350cd619bc00c80130bf6523c3eb879d1bba0654afa844902065e02c1ec9d30c6226fc2f385790c8a22f482588f1240211ec8e185b51c214556312915492e743bc4b988bcb0775384a80983782ae1d24896582b8fb202624b9c63108f611fc82588f103c625cc3d35371a0ba1e9a6afc1d10f164dc26aecd5d1abe0c0c6b65579889a47ca99ec1952255487621096968c3b231c88c8a1a867717f4a764099a43a269c4db861d137e02644e5861f129e15e432488bb117a231c840904b223260ac858887913ae055c49885fd29ee264c210983708ca0cec49148b7a67a21e230ec47b0c3a272ca70950102ae1d2445b89d3129e44b631891c3104e23ec84f48b7b07618cc72f8fbb0fa6248c4eb833b0f1a109c382912c8c3b17d430e88b713a660d44d9856d28875d8445e8f7191e24ee245bc47b129e1894335866f0cca197431d91a70b8216fc7b881570e9242c440e88212096420442988bd116e264cc1989d70c8e1e3421385cb0f79187649885f508f6002c00e861d02ae510c31d965d0b7d510e2f789d30c4651dc8e4894e8c3b17d423d85c10b8a253c30e863b0e9243bcabc89d2a43b26dc23d8099288660f431d89cb135a15e42f6983f126247e445e904b129e1894a7590b1243a261ac1fc5ed08f617dc4a785c10c4a055c8e491f8a43b055c90e583d934e02644db89cb137e15e4992954da85e231aa21c7e10133269c4db94432a9a0262c1dc47b00160074c1d40998fa60262c1dd4e12a0259763b1817a8133253c49889d32cba264c3c08099137e607ec048878813359744c985f32f4a5fec415809912b559761ef81892216607c43897a5137d553623e85fb0fa653b472f894f13a6264c4df81d10c561084c1c89b3291e248caa6965d12b555362fd81952a9a1f3470758398f161832a21c9a7136e275ca21982ab06f19ac33786650cba1084885950907ba0f7c7b8896b2a6224c2c1ac6392a0960ce23e85f729d960c6a70939b2a014cee0e9933aa497113c925575d820607da91ec8992f9d36760e886251ec202eca1f4d998bce48f26cbc0e70f1a15f4bae43739b3a365c1b783731b3160be2f6857310513c5e75183a91e2d4b0696092feaebb20cc484882f113a1c1421f975d0a9960b682590b0b057109cc1145d5831217548d958238f1a523272fc6332a0936766cb8d9d06da0dc472f581bb036371ac0ec43b0eb15fee0d0954cafb71ec437b57a7819e02040a257918c4a53aabb5c63b0b7d56a63c087deaa771b1c85c51139f5617f488948f3894a120c47953e5ab2e53e27cfc6231f3e4c7227bc5912fad129e25284a709ed330e0878cc29cd306040018e68a3bb224c28c517f87fe44ce0bb91329d43465c8bf4e89a7ca08ba444c4a5090601ac444484b9b1a069c667484792f62e741d28235108e3d9cad44847973a211c42583e11519212e2268bf7083e2e7411a88470eee46cc481885b076a06245464847908e1e7c0ca884b07fe44ac35e8fc3173a0e94744819504163d9ca54844d039217ec3ed4e89846a3a842378971864a3a12425c97d173a212c4b8846d286925c642583a5041611b47b3484b973a3a240ca8847046a1e7c1d2912b0d7a3f0c42585fb0bee1dac4b88e930fb611347b34e8987b22f424b8c20f0416082474489709097))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c781515f83a2457c839960d131e30f42fb8ef90b1616142c88c3118662dec519560d8f321e4c3c0844b03320fe494c83cd0bee5764ae8c76b14254f3e10b87c91c1e10ec9e7558f8d7a38c29e7c6192af22d6a7cdc5851f364ee29d8d71d2b1e23ba935cb9120e6310a77cc6310c923be445e525bac7e19228f2c81d1069457e2f3915ea29b08fc1e84dbb886a3bf2616cef9279d23a6002925a8a1355acae842fd99b6479210bc61503960bf410b8c030f921f143cc879b0f261864308850923e617ec4d389a31b760664474882711f63bc490093b918ca1d2462d97eb2caa57649d848e983a2470c41a81572fd63192284c1d10c621e1c30888e92fd617dc0ab8ef903c222f440e882711f61e9c900874918d651dcbb085ed10da314c28490c518b5085e30a81cb05fa5834935960d0f921f1430a81cb03a20bf43cc879b0f2618446168a9f134e268c45c8821104e229c47d821724024ee4632874918b65fc49f99321218a59540a58c530ce617c4817914d07a630aab06c2fd18054ec6339902f07a549ae635933f153d23a6b318c0318ca23a42f38c6a9b772dc48398c2a985b17942f9915f153a05fc0af8dba972703a46c346158c322e4c93595790c2a2c040e58b0b10ab41cc56b461590aa29a45c98b01185a072c30a92990f8e175c2fe85f716664ec47cf8b2ca76315a42c585790abe2c5294cc799089606641fc90412bb20712935c85514d103161ed80c4a03f162c80f485590aa30b45994c6d8bd65832616c7d717270bf4588485585fa2c4442a8b0096e7074cb53485590aa0f6c58585ef03961864a3b88bb1f964c3c9438ad690ab186442a9287039643a456b485583962dcc2f787990f2618643088b0b031241cc56b844d17261d240fc85db203a055c42a83829727069430c861103f24f5c2ed932096e72c042f781cb0f0e583459641cba4d61864c1f81cb2af261020e5d83f0f26072c17e929916e62e4c63685fb0f3218443e287c9185a06649d895d920820eee1dd83d297271e4cc214b738f262dcc3eb8b9283971e4c0e58b96b08b1a1c34285be839760fc94c87990f261844c2087c9308a1e040cc83f9079a0d3caec97eb0f2660f4bb488bb10ca1e1c0e558458f26611440e904b1f9622f4bb485cd25fe612621b8c46b08b1e4c30887993089611e2c58828b08b073c96c883502ae5fac65b58438fae32f2c20c2fd0f2631bac1fc2fd0f2631bcc1f87d70f264a64a1b8cbcb07f1e4c5604869886e21a488441cb8876072ac1ec5e7196d4ec6bf58c6702d236ea616c361276230b2c1dc1d10c5e4b5440e91449b771dacb318dbaa86f1894a1b50f1ac7e43c2c1ac43b25f15e0e0cc9782a1e3189487855598bde0f7c2109086a5331e4c61251658c4a42a68b290a8a16755643d34edf87be42ca3f6c14700521fb494c472f894a1acc39742f385e63b7a741d02f1d054d7e8e1935f2a6d60ae10982a51c890bf621182fcafff1e4c3f057f18be64072bf5c5f720395eae7f485beaf4f1d4c61e504380aa4fc277cc6310f0e184482588f103c2410c3d242fd8f92383a179cf2505e60bf477c5795b05a21c299dc1872675546610f82e105c61bcc06b43bb87f60eea84dc86510dd21a684d8868a4d71e4c59a4ef99b065ecc75f48018b2a13e493591e68fd71b7ca8c93b881c71acc70a40c586a23be204dc09b1002030c06280e302ba1faabb1c3f5038d5d561d187b129a55cfe14d8e371739391e362868b0f621be26a0c27d295534e609c813505c934ce362871485770aec16182c70572391a15dc2bb1a720adc6a042bb85760b1469957319fb65edc2df45b78bd216dab8ac1cf0f1244121a6c55f069a36bab7ac6570cb21c4ab5ecdaf0abd5a3e009801901fd447e2f4911eacf7055c9bd563fa12e4c4ab16c1cf217536be2ac861a99c336bc6708d9b06f236ea74bd1912f550976580825d181e28ac74b8b5a8bbb003c00a80fe80df17741e74023804604640375577829e05f2aaed5630c95294e0728a52aa47120c6aa52bd86664af2243c4c5090d2c1e3128b06840300bc10049478bce251aa86c5a12f4d530e01797fea7030664bf84ffb8bd65faa7ccc5f3270101d603a8f9889d719f42754d998c423662244c68109110b5616a8ffaa8df17acb7a4ead9d5a0262720ce4101314d4e07c952285bf0b7ca6140af815e58b247ec8fd013140567f6866120294d361b4963ea63b18f4b9852c1aa1a05fa955c63d25554a6e19e957684875dfc121518787e6461a8fcd5352d1d476e31d929a80f7000c03d510f8ade557234ac0430d29436e31c967a883b162420e4ff18bde436a7c2c62726993bc6314931c9d4b17b48fc4489805e1222673c73519ce4c92749d35325513a0e12680591fe139f631292c09ce710ec8ed4e4d8b0e51ba724c80310123f2c46097089c7f073cb384e39832a51c48b84cf980624b92100c68127aa0802679c03f072208a2675c129025a011212ecc0f0b1228aa12dc6392e29094612d82511c9a0974739425184ae0944778425b9d4a3a0c1348e3c84b3096412d8f8504e609c4679425b84b233ac73e82751d25096612c8cf904b609746824cf984b233e41318ed884b30964130825f19f938de71b910f1c9209641308e4e9c6f38dcbb1826504da3a1271bce391c6e09cc71f510f84a2095c88753758456) (q (ReplayFast.packedGroup 6 0x171a5ebc2ad055619645eb4e51a73216fa721c10327c613f45a94d3d8d8a3e5269ace511a6a0b247214d359a6a0afc69e587f802a001c06a587da0ae207272bc0051cad61ee8fa82ae915f1a4c45758799196037c1555877806a08a2c3ad4110541495632b9254a76723a4bc593b2b0e725ac239587192d62e72c37c393289961b62c894d6b0d750d4623583f8d4652acc1f538188964e02c34c235188d619e07293289baf1644c304dc1b0ce37046eb5867b0ce382c1298dccb0cf095cc32c2611b89618e7038ccf04ee3852666c06507c23332c30c1870bde39f2c2fc1c5032654baac1c1572b0525ce989859112e561760338b3cb0b31c1c5e253298b224ca47b1496b867a25acc2c985ca8a31644a288f62b0bb11bc707585b87160ef2c2cc43d178960fe0cc8fab0d795d961e486a92ec925ae4b5983f0fae0cf45de8a851ec622ec7e59859261e2d02c2cc33d08de11c4c299857974e615621a8e0eb0a71e040d0985107a125ae3ea87d708de0d0419e8bbd142e2f0c2c8976111763f2c9898b41032a25ac9c09851afee39bc0fe584f82ee0702c26d02f295561061818de6a6675bd446787172dea4ccabc6c7092f1960fe1a0833d142d2c1ea7785fb0026002c04c92af307e1942271c0e5031e2c1a1b1ce0109c66104509800706c5138e70095d9044e196c27190e2b09705fcae858438eee1e240c78f7ea2eb1c1c8ba580d9c026034871901b30396036c068e019c0e38041b5836f06da386c6e397b71b1961065099587303960fe2cc80929ffb198c7fe581d9c0e371c1bb8d8cae4718f4b915765848e09243c09764b01b08bc5098fd3000e1212117c03f2bb2196c11753778f1a4412793c59126ed0de67858e61301a0de41bb8f27203636cac06cf0b1cc20dac77e580ba7ae06840fe8dd330423fb2bedc43d086a2eaa8bad175243d5e4617582e10d161b2cbed572780fa070276cc1972e4d396e37a863d2e51393e72d826b04e2393a72dced904ce396aaccc0e924614686acc91b292d72b9c289957903aa2ef44b5835f174e53945cf496b8c62065422681fd2af2073430983ff226625ac4b48bb90f163da4bdf85e71f3622f42fe8bb3209623c48e193630f4e055c05986d92341144e2898b40ad4f05a42dd56958842442484d95088a27144c5de564da24254da289cba70c4610dc0e9818f15ce07b4954932302ae20ac7e58bb9209623c445d81e30c461e2c90086472ec21e9c3a485e50a26431c5d9560d9ede3f2c43793c2a5df18e497756078bfa47b2734c1091cd114762c486df0a39568e0019411068608849ab55778c2e184c067859701f214ec01b813ca8771204ae44eb5880650ec0e0411f823e4c92728c2bb1ca23ad415e8d46aae718c42c480bd0dbe14748d154c3ad2a117aa5bcc431ed230f29fbc17f2aee0e6a9ded3f71be94e0ec06980aa6d3108c21a843b16c140ae7af902aa67f1bbc2a052e58c76581a93ad50121ee40628d0c8f1111a1e9427887490a8220441d14d6790e24f0a6b0c169106a33167d1937a890b0e34ac3402b8cf600ac242411598862c2c5fe9791152d02a605481028227044c6698d67022237e2089c113022a047466241139996044c6b051918cae52da893c63d0a7d449609493e29df318e489e4c2d8c6e54aa5a9c63d0a751476304860b234214725a5c1d12cd52a2e22695728d0b1d942e14615a706179c2f58abc842f055c81d41cb8c2a4b945458ef90396085c93a42d186a210d49de42178c2a4b941688ef9042e29ec225879b0f8e1a1230aca8b0c2a072c99f81cb0c2a085c545912725ca1f5c5c84a8b842e1f5c77c86151516308454881d121de22f4825915518392a2e10b87d718422a2c10b844d0c2a072c0e8861916964da46164b4b9df22a42545c7c905a21e6c3e38b5b0d0b10ec17944e1886a10ec5a942d18f922d2c27082d10d091e6617f8dd88d0b1f1c7078e19060e3792270ca8b25ca3be430a87990f2618448c887c71c2e3864342871b1c2a1af438e8e1309c2136c5ad85bf22491a163b486850e3638528c8cb4b2322085c77c87990f361e4c23894c32ad60ba415991f511d24f62a61ce1b1426381caec836f1c01464610b8b4b0f3202cc16c847129861d248c895d919c1530e30a81cb03a218c4b269200a7bf3384aec8e9696974b9477c82170c2a072c5a5879b055a5f425a5d3df279e2d1c99f87d716954f7e53893cf8876383a545ca8b042e1e4c19e879b24860ab43cc84710f8a55acc0d824f2ad61dac3b485b10d0a1a449e795a30506333c70a8dc71c221314a614f878be64c82545c79b042e0cf415683431df21e649ef878107ee568c1418279077a3e1caec8015000e338406a8d23199e36347039817034e2a2a9efc79b042e0cf41568799279f0d841de52e5842e1e643cd8619089a4f5c0fd83652f660ef61de8e00a5334b9400193e2a4eb29ec8398a96a4d702cc9ef506987b20d44834515f800649d2892ca91303a3072834c435046a449281dc1d120764c4a77cc1cb0c2a085c9e78ef90fae1864abc9069253249aa834c7d70f0e17dc2f2906919613be60e58615042e4f3c8af86192af21e643c987872a0e3be494c85f717153be63c3950703a20d845b28b8b0bee3be450383510c6258345bb86431176219421a95369df3164477c560d92ae2dec07b8b7f0dfa) (ReplayFast.packedGroup 6 0x6bc35e88910fae1f64380806f025604d4a418095009e01447dc98ab2b9e569c1ca82eb1a6e5cfa095c06f2cb25a2cae582f30c6606bc06287d70fb217cc12583950eca11ccae6812b0dfa3f94bc880a10f6a07d4578412bacb217cc3eb81af2d16572c03782f30fb2031412583952b9a1af40958afbae7e62d48ff8d3682575a2c1798701035e01bc2f9979102565734578c7010b3a1f5c38b930084971af42f992f32b9e092c0b8c895173d01beb2c968b2b960bcc44886330fae3904380859d0fb21374578806f2b5e2f32037c7d71c8213745788afb2cb25a2cae582f3035e1af4380859d0fb217cc0b88395071e11cc1e28b512f2204ac063954911fe01bc02e4b518dfa5cfc97398b495f75964b4595cb05e606bc35e88910fb21c042f98135012a00340278fb70efa1da41ca8e372f220aacc5c4af18e0216743eb86570cb21c4417987652cb25a2cae581af112223a40bd800f2756092498044dd889245c2179c5f30e0216743eb86332d16596493a86570cb21c44b5b96592b1e06be06286330fae3904380859d2d1617ccb2c8343282257a40d7850915e2137480c92750082195c32c98450e2261d409a812f1a725adca7c88df0fae1f6437e82ad05762bec5a882f29a730d0cacf44dd8a121d9426e8f7695e359642f986332d1606bc2848343018a50443eb87010b3a15a43ec95010e923ddc2398135083e5e4437e8d3717ea2bc45fb87890e0e1efc48088f124012bee3eb85f30e2e4c041e2c3c5078e5912578cafb15e2145c57945099fb649ba0d7d6590c660d0c062941111221c042ce968b0fb217cc78d81af2b9614246af4bcda5d24eca284d6592d1617cc31980c528220d0c3ec8f1b035e572cad688910e02167409a850911d25e2c5e68d39015e3fe41594bcd8c661f64ad687010ad21f5c69b8bcb97962f545fa851717993c76b22902f0f09142638096592d1617cc31980c528220d0c3ec8f1b035e572c448859d0a11357e15085099fb663142844891acb25a2c06297d9181e59643ec968b0fae1c042ce80c52fb2309c2b48c250a2e305a0d7d40d2515031644896590fb25a2c1b498d30e0216742b487d7195a48ac06281af080663220d7c7010b3a1f5c31996590fb25a2c1b480c50a12198c33487110be615a4ad698d31e3632b464f86df1abe312491583431e3a0f6c56185190112065cb9e40c5acb218ccb4587d70e0215a43ec83692b5a634c78d859d195a327c36f8d5f189248ac1a18c8f018a0a8402f8f990112055c56185f107b606240d78f1d10261c0cbf440c58fae100c0628ac2a457327c27986df191e12949154d5f8fae1c042ce8cad2d16327c2799659191e12942b48d5f24572f14359922a9abf59643ec968b0c663c6cc5f95ad0fae3904380859d0be654d4c6383f70686357c1508b9924633fac46f4f1b8c6617cc97a984524e9357e1a18cad05421c5c0978d5e9123634cb2c87d92d160da4c5f86332b5a1f5c72087010b3a17cc44898bd246231f46498b850c5a1b7c99d8c3707f254743e195352e6204e41038bb70d663c6a99dc78926e241f2918c5f30e021f5c72096590fb25a2c1b498bf112262f4c6987890ad2145c63b8b7f094a635a448d8d30f121c042b4968b2cb22244c6a851718ee2aac252933b16fe51ec070843d2461635e22380ef24616356c69968b0e021674add8c92a3f746e447748918e021674b2c968b0ad2634c4488ab1169230da448c7890e0a145c6198c77155612942f8928e8a2f1c143c4862d0dbe13cc8fd889111de145ac69c7d90fae3304b458c9d0e0216746559659191a634684a889d120a46d2c67c43f304563362f8806b0ee9632e3838709195d6326380859d0c6617ccb2c98c79fb6503428494e1318b5404334873d2765630ea0697312b0e5ba2c60c1751c0562fe32f960124e962f671c846d1fa956b62f995ad2d6e49d2c5dd0930c2e112484881a11a1a026487085a30bb25b2c8b880cf0a7600dc0a2834308e2602a062c369317642d46248351018a11b46dd58bb86d20694c5d97bd2032511c50958bba9ca3122b83c5fb032a070a41dc0570c3636bcb83448990761222c5cd39d05c22e72c5bc20f04120df212bc2571d1d62d644a8ded173962ce0a18031028162c69ed84f9314947362f791ccb15f5554a1458ad8bee4f74b7658ab8e761e1243fc1bf10fd62a620192beb14f52bca54813ab14b000c00680dcb147175c2ec86aea23f19941264f119bca0adc6fa447d88fa11fc2af80989a933b546a482c71e21189e313911eb143396475e82b71da939e673c82b71cfd627e866900ab13b17fcb2240098012006c0be9566a2c3073c0c391612fc1626e21d843d172962662bf8e7caaab005400380dc85ef0bdc73c4bcf8ce21df400f835d0e8d2d1e33187832aa92bb65e78bd515da46c45a3469b82be1a6ac4bc009003606020dac1bb0369625615582ad001a0054330866904920d941e45893801e000c0c058918fb232fac47d77f244e623604c9170b11717dcc40588995020f440a792ceb10f46c427b8a02b10b1604241851a9bdb00b46f698851bf937b60168decb10b0adc6e752e7a97e34da833c03119f24b9a69ad0672ae10aee15d8d34adcf0744b73588385564a7cbebc0ad03ed5b9e3c682a5087a5b9c8a3458d8b1a5f5ac40c63b23fa4e64bb54f958c76))) (q (ReplayFast.packedGroup 6 0x34465885a30fb2050407087a4983b23c420c87a7171f0a8cac648b58db2570a3d2cb2d0f4a2e3c2e988b4971f1e34be247a5971e2e3448086310f49279e65c8b2b210a2ad43c68a5707e2279c2248b2d03a244145c549e788e60cf404b89e7087a3342595c5071f9a32c255acb2b183a141c7e68ab5288e05fc3ec95d0956b2ad465a8b4918752cae2838fcd02fe30748b187d91655458e0bf9163183a0d04068876b0fb618d4c5d85a3210a05140a0804b24d6369c35e8095006a0b84a4a93bca4d7338440896ad0a75458e0bf85071f9a307459587d922c52cae55a93671655458e0bf876b0fb642145098da7012e279c667514b83a6441284dc78108965fe41e64fcd82d62cb2302d16708c618143018fcc98f34c5cb9749778b225d4a407c6d924d50bbe82b88bb2e5e17342e5914a82d732541778977101e31e40b54fcda136105a63ccc652db2458c22781950f025b2c312908b250e07f49eb80f9013245c489497cd18f2192445e904b2162055cb1a81c107ea3f328b1ca570c4a42f621190a89f33053c700416b901e0bbc0b5819531065f445f8416b92ee30f43128c65084222447cc816b056a0bbc0d281d10c4a32540859163196e00a63c590bd10ca105c0148418a2c75b5c6518e0f0e121f3c70c4f999f3230f284ec62522c50cbe05d832f2d2d3e662108e0b88a6383a407c97718ca3e645c5416ba152295a014c1d106524f0c153969710e2412c8588029101e05aa34ac42120e11a461fa869507461a44a6849bba09621c450d497785de189484e8e0b032a1134abc87d527ae40d40fe89bb0f020fe4820919b2fee5dfcc28823f26c23f9ca7685e52a7a295c32388bd20962a94b03958f12ee569c8e1560787f256f619e8472ab4f055c75a553d87f206540fe988f285a5a3481649bb937654f2ac7c4f717e954f63ea81d10c4a547a4ddc195089a07f4070903527ae1f54a9e8a57196e18944df89bb0b22192445e88c72096202c8e181571d6a2ee419c812300be01a40e185fd190554f60ca844d03fa038431280f9231b03dc8c6551f987a2fc465b84352761463663c8ca32c32320a705ce0b14ae18948c68b8a9c170bbc84e8e0b2f06112c1fc90410faa0d3c3128b8b196e320c32188bb10ca520e21d95369c171f547058bf1190a295c61e84e31715382e70588f90c4a5c7465b4c859c1623e4a4183ff0c4a03dc1a084730f9e32143c58df51c321c7c3d34e0ba09e382a642cc3f171a60f4c238c848f4b44843d25483971630f465b907318394ece61e8e0b196e2fc4415878b2242469284ecc9505de48ac84e8a5719724a2e31285912376192284ed09d24b632e284ec3f908924274a3d813108e5496e3c68625187a10e482d8777183a46fc1ff933d190542761fc84492126623c84886172e4e033c84e522b997246c45c54baf975e4aa28c6c59124b5393e4329108873f547c1cf47a591e2412c3c587a49c1748ac61e47a5a3861e94ac181d11c9e106a552c1d12ce10bbe1778ab721de231c88c93c318c929e62098311069e08cc1e942ef94f232548c6844b0f0207443128ab721de22ec45e8fcb10ca412c478930f1716068455283f1079a0d3c9d5878b26c61e9cb8e9537083602cc36c82ef060a06843c083f12336112cb658641137e2fc470595c314ae4a2c5dc53ab8faa32da974c43b25af22ec45e8865209623c4132518da31a4aee87788bb210246d465c528b80ca4ca2933d1b5197547fe3c6878b19752e3e8da8b8ea31b18943208abb236a241c85b86150c8d2a9655b9437183929e664a918d187a47fc0e88625153a10d49e1916510ee429452b90b714f23a945528648a31b30f48c68ab721de22ec7e5922b089a6152915d2a91715463655b90ef117642048c68c41a36a3102435c86b2349393e1518e4ea3ff55646324331aa7a426c19851a5886a55c28c6d4051971440622787811fc206547d7808302e64aeca765087832a40d4c03505f81de4ada7e6c625183a328c5dc83e30af24b5c43b4f99839e18947b9c42f2cc1393e82588f103c61e9c059958c89c716442714e0b8f020684a0f9227250e5f34c4e4d5f917a5da269cc4472155341606491a499fb59c430595c6955f14b41754aa58af22a948808aae99c71ddc216950924ce21ba5e6c5912e812f2e05d81dc96a31f5465c4afba3763d8a578c6d92a3e0e72448c3d70842421c88585cd0b963dcc43747ed854a104a219c707065210ca28bc08b2c0d14262fd87c311be00cca8e426583a254dc318920123864d8c8c687ec835f3f3491f412b87fe4572037d6590be618ccb4581af00de1424c61406facb206bc35e87d70e0216742b4968b0fb201bc2388139026e0d0437e812b057609945e18bc5176e145c5d942f38dc21b8c5da42bb9e6e399c1648d4e84cb092c136826f1a01092e6e28277199104ae35e8b9d1f86031666a8e0b04d63732037d6590c6606bc06287010b3a15a43eb968b0fb217cc0378feb27ba04ec09581350dfa092c69b8bcb07e2573209ac2eb026a0b82125c6bd0dfa405415d8b9d1f86393c67e8d0504ca338a095c6330be601bc7f593dd2cb206bc35e968b0fb22254c5c812b05d604d6b5b95bc82571bf482f406f85e659640d786bd11225a2c3ec95cb00de004432f820b041a19b4b0080950dee0e541718afa80df5964b4595cb05e6) (q (ReplayFast.packedGroup 6 0x5d1a82ac61303ed212609c853c866f0cdc07580ed0316059c82a47a3a2721e8a215c42b031e20c23ffc513177d1fa62898b428fcf03a421097cf113622848909119109254dc22f83a906291de6074948a895b16b46fc42a9a33a5b8a0c8d7950d29030e0b3815d08424114194878b03a218ac34a8a9d2cbe21bc43b85b30e961d3c432841905520a9c06187ff0fce1fa40c88779095a20328c7c4290d2a5b247a3518d82c217ac8add15b21b221cc34a4fb381f23eca8bbc6b30e6942cec0490b0a0d715d4c6646b58bce55343234337884a073c0f0912d26be20748258fcb10e241ac231846503160cdc35a4fcd8e12545a7cecf9d10f13d1e19486df216532e6478888f0dbe554c2da964e996f4c0c07e801e996354dca7a91c2994710b49ff4a578bf6113c84897f72f023eec7f394ec8cab19542878c6519620ca47a38a5719722f9e383843117cd320e279862f03a246d43c691fe94af17ec63287d3196e3f3452b8b4b1436325443795d3210a22646518c83227f1c2484dc0e92f9d3f363c5863103a2523c6868c950c1a328a7a3cc6517163d1c2198cb89e8f0ca47a3915114ad3d1ea478c950fa632dc65dd775277132c665886250a1e31947e685852a9a192265ac635190e194261ec1cf084a5a5a55bd5350bae58d41fd80890332422cb46816d22e255f400f83bf00bb03d402e4a9d83a248724dec1d103c519564de8c670caa1f4ca3c8cb8937b2adc6338cb11373553487748e386565e323abc5751c5d1b763c980f90e1e1c340ff86eb2c66463a32aca9d18ce32dc55b89bd137230f41dac18907be18c40e8878b0842442cb4a886f10e2215c43288f12a6e106490087a706a61b0c36e875711c619543bc8239076932ce3188cfc994b1c242be80e90e66152c09086d923ad321639988d711b2226447891770a952a7628796a90a1e59d454e4c69865253fa633c50f18c9318eb0192730cfd2a76642850f153a32dc9dc942f11f5317631780bd1376078a54ec1d118ce318c63493b911de23e47e58899104a468c52b8a9d16da06842278d0d03fa4c4462e4a9da61e2a72642c50f192a32146328cb119722e2c31a87810342113c6438ca51966108c7904cb394ae163c2be8c83194617e48ef4ca59a1a3eec6518c83084615d470e4c87889e06843c0859f2fee07f47f3864f0bc532162878c65156e10940c383292fdd143e2878b2c990313fc36b4c418efa0f3261fc5fd183f022cb1c4bbb8436570c5c6d41505c52e260cb81c896a31b8c5fa49c18c821f6a421c1732e4d1cbeb2689008e57055c89f450f8e5632542878a570e5e210c3ec928b1961210e3ea87d9017a07443178cb5287e4272397c72b192a143c3978a569083555c0f2472f969632da287c50f10861f6439788410e5632544e0858524b61ee4bc18449244e4aec38b85a7087a3d1a4e0c7d91961210e397850f10821cac64a88430f7231044e189c1187e499c82d8907183e42dc09585e50bf65074659472f96a21cba597c65b0d711cbe420850f032a1cac64a8b2f0bf64edc3eb8d0d0a32321c65d92bb194a2eec2c0872e965f143c42088430e5632546588b2f089a32e2597c1950c5e07f407080f9231a0744317951e908706541fc8449244e623c9eb977f01325c9ca77817321361f6a420c8430fb221043dc8b2f24562e22597c84310821f648d88cb0908721043958c950c5e1e344218b8d0dbe47ec3d348438e5632544218cb6912f086c8fc48438f1a18bc83086df26e1210665c87d5165d0b2e06086e3054a0c7c16588411086219444b92db23492cbe3958c8114ae32545a58b2e990332e43eb81d10a1e1cac64a8b8b190232c464293b2990318bcbc1844b208232041a792f10c9222f447893b9196d4bc6659878b08764bc49dc53b781ee5be2820c3f9208132062c2858119014eae2c29442a74b3f2c22393baa5771c1c9e041af81ca06bc9db4e4d88824be2287c50f0fb239328ffc88d120131068d093b920ba3102726ccb70a1e47fc39595bb19292cc63c69824965f60d45c64abb817a393255cc8f120965a1c30593a48a1f32c428786150e56325455c8b2f283a22ec84087d5236a2cc255cccb10a1e18543958c9525762ae4a0e88bb21021f548da8abaa57732c428793ab2575511e1a08b2aa7230744b43450f965a32c43958ab70f16074464a862d21de22f482588f126c61e9c287888ca62f4e44466531181c2556a935c2a5063e3aba7efc8270e925eba5f8c39d05ce055cb5c4b2b88920fc423948f7a8d200b23d4d5c711ee1ea2092d51d0f86055c02f81dd1fbe0492284c3f908925dfc284472b965647fc3958b2b165a2fc43c687d9236a240447895c7196d47fe3eb8cb8a2c730ec707504583a218c49d84c3b88de37d24f3c78d2faa46d2395c72b165618d4a4785fb0fb21f5c3288a5723fe42142ca89e69773129455ac32b2089279e65c8ca301d210f455a47a5865637d2395c72b0fae2caa395ccb90f4a141c7e68cb1210a1cac1ea8da7156e30f46418bb9031246cc2f8806b26211cae3d2872b13cd2ad664197fd19451cae55b85071f9a1e946588ab501a20d0468685a308e6050480287071bfe38bc395872d1c6a38cc7de900105f12ad652b832b236a240c42d8c3d119a25ac6fa49e7971644dc61e47a599722ad41f889e70682141c7e684730892) (ReplayFast.packedGroup 6 0x108c208c78b1e8d030e061818d044210441949777172e281c34a8871209655cc5bf809b0bf6574c0828b8501d2358a208c09b0bf6523c44b862b0b620ca4bbb8b9716fe2d042148695046a3d1c8c786df07ba21bc438860b02ae32e48a794c310ae14443a483af1c220d3c95a83a0862317a47d240c38186026c0c68423032a18ac194846510e2412c2fd845b2162055c0e28401069637d2102c4a501d21dba061c09b031a08842fd8d0d112e026ca47810b08460ca4232886f10e2211442b80c3195632745e181d10e125824c3483dd062210441d740c38846119443888f1209621bc432862b03a21e2c85893b9040a26c406148978802225a496c82b2096448465843ef8de6525a110c22117b2311c21190448443063404d862b04410c8637186e11939088621185fb0442065461e8e0f0f9e1f3470c8e8306063762110c32104425ddc5a68b97140e1a5450788708643523c19081cf207a411c215815707aa4afc7a74321969a2e5c5bf8695157221c218dc48316ed06361b4831b07de18ac2d88c43296e2d942f388bb117a10bc7e5904b25d64224190818c87df0c6c31583ef0bce191c46391190d290fbeb068b90831b026c0d2862b039e4b647b792ff03de078c0ae8167132226341f7818d21e90c6e18d881f8846179c31585b786524baa18dcc4308520c6c4968cbd0f26272c4e3809b032a18ac19481d1153a207c059886f10e221d4422889920963e9c40488dd2162055c4978a592346325c31e86f50f6e1d243b0875d19764c2427c97110a82322424085b69977296465380e90e123294bcd85ad2e322ef2497c195125e47046fa8bbd19125d0c071431b925a026c65d84230bce18ac32388bd2096026c22d92eb211208841ea831b2162055c95f96c686370c6c5fa4cbb832a2fcc1528c3db1063792497c62b0802022410d833f2a625f0c150829902ae3224800813b016603440f28cc5192d24b63cf9650909b100410d8df084430c9c18d8a1e81e31dac594409bb03e026c54881d101e24ecc41388fb0fa63bc4560409bb03e03c4675981f013629ec110892d125e0e9419bc4230c560ca48228cbb2fde30f4b16955f066d026ec0f822101e21f4c560878b0342113c315842306d20744496892f0f020e941949045103e5a5cb2f8f4710de21c4059874b15562114432904b11e2321c31a953721621e9c1a7815d02ce1b641e683d306aa479c1f98233109a2ac4542809b2f2542968428b7ea0bf05846c64f9d80ce163c6694df1884637c26d8c1a1089e1e049b8838707a51f9e2d8879f0ea636c2110d81f01e233ac3c58329152e1084496892f01e218ac40f8f4703222a744388aab018602cc47886350f4e1b643f3822115611f9e31a8329103e21d446e880910de22643848ca50fce167c5534ceb8fa62b02659c57520bd283e82588f119650a1631a82218b2a479a078c0f10b6218543159311062e088455e8a7b039e10bc14243938652073c142d0a5103d0886bfa862b17223e7432340f188b616c48c68393050a4f04b3981a1089e1e04b6580f1068a0884112846981f26232142c39308b60a141a593c1050a0e4c18b845b231a499c0d0844f0f025b2c22e83d525e239bc07c83d301320e1c8b88ceb090218ac6b384691f4e21dc7fd90b71ed22af222ec44f30a50a169e0839308b6463493381a1089e1e04b6582850b620fcc9b883cd1fc25274354835906ae4bc422e90351ef2040c9ff855509d211ec8bd8cb688bb116c8c6926725e2525422783f307260cfc09492872122073430c845b0fc218ac2d8845d2eaa055c9a58d6688bb34fc3db8bf3151a1d244a3439388b6463493381a1089e1e042d88a0f278211741108e6f07a60e149b84221a4ce068422787811ef607fc309861903ae1f846a28221070a0e4c1e987b70d521b1434794a0844335140d0844f0f024dc41e686a91f8e09243db800300261b14347824281e30684b65822107e60f347f0835727da03c407c8099003d4fb60d096cb03fe3ebc30b922b81325fec86485fe941f116c8c692670342113c3c082850b6250249f6928703fa14bc3f093ff2456283c17086f509425e1401893cb09d1283e22d8a0f1be94fb6a04845b231a499c0d0844f0f025b2c2d892f101e2525407c80f51cde02641e99371081a0d5c915801f27da4ffca869628a87f2254c5c52f1a5e24632a0ac44f03f950268c6844f250e073422e980927654ffe2ff9648a7db5524170518daa9a46329e0cd67209607449d9c62b106a07840b08a90a6ab2244548428588b64c4418b828524ce4d52142d311062e116c9aa844f03420a1435e834b25b603e49f690c8850b0a541429370a6ab108c9aa53718f02113ca745355acee4632988c3291be911761f9845ca5fb363470885b51c354bc622781a103f9499e3c0844f24cd4b6e34e9409119d4aee0fa86c6a4cf5ffc3e8518d8b6218543158647157a4634621525b833e5442915cded05c62fcc45b8a8ca43b37546fd8263199514be38c94952fad148e291852f0c3547fe007819325f940c68188d36a0db41b4a3b439f8db20e7a02dc19500b60f426f8c81f10de21c4432904b196323c46584837875237c2275c83709d5321636c8c8480b7016c92591fba05e3fb202dc6a90492016ca7651f981d215f418a81230e6a08cc02f9616a3af055c9aa519d82ae)))) (q (q (ReplayFast.packedGroup 6 0x1954194819125d6055c2f285c28053108c312809b1dbe2b04208802885cb116c55e81d10652108c53c86dd18420f940af845f1962220c490886f197a310c301862f10ca06843c0844f2aca106420b8c9717e60a8c1a780d10dea0f341e9840d050209ec1724a79a8f232fa36ecc3d1886116c9338703089e1e040d084230652271c4e5809b0caa4f0c4378875108a219446e8a79054a2fcc3f087c70ec6351436e91412e46329c36c9525192d30f62118329157a0f7c22f8871209621bc43290530136195422d87630c760e946fa8c3d067e102c7034c3d97e64694152917302ae170c2ed8c3ca0ab057c7a75053938a27241da8cbc8b534c0c2d45047867e5b7a81ec43120e140de08280e51ac540063a490369abf1b5cbad860f21f6170a65dc625197507b696c81ed209617346af4fe5b0024f0a216c777085a0f7c83c4fa582123dea7c0c3031c31393e04b8cce91070f5c2108883124221bc3018e4e9e9f1084b4a96c92a113c4e2f792ea936f108c4db4ceba05a1b3254ec327153915b62b68ceb27913a0e05e851d2cd5109e21393fd304537c621694729b33184c0e696cc8187057c0614d61ad6e3f92675d2b10c9132ee2c28649117a0cc6825888f11e232ea014c42303a20cc40144cbbaaa61d2436f8cbb0f4d33162b790649977593c8b984811f0132e63c5955c996b40ccc1b90c48ddb1bb4a1c4cb18c6242ca1dac09b0769317604c820b244a5912622c6c70df12f2e82a86509573305c2ca8c0e956f4d3c6234a0fa102488a361cbe90d86467cafd45838b0646b2451c705114526f60bf8d8c900f0fd422947758e0e38ca1f1c1570a150e4e2008089255d026ea3c809b0eea2e64507809b0eea2e640e78393184e20d482588711e263124bfa8ac3137a3db41f18bc48727026c3ba8b99141e26f404d877517325fd456185fb039e18aca478c9f100e3124a4c90510116055c1c98c8e900f026c315903d208e055c1ea83dd257e2f123bac09b13aa275c4de862b0eea05a44038ab714be42c4825887130512ade403877502d226f404d862b1a1a523c6568c9f03a242c46b0881d191e4b547dd878b0c6e3302403c09b303e2b0a3bac9bd0136201c56185fb032a2adc52f81d1184e27544eb862b305221c4439904b239e42c48d18157193e5c1c0e286352ba6421402f84010ca232b46478bc50ad217a43ba480781362adc4038a5e956f026c0e88c2713aa275c4de862b1a1a32b4c0f8ac30bf6523c8ae8c9f07aa0fd42798c49221621bc438886d20961e2c8b98cc102ae18dcb838f890ca128c65188c9e8edf1dbc1cd4a318906323a507d15114bd26f604d97dc9377055c4d849b7817a5a5a4d8c0892c7926461648d22931b311411a8bc09243472c858491d9452416c51848878eee460a43cc0d12505213e0199356909b065c03981c8903f18f48614807937621e2400c63510011fc62c485e900d21acc241944f100e133a3b7d18107311d2e2f1902f28310fa61f4806522de58aa361cbcb17d1133644384cc8d6b500c7b4461da91a16eeb0489008b6f168cb3345118416082414c450b865210c405b96c908c90e4e829937a828f4de42dd40c387ae524a05bc7070862537a04dc147016e0e4c51580c30136142caaf8b5a8a1717ec3e98c251696303cae98cb517fa108470787cf2e3638621c9c0b703a2030c04d862b291e303c3e98c250f164ee4c1c88ef11f2305c43688250b3a26f42858e1286ab12bca79433782d218ac8e48f68865f10bc1c940c38186051e0b4862b2165030e05b881f184102de05b87d3066e454405b809b0bf60cdc31580c3065207441fa85b70f0206641d28369172e108c4aa89590f16597c19784651be21d3c3a58b4d10de21c410d8865209623c4a9b841921621e9c1a7814706aa1b0c0ab83cf109e071c3f8869929550cde19b809b01860fd405b85b70bf606643158329038a055c28884252f2a1192288cb970a222dfa2dbc5fb29ee06643c09541089e53ba19bc09b016e523c52e8921123a026c06180b7074a069467b8337140d05763599384816f057405b85b703a2317464b415d816e05742dbc61d1ed1057604d80c303320fd43c095412ca21e4c05b845b0c5616c44e58d672096454455289bd17222fcc059844f26e2499c37a91530d524aac98e8fc70da20ba205bc62b016e1ad452c40b78ede2134212862b016e179c2db40b78ede213421281cf0136030c1fa8199034a18ac4e489c5192e359c82593c3065242c44de8873217620c40ab815d02ce02dc8e780ed0b9a17444db87e319121fdc2418581112f1324036c4cb0d6601b2426c09b018606341fa81990c5616c45bf8b910bce191c0e888bd209642c4b438157169a26dc5bb8d9909061d24aee83a3256a1af435f8f2a8edf59443c9809b018618f40c68ddd033235141fa87812a8218ac3b781cf084a359c82589bd0166598431e83292cd242ec65380e10b2e479cb9a97248edf026c061818d0c561ad45c8418d83320fd43c09541089e4dc40fe985101f2026455b40c3831a1f4c06145b38b2a167c6558cb3191908862fd88968187088404d818d0bf618ac0618c470ede28cc193915116ca108c23281d12cbe213443888732d2e2e9c82591cf017a42c461981570b6a16cc31a90852e0e1944618805f0ad224be35984ce8edf311ca478c330a23) (q (ReplayFast.packedGroup 6 0x10a41ef980108c5056e01486332d164d4c7dd87010ad2056c34a886f10e222641f28c9d1956323438492c882b700a42f981a9188e30cc61b83290e120cc202dc029076a1e448d3815b291e13fc1f1805a8f2300a40d483b50f221f943e98f6f106624249c681cf13ca46cc1ef8ac28f232d9453d83df221621bc84091b30f210ed60d483b507c6583451943e38052583c0e781a92c1a59a461b43b5876a00a45038b970846523c1f18b7e876b0ed43f2938d18d11f960d48a9726e631a21dac1a912aa25645b28b97076a29ea0adc1a902b5016e8d380290c6606a45038b652c1e3eec5c287d316ee37c402d44ff835213fc5bf46c3b08a1ae22d9c17904b508de0ab96c28353026c32a81a9005208dc2d9968b07d2297419481a10c6617cc21193c310de21d444c9081101223748da8cc1190e1e042278cf7194a3ee45608cab2afe12dc646858f00ce491c68745b383520fa45cb81cf046e00a43618a5d25ee20bc44e85b30e011b0e0e781a90d8600a21f4cd6707cb5e9401443318dbe18c4399833111b108de01481a9046e3f9464e4237805206a41f481a1046e18cc31783e519821e041948fb90fca29740e889b68fcb113c0d08fbb2fee3f9c0fe43e9805206a41f48b97193a073c21792f914ba1b0eb34960f19550fa601483e516fe073c8a89669149a583c64943e58052108c1f1c3290c623d1c232860b10e2412c47881e12d82554a11bc7b92cde06a604d865528f20f8c014879f0fa62b0c11b8c9f2d16297c1f28c270ec65b0c0ab81d108464f0c36183e910de06a4b918bc510ca0f543c3968529c50f9601483e502be58ac0d4c87110e6412c86c81dd035202cc0338c8f0b3e465211bc62f28f200a43e983e315861f9461382372d851f961f2815f0652108c31789208a171c5c70c44338dd6474c8a043e3805210cc1f1948f0a150f8e8d3843300520f8c31b845b1062142e285843300520f8c3fc87e4886700a41f187f929c212042f9880f291e40cc219832908621194437887310ea42048e788dd22a22ddc38392070b1e1cd42e585cf0d7e5c34265480f80520f8c3fc91a70c6e116c194880f106210ce2198a06906317cc7b68fbb272a45f2407c43108ca21c48258433016e2fbc5bf47f98be618dc22d97070ca244d41948df507f65a4a285c7d314bd0f8e1f1850b00521fe43e98b9914be073cb34960f19591fe61f1850b00521f963e9915117311e463e98b988a1700a42f986370fa61944014832902de055c2f9850b0b2a167c2d1809907c6297c4ea8cad191e60a40748709247a21ba285c7910a16297c4ea8c9f13ae18bc211951307aa24823c8c32717ce327c0e880bd0c5e108cb4b478f8e16426a39cc5ed18611b768b88739131e0d444c2467d8f065bf233cc6730ebe1254101455b8af61c2c6c444ff981e3d6c619445f9bea4fac6b1442585da37621ddd437184d0e0617a8dd8865f2b048c58b9685cb2e142528b76854f182445c41658832203c3d3402988b600a43ef415b9466281c7ad8a2a80b72e646248f5b184d00a604d8655005217dc0d2845b02b606643c094f729da016c22f965102ca189419786250846026c32a93c3065221dc97590b70bda19245bb85792afe2e120b2c63b03a2128c4e489c5138e30845c89151084a4f0c194966914b221bc4388873217620c465388652096473c07080ed01d617340c591df096a3224153815702ca4b942e185c10fca1d6c24087f9261219cc27f85630ad2225a153c1e122e618bcab28c972dae2fca02dc5f729da53dc3c0819924ce113c35396cb00b61f8431d82a719d61c542ae84b71ef63ebc7e981750b850a9e0cc823987760f3202dc7810332113cb6585f729da53dc0bb83f5038e016c0478fe72201056e014809b0caa056c2ad82e50db9056e211809b0caa00a42fb845b2ca2469c31d815b0c4a42a411c82a71456224451942a7832a3daa11cc625046f055c859415b884627244e28c2118863bec1eb95091e9e5a540ad8165065221bc438887502ae1e3c3c8885710ca214446e85c3075e104c3a48239046e0c0c1538381241219f433c87308dbb2e44b068c428ab7156c31288830dba26e41978b64937318947ad83d722ce442c1948429140e21dc97590b70bda19245bb858516f62dfa441c62516b626145fe8f6f12ee3f2c51588bb0c923a942c28c0916f6303a36ec9571eb6263a2adcc2117223d6c621445f81361954014845b234e1f82172c09b0caa18948d3832f0c4a17dc4ab8b9716ca32ec214832922ca2dfc9758a0716f606462f68b768237423c56140298052046c4dc8625065e29ea08dc02903a22af45c88329030e045621288308053116c3ef802905ca064455e8a591842046c82a8423081a0452172c02905ca189422f90bd13d1117e4dc82e580520ca455e8a5903a2286c21188712096468c64b82e5188610362278e0e85cb026c32a818920a649fc3b190c5191100a6bee802905ca0646312809b0caa10340c881a10f0226e4194842327864bac43b85ed216e2a9c324957f082315e4558440daab24d52014c45b0fbe594401482e508b61034933844f03421e4c04d86550ec618ec31289b90652108c9e192eb10e217942f6904b1b325dac55381ff0916156a206c62503232a5c21183291e2500a61b482e5021600a404d86550ec618ec21186250136) (ReplayFast.packedGroup 6 0x143cb7f85eb028e2e6202dc05b184a016c10288150a1e05840d289bc902b4214037863114563a0c60747bb80de18cc80c8f8711d2457c1dac10303350816102844900b606941da850f02fe05846c7843d184d0ed684981cd08924f5c84881a100b606947c387491fa617cc3188c271b1223e441281e102ae5fc43be83cd07a60fdc3a5420580b6309c0d28205054f143c0bf905e840b1e24318806f0e0230245fe8a2b0f763a0c55c405b834a016c15385f9040a0684224909303fa42440e680e12a5619442b48cc1076a143c41a8cab030a20721dac449212254ac7dd81a1206a07f408183b520121df4bf842a782be0694102844919820a9c40a806f14b90a9e66082050892057c0d282a7102b05fc21e8d8e854f042c6608205089206840fe815f034a1c04be58c8d00ce1c1c4c54205998203c682d8c4680b7016c078878b054d03c684280f10f1231b4287806f040a29348d08a32840b416c10240f18c6203c4409ce83193d03c60d285f10a1e05fc07845f180de297a02dc5f10f12016c153cc6d0a1e18cc31881a50892424c9eb81cd1f0e3f7c45c405b8f1231b4287806f0be6016c82d8a3280b7416c61882a700b608122f8c15f034a323c2f895150a1e01bc52f85d380ce174a3ddc5f1141d0a9e25282a68ba7333c93b8d8c854f163c0af87050f76174c87c8813102a226482582a70a8d1eee3c4928d0f7618248f58900941f1c14252928e9317364c93b8cd886df17aca8a41ad805231bc0af912d23865e8c21e88212102488c9af90d90ba6172c1b781ac8f1f0c94bd0472b941e1cac3c7898b1722382c1fc8bf3139b1124239833d3015129e9bd84a69317283c3958df08f1f283c55e872b93161f640148b710fb217ec31b80290ca2273439586550c56300c0e891b50f1e05a44808c6120963434ae981e5147e02f462d472b939a17ec31b8651032a1f64014956103a246d4480904b0f1e31846868c2d2ba628fc62d95cb0c5e1caa3c7d1b5120a22740148c8318b6523c2cf8a3f0f1e314a789c43d1c4127363ec8cf893171f6467b49838bee0664bf585c30efa1cfc1e648419316273482d89828a3b162428e88409de31d4c66045bb8b7646ca76fc7531b1318c481f4a0f9b12283c3ed4e9f8bee5414bdf4a0f9d3e283c5c9874d16b52e4e0148c02941f1f743a68b99172e10f4507850f00de46d448088f127722e4c5bf474d87f2066422485091cbe1d32507d3431de2172c50788ee9d3f2a4467b8a7b2126184c0ea8ac3158218c48da890111e240fc77887491f0e143a6c4cd891c17382c6214e3fa36a60b44804e0b997e416c6104df1805231aa6c4c7dd035235fc6c48c4717fa17ec31891b512022414478889d207e4ee4bd38c3300de4214ae98a3318621e3c61b4d899afe416c612843d0c621e243f78901120a23c444e87a70bf61b7c607948f210a574c5158c090f1e305a6bfcc4905a3309c66086311afe143c3a981d105a135fe3c5843522122194bd141a983522a5a5c9c5fb2ba6281c0828b850e2e1c1c5c94d6788da11bc76a4d1b8dbe316a687cb4b18b533e60148c7099ef00a454f4ce38f064532661c8ff2afd32ee1fd913499631ed430d4ca7813203e47564ca582da0d5c9084c958e925c8a649ce6f010a3eba634c0db0c72394a62ed1c102de403261ed30705d52fbe27f8e9897cf18f437a874928765ca255ad8450d7524860028920953b573474c4a79a18e3f6a50dc7892b8d27962408f94937318ac3178c94936f5bd44004959a40e435c81e4807900e47ca4aac70923f11e8e37087a309d9248627e92c491b3017c198489786525cb2012c255004922462be8ab4910711f49f7487594ae33da33bc63d267d121e33b848690e71e048cd465386da194a2b8c5711d3d210e22590408a2b0ffc421422f871608ba015c515005521c60938cf8906318ac7fd480f872660123a6c01d284911de23b874c8ff30f5c9a644a788f2129a3f2c50720711f062d892d08f2317f4be346dd87fa4a6a34ac5eb2d39076e2b581da8ca7097c32944ff84163d9a108c05f042113b63188e3e88cb3a2c6bf830d1e09118e84295d32c89044668d96f70222330a216c6330be60bac17180a30f4110a61fd834a884f403427643e981ce58521f2cf5f0f410f8e3c19292876b23a47d294dd02050cc60cc9762813747f4c184029813600a432a41a99522416c56140298352116c21180291c1508de295950080b7574c61b4029846e016c0d4802907d2311c64e862f017a2a72102c6311d0630ca014c05b005217cc2118701210a574c2b4832908ca21bc43888992f4a32341028caa82b71d94b2a40c38c361484a80405b80b60cc452f81a91466056c06189e9234e338c51540c380b60cc452f81a91466056c01480c314565b0c0ab842c8663056c11bc7d30051016e0ad805b005218cc2f981a908b65a2c9a98fbb0fa608dc0ca91a71ed6055c1988f4f184e305c6048df1181d08de0ad802900b61f4cb45863326a63eec0d48331084208dc3c687c115562ac4a398aa6846f00a45618c8f20aa17c4613823722b50cc66198c371862109c624415b80b6056c19883e914b90cc60148633032a558472f85f30352116ca4793531f76422c90d87dd02ee05bcc5f801f08461b7407a8d630f9e1f3470c8c5d2d01056e02d815b14ba00a40d48a3313d2))) (q (ReplayFast.packedGroup 6 0x142c40a8a0917021b8c40948158dc2281c409c0bb1aa1142e15a8d371a7e11bca34449b8a16309428585fb2ba61c042b4806f09361ea63d48a0289371e24ae388ef0bf6574c380856900de0654952849b144d142e2858b971cbe1eee28480f08a1701bc38085690bf6574c2858a070f531e243d487051709142e3c495c711de17ecae987010ad2397c03781950a124a9424d905b145d126e38085690a1506a60d4849a8df70ad437e8169083a36fc2b8c6e10dc62ab224dc813152110763a98ac0835301bc20e82b50dfa036c53d82b5013606a469f844903424a7c0fe441d80de27a405d82b5013617cc037863314f64214ae987bb25e656bc97a92430e2238c4691981b27ba137a1b7c10f00b60dbc3ee86370052205437d89b90caa33dc2fd841d1f76300c6298c5b0ca205a437185811f0a16742798c60883b00a4601849b039e00a40b481e5103a208c404889311ba28fc62d83330dc662142b8841d0b12513c629961d18c11bee31b80290df6583c7dd8c5b18a63184371862f0182160427988ed212920563ee8029102a33dc31b85fb0052574c3288569147e039c6304815a91e2a7a3f2c1cf223a205440e86032ce11e8e0a794288ba71bf469b450b8f121c1c3d4436f80b6043c67b836f0bf6174c31b865100521bec2ce94c90a151bee15a802901b6126c37d8a3e893700a424d436f86de0ad4014948f16e206543d1987f20ce50a4b8347a3a91e17ecae98029147e02ec5108c608df70ccc69045d386de00a4b31876b1c35126e05d80c114710dbe15a80290c66026c1b7948f2c1e2dc40ca908b2ac2532438b80dd310639ac6a982bd1d910dbe1b782b501b617ec04d8633069234dc9ce96b71fad0dbe2fd82b50052574c51f83330692532438b8ee885a31b1c37d41ef8be618dcc3f8c690f563e1a087c05b021e07bc65f4197819223ac0c981971a0908de31d82b51a46386c3d58e5283df33e45618c270fb207bc3b5850f039e05a4778823705a24b0c660882711f6562a168ca5f291e327a11bc2b5021602ec6ca8d3130fe50a20f7c06f0fb207bc52f87010ad20ad411b80e7195e165465086fd0dc61f92073c1cf01ce4af440188052e0a412c3009670846f01bc15a823701b61bf43708d2c846f1c0437087a31c2e1d2411b41ef80de02ec52f410f821e308c54a8b5f005230144c4850917fe1f64168410f80b632fc67c810f0a1e1f643b58cc10fb23bc415a81690dc2584479f88f90dfa22ac84296e3191d043e67c8ac317321f6472f85090fb235fa02dc49b03de016c087836f1842174c3ec8c248ba718c469c815702c2143c80c87491b124e9447741ef80b6043c0f7836f984e016c087849b197e0dbc3ec8cc086df073c1b788b90a1e20747e5923f00de039452f449b80b6043c67c8029180607be0af844721564eec3018833121241d20f0c02918dd043e0f0810f17e507769be8e06821f21040f0805b021e143c610849b197d043e42081e100b62af408783f91c15043e55e8c211c1617dc65f85d3021e228c52c410f887e1e340e7905717f2381c40e836d03ba468c0598c970dea603419e8df505ce043c151969903dd174e65f8cbd087e174a4c5ca813042092248ec6b321a5228ea9a980c8937073c24d484183c237c22e9c8d520ae2fe447783751b11078602d81e10fb2174a40ac44520fd174e67c8637005233dc2fd872b1806174c31b8029102a28fc62d8fbb2c1e314c6309095222e633a395c1cf26ed174e32a8169102a194451f8c5b1f76167462988a318c1126e82b91e483c3016c3ee849b0e56016c420850f0ba654740ab81e111aa236e2fd87c300be54740ab8a5d291e4edc7b68835993a32340ae8bc283c354740ab850f0c5607822e9c50f0ba61dac2878e1b184a073c41a93c5223a20722e9c1cf0ba6236c5fe484180b601bc4208a5d0bf62adc3e1805f0e0215a498f484180b601bc2fd898b0f86017c42087890c621c042b48633039e46d421d89011206241c47891cf209e36243d393b90e922474526820303e6421424085cd0ba2132c5234841931654740ab863103c3073c42081e093171c0403797150f1218c40e78a33031e111487e8901120e23c482787a703e6247636f80ef149a1654528472b95221cac3ee48138a1e1dac0bf8b2915811cae56081cf0be21cac28745f18ba62b0224dcc270fba2b0c40985f10ed6143c7788cc114be523c9db850f1652126c5188f2c9027016c48e8cc10c62204a48ec5fb2ba6042c0f4903690833e4440e48158052523c51f472ba0ae5e8a2e9c753106a44e46c4405b80b6174c3ec8c2100b6174c3ec8b910e56016c2e987d917e621040af89cd07ee112423893d7102a112452c92270e2e24743838f12923b1c5c5e08ca9064a46aa420d465197e21040af81a51c0e1024236847127ae205448e8ca7087a1c1c8b88f25019a01fcaff8716902b06946c68df502f600e401997b11a45174e5c9872b00b637c40148b71034a174c0bf93668ba700a40af8cf9102a28fc2e98c2d00521e34630898b0b3e60ec62d45d3805228fc0d285d318a5262e63087050afa2f8240ac0291a1a5a2c6308c8318b51bde224980a840b02cc5c741478dee53e202dc72b0fba1f6c02d8b5b00b62e5c0af805b0c62051c318805b00de281c1028e83214908160378a0702be06942e98b76828f) (q (ReplayFast.packedGroup 6 0x3afc73082bf1e452e0612382450cae000c1164b6b848a091c00694c696bf35bc15f8d7696a31a7480b4b29801a001404a48db815e236a17bc2b505590bc691281fe85db0bc46bb82ed1ae50bc617882f696470a6c354959e854f0a9c1504b138e7a1b4a55cc51315d12ade01d80430a812ab62d68538952b2a5468582711e1d2a5613a82731a012a061628f3694eb371c1628e1694a30a54c38834a859f0b3c99b412f809604ba527c13705ba036a517c591145d290634782db1ced04be097809294631b2c1704a2f8b0a162c520468d8d1a4a52513c3ab0475288636a8567096e57da451c4231145283e195832913e9273663a8c7b0b0232424dec7070e1232a24dcc9b914ea01a453749b980ca61724c8c99101ca03bc51d4991940a03a45b5498981ca03bc4fc411583a6045218dcb7f06362e2a476d13716151b2e36586d511b7037c15948a3887a2c4a449c62d2e9121064208be90dc62c8a420c6e12619208e36a8ff88fcb1f945a88c988fcb1b8436f8be28dcf196c33486f88da71b4c3ce451d8052316c629918918c105960e88631236610e4480904b224223c40b281e48a1b18c436f80bd0a390cce0b081d10c624ee447788f910da209445581e50a1a20c2168c02918c908de8d984390e5d026e2fd809a81cf53842f986330dcd026e0ca81c480b7016c0878c2100521f64601405b80b6039c087809b05a208dc19981a502fe18ec15a87e50f5a1ec4411989f007214a4bc5861a904708dc02d82b50136039c08782d106661f94aef81a511d206b23f2c10f01ce06940bf863b11d2016c15a81ef219a00e4bc587e52a9e20560168e168fcb0ad46f697132f5a5f7a199c02918d60ad423883432daa0ccc37b87bb8f62438a199c2b5068611c40d296ef22be04a48668ead1f323412168c1a5056a18dc3ec936702fe23a4168833303de5a2c8664333834a05fc19985f1826e1c02199c1a502fe00a419985f11aa21b8c62d45f1834a05fc19980290182316a199c5a323b5096e1618dc683df0ad49c18d372f5a5d3204dc05b056a039c087809b26ce069447492690f76348a04dc15f034a00a43ec809b02fe17c46d08333147d026e0af81a5056a026c0f7825b05a217c469b46f79c2e26446e342d18be618dc3d687b12d6e54047c3814d0a660b422f8c7d906930ad41a4425ba0321ec412d450b80624ab2153c0312541043e073805b021e1f6a11bd36701cd06b60d9939c821f069408781ad00de0a9a0d6c10f034a0a9c15a81a5035a23a4934809b0be618cc15a8dc71a460b24c0b8e170d965adc37c41ad856a026c2f9863320324074ad7873d2486394c0d4c2ad1a7d043e0148c03034a057c4de81a5056a18cc2f9809b035a01bc08786fd01b634dc23881a9034a057c15a809b0dfa01bc06d825b11d217c469f410f834a057c0d6806f056a026c380810f11d249a428582b5013617cc319950127e608da285c1a5056a23a493495af248651fc4658d3e86df14f429d8617188906b60d68cf884b7366c6db82c91a3908de74b852b08e234da087c5f329c214ac6cd8db704b60b1416482bf1b42347426f8d9e81e35adc62240e781ce308411b80f106de039c087805b056a142c1fc97830dee54d4c548089068617dc0ab87a90a1e395c960989b0c560aac11f87e52bbe4e0c05981d10f1a34d23f2c2a12c1637b237bc0f106de142c1fc80e700b60ad437b989b177a084c18c87e5102761dc114803f03811f961bc846f1c951ea622484728be356bc157423781ce30843d485f101e2043c40987e50a1e18ec11b47e5839e18ac0b4987d03c908de02d836f056a13b41b785f700b603c42f887e510260fe411b874921c5204e07387bb00b51f963d480e7021e016c52c87e518851eee05d8a588f5303c41b7850b01ce043c5c8819907f211249eb8a8130421ea42878c210c5605a471f47a987f211240cc874d8bee5db22f8c0e70fb5142e0738e0a89db17dc8fe939904050dbe0738abc824b111c928890a81e337c4073c10f00b60dbc3ec80f10a16073c0738125184a1e24b558c0e824b039ca478c250f12571c47c882509da28aa073c1cf01ce049428789b902d217c408593b70e9a327446d8c8d0182311c2c0848326f611143bb95e68e9b05a4b08934311f217a441292c318ed17c6287876b056a036c37e85f114ba204c37dc6e3193917c615a80db0dc21d4cc098d5a824b039c15a806f01b61bf409285f1149e03043718d508be3073c31886e126761e24ae388f9104a28cca8e815725862932092c0bb1a45039ea4785f114ba17ec31a86510ad2574c05d87e50666039c0928c388be3523c0e786310f121b84ae3933b11f220942768a33230a5472285ca910a1617c4287817f0ed61bea2f8c50b056a01bc06d86fd0ae2204c4f4450b839e142c2f8850e8a1717cc03786350ca2574c2b489e901ce2ac20d4d3f31d2d03c63ec81a901e22d6c3a68bfd09371ddcb7340f18a16126c3d482b50dfa143c0b4876b01e25bfc5c080c10dc636fcc578d5a81e31d3407847a9856a1bf428787530dc21dac79f450b893617ec31a948f2ba619442b4850b184a1e24ae388ef0f52420404c81950a124a945fd450b8bf618d432885692ba64214287850b172e17ecae980990f75142e9a18edf0bd223bc5bb8c7d032a4a9224dc2b5013601bc24d80db0dfa) (ReplayFast.packedGroup 6 0x32e4059815715e11e3e11283a300720b8203ac7db0f1e01d24eac59120e11e3e3c790ef118e202c45f90d9117a412c2f791bd14be0cac2c889d520d62f141fe8c3b067a086c824819b04360ff40e8952f02ae3e848cc80b3193e1bd4ae14c3b8c4a2a945fb49d58f1e46f44eb89d514be43bc45e904b1a8a0fc422481a103a213dc5fb8dc30342112452f832b178a019499480e103f91e3e61d944721de22ec8dc8c49068210d47c68bc504361e3c38b8cad0e1238627c6c32507c237dc2368df2987743bc45d91b917ee0c7c7c68c49086a0a9461d90309f1b2fdc22494692fa1370e19e821b19c61bacae194f901661964bf084330a1d01d63ed8dc3207e01d4561478fa0720ff407c819b2a5e05f43b1945f0cb6198c7fe959f1f1a1ae203ac0750c4a27a45e68a9680eb18943c7832527261e3421e91bf06822a5c5538a85011a5bcc1fe821b26ae2aac03a947515611e3e31291b5120a237421e93930f1a46fc1a08707154e1e3cb79808d1556539c2c2931a8f1f2a5c8da8907216e24148ab843d0e0e2a1411a878f01c241d432285e520d941d62b4858502820344555503f9b862b0ca23903ea0e30cac39a503fa36a241c85b909d13d1370e6e18ac297e30cac4f544198f12074420c9536908f0d041a18846883340fcba48419069e1d2436c82a317e141b6ae68e7ea0d74cc4624504981c24124af647358e6a1ccc35886d9054253341755065a2b21e3a75fc7071d7d417682e8a1a8757381c70783ab1bb1418e31e88cb1162418a5b3c0ef16cd418e15682ab297e02b42a08659000a5f7c24f46b5966e2cb435a8b0aa0bf00b470f42cb8c4a30ac62982cb086a190c62d88bb10ca2264ab886071f9a318407c859709f25b840fe505589f2165cb3c93db1a090b2e2c282caa04b378c812929f297e5fb4a605053a10646ca820c85b119940f60ca93e8933f252c014899e985330a40148b08a0730da403f95a291cf06640b6835711cd40de0ca906724d207027fdc099020601547fd5031a8d2379a812c2b51bc622c497348f7856a23da810c70b2c6252327fcc5e71ff140265b7802915a93feebbf942307a13fe60b08fb49feb422c65391289fe746ec3214fe5a35e2dc27efc44907ea1454c474fd7a44e2c9a7dad2d328ed3ece5a691b115f13e660ca917e9d4f06548994e3d82ae05dc8e18c652096533a69dc7cd1d01313e2f38c4e859338f475382c91a7531e62f68c78925b24b49544f91a0c65c7a7c3c62320d9339e2bc870919cd3dbe81a801e82d73d6c0b54f6ba06237b27b3c1cf22a93d6e0e891548e631b8418f8730873f1e2c0e8862521de22ec45e8865209623c48e1936324021e9c0ab80b30e920e7a652c3f50f02113c6528fe1210d11e623c886c9b3307ec0fe85db1b312236314888c9e9f066422590351d6a1172472c8e51549060e0ab817725b2060c2874cfd8c6233f2793c6231e4e5c7a7a3d6a3204d39ce0e98e73261d18b631698389e5b03e47d985df03f93c96362978699fb427445e904b11e233f2778d75f21dd3b7e8398c30904f209cbb343dd96160f74573486d8f1621b2454c8a90c124772436c1d110d9041e7bb81069dab327c555929716fd3b2e033962483c3078459a4b67996649cc98a4b6196ce2d822bbc32b0e1215da729c1cf030e394a764c3df0312108488a4dbfa5024962028c0511f690dbe24f836e971736fc5c54ec59fd640cc760ce5f01213afe3c687be9d071e3420c4e6b83320fec0e24e5f809a01447dc460d8c621e2c0e8860c9cb317ac0b081aa9ca717acbb3816121592db63e98b3495a72db40148ad2940b281401489ec946f2da40148acc8d0b28dc01489f681cf17ec31981770d0a039a725c5fb25c538fe89f8c6091171acc445906a9c3717ec9574e0b93ce287a6e1c9e71519332e59b843f15ad30be32c93e696eb332c6fd826f1b852d865b08b75185d2d8621f8b608fcf2c0459a8a6902c61f9a661d56f198537c614c823f0d85041ea8082a10532136c35181069b57168cbdd4b6188722d826acc0c10ade3d4c09b8d5891f736ac47d48f38e1223ca6dfc6292e3936de6048c1720d62e7a449c6df112536ae88c90a0830b15f40c24d578b121b8c6ab4115830e04526cfd61b2f4536560cc95328acb36542b24cd7805a335a6cac5630bae183c3284d938e0e2cda6c7cb1900d629a26c4c029163135fe0148ae69473161451c4d79830e17bc91d4a4f8a62293a6bbc6c5204134e686685c4890f009c24349499a7225226b9c1271fe535be6358d6380522cca6add87f03b1354e7608d9f0b6a3b2a6a5d1d30e8e1baa4e6cc7313990af676282bd1ccd34e6014899c9a6b00349a84d318052317a690ce611d7e0af46a54d1db02e348a67cc2531cc106fe13f8cec836f013c0db83f9037e56da676c6891fe91cee39d956a99bf13a42ff4a95952a3b9476a827719f504360868cce9953000c8124c99856a0aba64bc48b020d324601d987f02f6436a169c0a305a64d1a63ec5ed313108ee41e823a821b348c0868d6285db0bb46bc4c7b806a561a63ac2b501a92f6e3098bda9873184c9664c238b5a56042d74bfba8be0d825fccbf919da3a3a5fccbf904aa3c5472c4bf999be094c68043779cb20954747436d86ee39541b68d9a86ef0dac1bb8daa97c7360c74c83011d7d092e1258e66971f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c0bf86150ed605a420e88a71b5a23d484f93d089231bc4000851b089a1f540e5864103421e0494391e32fee51ec91386c5116a23dc55589330bea12448f7964a9267038438186251fce178c2f28645117622f444c88f1278e4ee455948f78a1e18547d49324916b16142bc8aa88d8b489c04c81a12d961374a3d80f50c2e4f5c68297cd1fce178c2ff84970a8243443628b472859223e0148c608f33448c62346158c4a19042878615083a5a9a378c0011521146eb6c80010de21e6487788bf21b222f482585ef0c4a46f428d9339184d1e6656180010de22a4482d8a968de30004a3d922701c21bc438b90ef117622648de943718361c242bc856d1c5e153460985a1094a302a378d2270e2e2b0c38384491e25146e8a28bfe870b541c28741ab8e0e110c78b8f08808b110c776400193ba00040e888f7116a1e64022879321de22f444785ef005228fc0d586550ec64504b9186d918b616449ae80bd02ae279428d41aba1de22f4825894702c21d248cc97231441011647b87990f2622d42f781d1008a2774000802903561d8c31d91412e46316c2c28357070a086c19f8a30870b00a4615840b175a367490541ab805230ac0c490ef117e43642f78655128e05849ad8749238a06ac1ea8bad00be577410d833f28b64d5a1abc0b32da2402a022c8f7089e06843c096cb0f321e4c3e881d11a8a27740008641116a43bc49988bd11825c8c8258fa711ba0d5c32a804502c220c424091e303fa40d43db93cb0de20e1437593090d3a1a9c08185e30096337a1c2c029132e466448c43578f3227743c99723000200a45f89140808b22d487788bd1f4e412c3cc88f71266113c0d087812d961e4c3e881d11a8a277431286410caa0584bf088310166120461e80450dd647440fc4045889e06843c096cb0d521a9c9b88db107a60f541c28357239a017c022805d1edd30f623f922a97e31b6422787810f261f4438181a12d9635144d38c5b0dd61614354873326e20c941f98bac97bf3f6c61e4a99af2e50f493e4a218052316a4eec79911ee1e4c00088b521de22f4825802917ba3d6c1528655228222c46f249338e921d8c4a3865491ef0004b6c48b5800233da3cdc8b122811e6600096a88e6b0d64620471f889a3302345cc4b07c22f1a254c8d324c9067e8388a5e80eb01d49004159886a2a5a07dd04b224223c420c4075ab060812000c0750faa067c0ac80010b220da4a0883f10e6900060cf832b00ea11343ea81590952000419e819f01f6086c84e88bb108a231c40588c111ba1a2c2c890491ef654bc0ab871e8eff49749ab471f8bde067c0008075089a427445f90d9067a05642c887d5188e062421a81d103564a746bd468b8b22042c5f88a99086a27548248d7b12aa1c0c186830915663a045108eb081f7113484e88c111ba231c405821b067a1c7c22681a119c61e041e683592efe086c19e810b0faa24cc4ee89d50cb21c0c38494f924962acc3458fbd01f61e3ca8c44a982b2067c2c880750faa12a439acac11ec222fc86c8c4726622f0a254c45d00e905660cf80010952056238fc32b0b221cd4381978724961e6c07097b32c5e51420acc075089a067c0ac83f130ae1b6e19c847882b305640cf85912ec2231c40588bd11e2412c0008075089a18947fc92010caa1d245788d99062e0384091806512d505660cf800102b212a631285912ec222f482588f1073f4d8c3c587a7016622d2102c1d126c61e2c3d382050835056603a839f02b111e62388df4873f0fc42269855152d05660cf85912ec222f4478904b1176219403a844d03a2470c900878b02ae1d241ce834f2a6e106c22e84ff0f3102e621a845d152d02d65468cfd158100060cf909d117e473c45e88f1209622ec03a85910faa189427b8bf516961e2c9b191c30f4e02cc05c80b50db21b6c546816b02b217bc3128479021619044bc8be5196a18e45ef972900ce120494484cb09520004436419f8efe067c03a871f11ee086c1fe833d0faa0e7c52e49dd8ce6433cbc386d10d8a0b8a47bc075033e1dfc38f844d11ee615451948f787e2117238fc44d294e0d0483a844d09fe1f5438f986b17851c7e87788bd11e2412c3128ff90f16480432a87a71bea1d246cc87290e3e03e470a92db1c311dfe0cf80750faa1dfc50f8ef114b91dfe03a844d28d24f5c83a90ef117a412c01483bd041e0d9c39f865b0cde5484a0f8a8b2aee03e4309861703fa43242ed91d91eb6319a0cfc07511ee41e4226819f294e27a20cfc44d13ba0914a57877f033e48e24eec44d20fe277ca1a89dca0ff0d0454b8a85046a0c9473f507991ee511c4f448f780ea41e422687d527ae51a454683bd11ee0d9c3738e16a0f327a483ac3f126e21134a538b4ea0e346cc51940758c8201d2436c63110d906de20181b69ab702846ad48e78bd2464a11ec3f511cd068e0d1823ca0db62c46544f8d889e3e32569c50f15a541ae8d3988a8d1b14d43464e039c0605ea666c3a51999357e32c8d5ea0a318ccad6436386d20d8a81fd79730f140e6828985e869b0d342b147f9874a1fe23f8c3390fe140c6c1f94b88f83141c3e0456d8c4215b25dcc58f17712f3e3378bce9cf339e471d4fa18892623a7c6c1a130a1370e1b4980c987718ccbf843dd80520f72578c78b21de22f482588bb10ca17bc0e896a52386) (ReplayFast.packedGroup 6 0x8b4347853d270631cc7e18e2a8b5f0ffc99e80890d7a01cc1228ca7032a44cc2d7841f08de38dc2ed81bb0bbe04aa2edd7552a5e066c09380b905d64a7a248c3ff267a14546538195211644cc28785e70382055c0b685db06861444248801f19b603d412097ed028615a432288bd1f4e4e1c3a491d12c1614c4a7380dc8bb70ffc0e0816d267a1454653819521161af42ed8209072e45c4248801f08de629c66d82df23a1176e1ff81c102da4cf428a8ca70b5e107c23785db092222542efc96f12ce0d5c4b145db8bce52bc12381430cc615a41b386451f521dba2d7c3ff267a14542f38195226647cc0fe847322e2184c30b80f9026204a410792c50ede31cc916456d912a4e24813946d0d7515569eb855503fa13fc44a86bd23c24e2455a878523be39a22aad7b71fd200fc6d444ef80fa329c0ca81fd22e203e433386710f0a21fa26ed7b50275125e0fb954309dd12468ae85d7032a422c0e0805d21d51076107865f041219c43b3839a86df198c92a945e86af1e34a8741ab8e2606aa05cc12d024e38dcc5c4037800206541fc844921265dfc84881fd006e1f5474f850f01720cdc23540b986ae00040ca844903fa424c30c803724fa0fe422e90351086338c05c8ffb0aaa4e0402a8f790e324d84bbf90910faa3a7c0708b2b2d1a329418b861504f2197455d86f9206e0dbc69f897486af000401b88432126186493e83f90892065422e8ce301725dfc84881fd0faa3a7c2879361270201543c08617206a4f5c320835706ca3f4c7e2846b0cde2f3c0b48f4f270e50a40208fa721a222f4517932486af000401b88432126186493e83f90892065422e8ce301725dfc4918ca48173065422481fd21263f7c816942c806f000401b8369017205ae0ca844907f24f5c6e998210e9902e619b850e806f00040ca844903fa42449eb83f92efe424c01b8dd300aa02e489a9561130e51f205cc625000200dc05c844907f24f5c6e98195304207f484981cd0a1e3da445e904b02d6055c0ef84731fda0cf405d8bd082d7065422481fd07f24f5c81a977f038a56cc1b2866f1d6a3baa05cc0b5145500de3208001032a0fe43ed80b5089207f40709093039a40d49eb977f0c4a469c59581590a1e0c5c01b80b91ed2055c7fd88bd118e231465b904b10161d24332866b03be474438980bb08fa15a4091805f1f5616bc37a897c82b30654224903503fa424c5958173006d02e605a9093032a112481a81fd27ae0fe4bbf8ffb124632da01bc61707f2071496781c10bae17f41e8956d009652741418ffb01260d1ca4280371cb502d622493d707f25dfc0ca933d1fbe3fd47d0980b304207240e0803f068656cc1508b2f06c900060009437005202d454f4001816a00a40008c02816b02d4a1b80b521de22fc86c800102b21f540b58a2b06ae02e42b684dd21de189420e8157239110764b587d5089a1074287863921de22f44788c2524021d2486385db039612443e88703083a143c31c859121de22ec44c8c25092e3be430d81ff182e13c49194497a1de22f482585ef0c4a07340eb81e30e3202cc17386d9197112462ec877b20390d5e0ac8001039602d43ea816b145649f4248856d0c2a125c1ab90930bbe184c0eb978b2036471c38c941305c1177e30a87d5212607547e9861303aa40b4b7493e506c90d5e000816b016a05643ea8a2b0b22072c93e8703092215b430a849721de230446e85ef0c720d5c0ab901b029e57640bd90c50cb6198ca0980d300661ae417598750db21ccc7da833917850d5e000816b016a05643ea8a2b0b2212442b680010c7205640e5927d092e33ac30a844d03421e04b6580b502d6177c38a8ef9039a07540eb8fd30e320d5a30ac471067a11722efc6630e1e3e941b244978f020684226928507a650447c643578c72171c23d8497003e0d5ca088fe086af17bc8538fe906ae0b8a2b6d0ef117a412c5e8851b8c4a2a92248c50f083b3fe461243759792414c5ea4159816a50dc0ac42059ef60d920acc0b5000246f461340b9a6622ff205ac4910faa2b04378816b016a27a43c58a97213a22ec4328159221102d624887d515821bc40b584910faa10744f483a50b62189484e80b5117622f496b8865209623c4858920106ea081419e8471017110762878169083a2312248cac3251627a40b5c491286e05ac67b449180022e4c0b5c491286e000428d84910faa05ac26ecc250bde3e6c60744079c3a38141d38e0882d7146c000849109ba101c3ea8c250a0e43bc45e904b0ada32d40b5456da1de11347968099117e473c4c28db71de2507c1a1807f17a2000c10e935689bb000428d8491089a1f540e5864103421e0494391e32fee51ec91396cb0e061b14070809909ba50dc87788bd209622ec44c85ef0bbe15b4608857902d6470cb3686148bbf177c60c46158ada15342528c068bbf3e6c6064491916a124437880010a3611349eb87d506be185447a8a8b01f2184c30b81d703fa176c2ef85e1152e3eb4990940b2fe6159c9d493dd281a3facaff87191a7e211a47ac8b515562ac428d81d10faa18b456048b58a361134796809909221bc400093d70faa0d7c30a88b5218a40cc24585f50b4258040bd803309ce59942ef81f8916b124454b851b0faa189455386431176219456086f106a20564a9b48a78af2162c55146158c4a)) (q (ReplayFast.packedGroup 6 0x16e43a480bb23a21b6418b8abb0b2206f439b8fc3098a1bd463b41c38002065484e85910656231c99380e11baa4c04180852f1bc506f684e8591118e202cbf2812283774784a13879080f300dc03c8085146628ac82d8a5e825747cc309819502561af42fe8555038504c60ca91f327ae07f427f86130c2e03d407c8131112904ae8f984ff025622520d5c19521164cf40e481c10d7a17dc12c989701720912042c001194e06548458079138200dc3128641010a100cbdc851901120d0c95f96e50bca17dc0ab80b926ae204401f8e032e6e075432b866303ee08c43b680f910f231cc2d38645028a22f4059819fa09607440f240b98006003c7014085800200dc04280b9033e021405c8001138201e401b864108da03dc35e8341194e06548f993d703fa13fc309861701ea03e40988895274625a4aa4413184123fa4aa4814527a6169a05cc00101ee1af44e08341032a422c03c8037026201cc03e94a9035638dc05c819b1fea25844b7905b12c502e6093939f017106ae1a08fe918f63a24b3e887903364844a0b97b4826303dc35e8341032a07240e084dd0bee50a4007824504b20d8c5cf4085800200dc0428131033f11b42774131810a11c4042800100f2270401b813108da0654c4191f327ae13fc309812b06be067c44a8b9d17423aec5d5419f832a1af48e085fd033d04c6042846d010a00040ca988300f2270401b91f327ae07f427f861301f21c5c0958131037a067c44a97db173a1c1c7768ecd056e39c20cfc6bd23c24e2455a878528524e2c0a241318002470435e889505b904ae30c8613289a50ac3db408580020654042812b025a11bc0fe412b810a01e401b800103825b54095846f038206540e485f7312e4cf435e8ca723e64f5c0fe84ff22e2184c30b942901f204c4020853b0e2e31cc5e28ce51a2a1c243598c7e825700040ca81c90bee01e40e096d5267a1af401b82dd033e0604007812a833f000c095c2451b810216000933d0d7a01e401b8085295261dc71b973f13ce2f12042c001267a1af40ca988300f200dc0e481c10bee04acb6a90b5010a06040078245112a5cfc73c8bab2f520ea4c50412b800206540e485f703825b5401b9883010a0604007824513ce5cfa042c00300720914a1f4079825618940008037138206541ff91330a1e06ec0d585e7032a0ffc89980792f725a3419e821b06ae191432185690af228bc521863d0dea4c0c27c8313246d01e61ff8a5f0bce248c0ca824100f202142fe800702ae05b40cf8901120e0d6c7d390b703ee4e1ca0e861903ae1d24b91891b003d0d6e07091d50bce24044838fa7216e16e4322941d090215a41ad8cb7095e57ac272435b9c862922120c35b0b16291a0d5c001032a04acc41839708de00040ca81fd048206ec00083ff02560654c418397051600dc9eb952f20ce16bc1418485041e199c33681aa872f382c1cb4241825600040ca81bb20ce0ffc899850f0bce270401b862531060d1c12085db092e297a2edc19531060d1c12083ff124644cc0fb819b0c26185c0eb85db02e6007c03c835b0ad24b1451745dba2660714003952f0bfa000c408822d06b619dc5174497837604ac00083ff006e06540258485000d0906104939d1221001e0e285fd0126001c01a952e837700040dd824108de0ffc0e08497041206540fe833d0256297c242c12b006e121448b849b1225125e00083ff038205cc0dd8241067a065423781fd0ffa04acc418037092e16be51a8a23086a348224bc001032a06ec120846f03fa0cf41ff81c1092e0a747cb85da892f00040ca81bb048211bc0fe833d07fe07047d586b12be257cc24b4241800206541ff812b006e27047d582db0436620c1208397a4d6288a120c00107fe16bc14f8195025607040b68173006e27047d582db04360e2c1cb885d2566190438385db1d5a07dc30c81d723a21d1c00f8d770482308c7ba8a2f1c5d176e01b8055223e12122d7c001032a00dc4e083ff1f5607040b6817305b6086c42e81c90bae1ac4af8827f0922125e000819502da05cc65b812b07fe44cc287848514aa288c18f8ce68923065424b4485800205cc0b6812b032a0ffc899850f01c232dc8ea89e714390b6e9ab95ed05423ddc14c824103ee582c8e841bb80020ffc09581c1138206ec1cb848508de0d1c8f982db23a1121600083ff03820e5c0ca8fab2266204435e850f0256179c4e080370c4a12141ad8569145e18f4b9186f527c112165c0825914320b764f38b9c837700041ff81c102e605b40ca8fab025644cc28785e7138200dc31281bb08de47cc0fe84ff12460b7465b820f0cce19b449381ab8356245216ec6170c260d1c32085ad05ba4b14517835b8c8a0d5e45d9081033d0b7630b861305ba5e148e88313a59614e20ddc00107fe06547d586bd038205cc09589c1006e1894239841f03760c4c44a8a0d14320d5c5084313a95e22cc0fb82e105c61bd4bc241bb80020ffc0ca8fab0d7a04ac01b988303762254b9f89e7143106ee1228ca9273a287a095c00107fe4cf428a8ca7032a422c899850f0bce270401b8625092201cc04482450d7a16bc1048811025644a47c491710bae17640dd819b2422107c23780e101f2049c242835b0e2e1abc2ed86eb25060b9c63982a31c5619146de88bb108a1c6c39483128bb71af400081953106) (q (ReplayFast.packedGroup 6 0x499c1fa83d11db2046208fcc6503c2316c9098793192901e601b8029022e008451f84f717ba07440008079234e1e4c08f8c64825f00dc0148c53147e2eb435e83390d660d2c772411f805228fc84e88bd1f4e412c312864110ce078c62d80b317ce5c8a08ed1b518e104660ca96371926071a089c20f232d03e65c682ea804300dc00081950c4a00a48458079022e1e4c4d189a7004230ac08c8c03023a0f54202824f01f2314c8e085fd02ae044c630811f18ca38e4a388c5d0f9a5fca08fc5e706a210d42bc8645117622f442b8865113221447d383af08260dfc2dc8301054a556c10040f986a210d401b86250052190c2c588bb10ae219444c83af2212104c11983030602181c15182a50a962f74630833f01f20bb208ec435006e00a44d389a30002065484581d10c4a4cf44758c53189e31943218169117622f491788651132412c7d38c5b221207942dc8607016612047e6881f18c104660148037022e01e43c98021185600044d389a3032a422c31291a718ca04742008bad046a0464ae6811f2382022c0b9816d0257007c806805c823f00a45d68c530d7a1acc6ef4119832a175c2fe811918a5047601b802900f200048d38c65022e1e4c01089a713460654312933d22ba314c2eb8119175a4afc0ab922f18b65bcc1658bdc82330c94359811919ce1c0c63080f92441008600080370052269c4d089a3032a1894227818d24fa07f48b88e3918061c0c07080f90042319463085e702d215e432288bb117a22647d3948b0a9a4f1c9c385b909ea129425584768233190c2c586b32d89045e01b96d8822703e4a444079ad5200de000819500f211340fe811307fe11acabc81d5006e0d7ca7281170002044c2018037174e1b6c5194117800201e4abc8037032a11340fe811307fe11ac0ea835f29ca00040ca8079089a07f408983ff08d600dc3ea819503fa03e404c898f186e311c71c85791f3e143a089c001032a01e422681fd01c255e40e686130faa045c089846b066e143c08e8e9f00be06f448f411380f200040ca844d03fa55e430c803708e6044c08c896b280e50d208cc44d032a07f4abc81d50c324a7c1de83670ef61f440f383aa822700040ca91330a1e3da4463880b00f21134239831703fa0384abc81cd0faa00dc08985910246017c08e41178002065403c844d03fa55e40eb81d50c32073430987d5006e4cf407a80f9280e0264095846b06be0cdc08b850f023a0d04ab08e9f011204bc08c811f080e162c4b3412b832a44cc20e8110823f4cf435e81ab06b638da08cc001032a01e422681fd2af2184c3ea8037188e263c3c58e9f0709045e239812d0686072440985f70ed63a5a089c195226610745198111832a07f428a846880f304ac237811100be01e40e181170002065408984032f7257a4088808300ee017c03c810b006e1894320827d2ad25dec32b86630cca1aac35681b5038a48442f285f71d6a191c287849f0eda075c98188c706e607dc2c885ad10161f6c0708d731c86047c18e93a32131045e0898001022201dc02f840300f200dc32087db03860a1c13e9569241e198ca2f87b11c6104460008113080606540e485f703825ee401b81113126395c9ab9737007e19840c082b303aa07dc08b829f0d3a0c4a08bc1bf03ce4ef2088c0790c4a00040898403032a07242f28647117a412c0e0815710ba5ee408580370c825a340b687db05b6086cc418111022e0a7c7e095f10d3a07446678cb705f2077c08c84ac8223042c0ca811103ee075c81b411780020654089803708065ee432081c102da5a3403c86250392179432388bd2096055c42e810b00aa5cdc33281d1199e32dc0ef81190b5a045a095c001032a01e40fe80e102560c5c120805f05ba2024460909c848300040898403032a07242fb850f0382055c2f2812b067a620c8f98619039a184c0fe97b900f200dc31286410c8e231445e874920961f6c0ef87b7017609041de90b52f920a74a2f86632c15090613c8055049a438c331945f06e904ae0008113080611ca08ec001032a18940e481c10bca055c8264113822611c40008113023a06dc02f8356823b044c236811308e201e41208001032a07f401b812b2fb633446fb8ddb023a3874be596da825701e40898241000200dc320810b032a04ac12c83232439096635e85fd2df504ae1ff8195112a1f6c35e812b0bfa15b2120c03709fd044e120846f022601e401b8001032a096402f94a906af070c03c4259839207047d585f7216a1af4c49824504b1044e120846f048200dc312800100f20654899850f022652a402f81c2822711bc0ca8fab0d7a07040ab85e70c823da446288bd0e923e9c1ab838b0226096612c832b174e37cc41b8dd48227042ca588245295e308c0894357838205b40b981950392175c3b7945f041e198c334866f1ffa091c24897b306270be485f4241806e00040ca93d703fa40d41208357009606ec23984ff062637041adc0352cf90c4e03c810b062506ee0dd86bc86af0904000819527ae01e40858037039207047d585f70d7a060401f847309fe3704189c96b068d0906000819503fa038403c913308e6143c18b8f69118e202c120805f05bb16440914241800206540fe847300f244cc2878f691182237445e8fa72096179c32087db01c247cc0e6862503823eac0ab88c503be) (ReplayFast.packedGroup 6 0x21ec1d18765059506469d580bb2de22aaa05dc1c904e20644172862501760c4c81981572162412c45e909c81770b9405d819105da0c0c0e486390c4a0fe4225821713050c0e05d827103220b94181943715810c0e21d830285db09c417681908607375c549427183920b9418185f704e21d2484e90c723ae22f2181c1c9196a06443c585b1066e21a4181433781760b940c881c9196a43c4b788a8e832300045cb8337039217dc0008cb503210cde05d825980022d6ca1b8a7a8323064419b40bb80020b9405d81c904b205dc8198b97102e0c4e6468c79188d0bb68d88cc084b302ec12c8001062502ee17281c90c7202ec883874904e10b2e1ff956708961e04a76938106623edc35696bf097509c690088f9216e427205dc1c9138232d405d827103a20b2a138c44b279d02ee0e482e5196a00040858625017609c487788bd209623c41cf89b91c9d02ee00082ed2d4a02ec5a64305860e3862180c3f107390b964e08301039217dc00082e514ba27445cb8b7b063a323462385ed308d0b960e485f70c720b9465a83370bda291c18e8305065d0cde7da90012e410cbe76f8c08863b06649c087812a6a1d2a182d107102e1d24b908e930e710b963c581c90c7200043128957140e2dec5bb85ed0c86162c45d88bd117e226447891cf24025c7c3d38749169a1b6410180d106821204b3c8b8505ca132c264805f0e36485c09d430186020004182831d30920cba18ec1d1039232d4165c6250876462c1658aa7212e190a182c30100020c14189c43b065d0c161d28301039216c465a8303887618948c592d70c862a9a180c001039218945cb8a7b140e1e2c65a85ef21de3bc4a1b8b771f0e22f45a68b5b0b161d2482588f106822bc41cf83f11682407c5b242fd97325bc456142f98c8e22ec82b905316c90b765ec933517ed072616e80690faa0722176c00109ee29c20e1d6c50c8d01a6287833700d1060e69e901705c501d619c932c80d3060c28785e70002189432388bb1f9601a403a931316b901d628785e70c4a060c32388bb1f964c4c034850f0bce189432388bd11e20004b7f920080d30b7412c850f0bce18940c18647117a412c0e1851b07fe143c2f386250306191c463880b117e473c45e88f1209622ec432800103a23ed43c5920102ae1d242da8b4d2c860e742c8807516820d3c18b80692a6e106c5bb8305086a17f409188d916c9070e0e182dd8a1e060cb1f8f688597444454b4287806a00cc1d14271800229ea12cc001172d0806320949a83cf5edc63d81c083bf0a940dfc31f2049060e0ef87d50a1e077c0c181bf03ce0cdc7b488bb10ca08047b488bb1f964aa419b8bfc8403210c1a794831849079e0df818303be1f5428780012dfe2e5c2f380010c4a54549008a0311f242dc45586450c8657242b4857916ae12041aa8b58837f060c2878337116e2a420c1c1df0faa079c2878f6911763f2c95481bf03be060c51981df037e079c0c1850f1ed222ec4328843069e520c52e41838a1e08047b488bb1f964aa40008641030662a488686bd1c2a311c28986b318610806320844b27025a6ca53834107fe143c0c181c10d2252ac92a92fc83cf077c3ea81bf03be00045038001172e143c0f383ff03a2179c00086250f163e6c5bf820101a203dc1a08b7708e6190c20f88bb117a219460e42018f1600045b28b4d10d62e2a0f3c00108965e0ca5386bf0d7a38520dfc50f037e22dc4f441bf83be1f540f3850f1ed222ec7e592a9116e2a5c1f8850f1ed222ec45e88f12096219456085e71f2206fc54641e783be1f540e1c50f0002070c5cb41df8a1e077c0f391b1066e309a0f3c001066e2d6a0efc1e7040246c40ef8a5e849b133c77782711e31077e2878f6911763f2c95491b11892143c1ff97831ed222fc8e788bd1f4e46c40e885e70c4a19046478b670b1610ec65690e703be2fdc1a0969b2dae327c9bd848302ae58ec265420180022e640f382010002281a100c24d0f1a00043128b650eee10e48df8b7701ee0802126c0010c4a5e0c120cff316ed08064f38b4c83cf072428781e71ed222f48258f6683cf46c456141df863e458a0e4c0011732143c8dd8f68838700047fc8a7a837f0d0403ac62500ea3ed20dec6650cd61c4c23e406980d224ba0d5d065236506360ca82fc825f15fca00412b81d2156a003c0070381047e9ce945327050086045933d238217f40ca908b2f8605cc0b683f5004104662c2857913322dec62b4117865603a409140798b2228e2010d5cd025500060e880370002065431286410052008451f89a3134e13dc84e859117ba22f482588f1022e01e460183372162219c632815718b617dc863863920661d242e09201092a0784af786f50eb6046461597bd06a23c0c7808eff0e3616b49848f04823300dc01489a713460004320926729da4c2435384d52c7a04ba03cc117006e00a40108a3f213a22f482584f717ba16440e8800100f2055c0bb8e3d2332047a03cc00100f217f408b8037005200844d389a3032a1904b8c8119031a30ac51f8bad06720d2cae68435046a34ea0c6c641000200dc01489a3134e045c03c8119032a5c6401480371856008451f8bad067200042fe909d117621142c88195069610d411a91b7031a164c63080e92f25063600085fd032a19048ef85aa823317f40ca844f0f02)))) (q (q (ReplayFast.packedGroup 6 0x11b43eb860f099205941c88c47198211dc65543918f160cca0b2cc9d1866327c3c5843902ca0e446d944dd87fe13743ec8ac089bb0ffc1f88a9700de0d0426e86bd154e133c3598aab0dbe120c79b84991e55137684287d71556468456144cf8b4603440a081450096025411294af1e0d13262d2933325c111de3c685ba881304c41f883ff010a1f645348b0b05cb2cd43eb84ce8263018404281310fae13743eb8a69160206c6037850f0fb22cdc3c68c6d166904c6030808500de143c32080f70fb21dac098815f8fae043a098c6bd16022cd458c87530d663cea042c085177a021428c8131197e016c1ff83f118864e3c8208abc810b14640988061021602140af863f1681057e09881c900c214640af810b010a06c420483f104b246c4172440987aa102423b84c91732501453d44c98c4a46c4561901f21aa5bac64741b1821602141ea83ff07f206c423bcc4923622d920d8c4c916b6416c5cc413195ce2ccc030851902620d040d892270e2e2cdc2248d93087a0c9477641b18a3204c41fc83f1166e0f5453484cb16022b5c66581d3211e061c4618ff10d2a18840d881570a1e2c848198d8e82632c2c573851902620ffc5349317166d04c65738b0b00c20d0428c8477081214640308ca702be11b407b86bd068213bc098447788b210d423b45198faa057a1bacb19046a1acc4b8415f82be06441ba8bbc8a270774189c43508762d8a0afcb3515ce0c4c1f88b0b0626057c1ff8a69099f0e5c59b415f80c20c4c2678341129e25340af4477846a0c9423b44cf86262cd459983f107fe29a41c1c38321d22b221c1cb7315ad0c4e030838308120c4ca3d8449244e068484993d70c321f6cbfc934486270e0c59a8b3315ae0f545348b01030e416428785ef0c462b9cb9083131f361d241cfc5131b1d0e0e1c183f907aa2cd4580846d073d0e0e1fc84cf07060654abc844d03fa075427f846b06be3a34585438387f22c2c2678b3516022b5c3c581d320d1057e2269171000a0894066893480c3018428c837507aa0e0c0af83f12fb607720afc15f00c114661fe815f82be19043eb805a89bb190402d43838fae01820afc15f070601843ec806102be369c236840328220ff41fb93f506a236ea1c1c3f71615057e1ba8ae68293064426e406180c205240af83f707fa50441c18519286e018a28cc9f316121f5457d8b0e8707057ca0883fd029201841ea8383279a018a1c1c14902be0184a088b491639057e0a4806106ea057c1c1851907e22e9a28cc3d50faa016c0d2800106e50e0e4f78ae50faa2bec575415f82920694030837507aa0e940af840907062ef40c48001039218942f791e922d6191c0ab88bb1fee3f2c9548b3c8707285400094d91401057e0a4806106ea27bc5728f63117642043ea91b315d505261ba814907fa0ffc542414986ea018426e83d502920fdc2018063152e00042648a7a82930dd403084dd0292057c1c1441b87f22e9a1c1ca8307f22e920afc00102be1f541fc837f951246c4537415f967646c43ea8baa82930dd426e8bbd07aa00042648b4080c71f5402d406186ea0ad428c819100c20ff45de40618322138c1ea852f07ee5044621815f031227144e48a59197a3bec0e886310f16470c872881d1042018c03088650292214c436841b07060dfc04e8751107114be0c88bbc8a330dd457383f716160f541ba84e315ce132c6d38189166a2ccc4fe862323d25c847cd8b190e92144e8628b2089c7137427184f583222af2271c19108062ef226eca69099f100c57344cb8bde2cca264c43703b912b611280050be618cc2d9835489572e5cc1a8c9c892f27644f9936d13e1124621a843d161d0e7e5858351073d121659c8b0d16062d24535439f966e0e7cac481cd23e511de74088b3296252bc7588eed061235ea13ac2750a1d0eee59a8623077509d67cf8b3484cf2dd41338cc904ea3732234c04117bd104e3918df8873f2b5c1cf8b0a880f14ac557440593da27cc4ff89f9131219321ddca6916164c2c4fe439f831e111486f90fc872f2334221885f0fdd0e165de800115cd0dd6192847886e72ef45a08b9f15ce437454243718bda161463b43638b0a2c82134cbbd03922b9a133cb7504d2099c66a435b8af216444fc43579cc20dc477e43038c4a0c0c32443558f4204d219bd68f1d590cc6bc28d60865f2e7c3598c08863b31244bb8a5e85bb17bc16e43138bde061c40d907a8607161455542ed871629e42e242718716600a0c8c12f000206445cb40bb83a204bc05d8c9d188e10dc954818f18fa20ac646904b2722468c5fa80f714b906460c8812f0176189464e8c470b0a2eba0c8c001025e2e5c0e8812f0176072464e91b1198206442fb831d10ce29720c8c12f017632742c2862511922b02097c12f017600049d58b7e825f064413880bb05da06943c581cf039216c4181907318665aac4338bd9146603dc21d832f25ae04ba181c2ed0f16073c6078bfd2d56219c21b818f17a228ac63e80f7065d0bb61d281c90bee06948d785b105da0c749d58a4d25d24272176d3ab193d0b961dd8ac284e302ec0c882710c82072400082e5275629342718c3285cb0ffc0bb910d3152613c70386bd0a26385413082cba9523762138c191102e072210bc1770bee0cc40cc83ff30661e0422593811f6e1cd481782491a82) (q (ReplayFast.packedGroup 6 0x1dc5c4437786ee1ddc5854377966e488c4808b0116323e9c3a996e286730394c36423384660644035833d0f4a2962165c2cb00d50c8e8398b9086170e8c0a7839a846708cc3ed42d98b224912119c23300d6112c165c0612b7909d6001884e84671f6c5998b0b13fa16440358233089a0cf4030827514d206247b1832b086a22ec45f88c711823b5c42290d9101623741ed8b010436275482489550e063dec6bd8b272a5e0c240ab8eb121f21b54ad08b1884eb11340ca95792a165ee40fe86132bd211ac74f8274850b05dc81c423388ee2b5a103c3771a01079e1c585c2837703942c881ba82cb1644bb0412381ca06aa073c1e715ad01ae03582ca812f061c1d4882c80d708cc03580e700c205941cb809708920684848909308e607f481a8617062e03841dd85d90ee219448fd856907920d3c14282d9040e019409191b91005081e1038ac085b35f2c2b480e115860194091880319822194a9b8e1906163762142ca5f14ba081e21e872f228d025e1cb81650466039c14280970672081a04bc09717360c8c562409785b201941918b4b199e2e0c84280968647061c032832301ca48fc416882f21b2202472c84ef02450b6653e832307a10a160b2823301ce0f6414289eb16622822142c0e7046605941cb83d9050a609c503428580c20f643c486310c82276c21f870720c2043c480904b224223c4a9b841924021e9c449834f0e921b644f1839b210a0b64b6986bd050a1c5c79c43d994160c941e8c43b22c50ea686c8e5882cb08cc0358061072e0ea422481a1212640d40fe8617077617640b243bb87a239bc02a8fed0e96040c25a864f0abd0ea64fe83a916722b643c6914a875327f459b878b22962b5a1cbc2330fb50e468da8ada84670184035845d08961f5c119819107b108ce035806108ba039c3eb832514d227f40328b3330ce2b5a035c2cb072201ac1928c49040f10f48b1406b840e0e44030823300d62972103c0e7152e0e4410380e713d22b0456181ab01c203a48d08ab115565a44ae943918fae081e1038315870a135a139c4432b8a2e520d5c4430e0e06aa119c2351999081e07382070322310c07382070322018455e83e11c0d08be1f084f4840f0eec59941bb888e535a03ac32514b62634ae292f901ca4c6464d882f1012455c18a8703137a5c44645858f00e9039e16581bb00c20e442fd951d02ae081c224844b01ce143c0b2862b045e33045cb8a5d09564c4cae98d97195508be20f864100c209cc119416593fa2cd459b8325236a1c1c48288dd243e05945904207aa3a392c2fd81990fae11cc1d48317040e07441178cc1172e4ddc52e422f82ae08cc21e8f0b309a0f2474c822f19f108ce3188b992076297a103c9fd166a2cdc6658ad701ca46d4383890522ae237418a921f04662c841e495d3045e04141cb40e7837601841c88e4b0bf60664103984d08de039a1d4d77f21222c1a1c8c1bb0752112422584090322296465e8391172110265998b3515ae528c59b43a983760ea40c887db00c211741ecd3cf17210ea60dd8b3313fa2cd43ed806108ba25cc56b41bb83760b2e4b587a5142d06ee1ec85fb00c219041658409075206543eb95f509c6107c0dd8c47189218c4139c10f09b63afa0ddc2cb07b210241d481950bf61f5cafa84e32b9a08d40308e8f03763a6c13997c087532e5c1d4806109b90ea65b285fb00c21f5c5cc843d046e3c2c1d48a9c89df5b7428744e380c2026c70d8033032a47cca779781206a184c00881032a56024a204c3d90bf601841658ad713fa253c4a687d7207a107c2048165a10a574c58c8165164d137623784ce87b30b2c1ec83850fd10f661ec819118860f640c882cb172232f40e8878b0c62018421a823520d230845f7844d197e46cc26dc90120964484478846f08310f6658582cb15ae2ccc1d7c061086a08d426d844d166e46cc481885b0d6a3a9ca198b0107b20eba26dc94d129e018427f903d0bfa1af4a788b18859701840f482cb12d6133c26bc7ff03222ae2165c2cb03d21f5c22c93971c1d133e23987d708b10b2e03084770322310c52c8cbd046a18c481d81570596070223bc9fd16162cd4599862312ed0e5e59b89fd088e03941cb41e7966e27f458598431669039e31985f701ce38dc0f397aa81cf17dc0bb80e7095a40cc44f42078c661c042fb91e10d7a081c26d9845309e1da42df4409966e27f45858b3516420c948ba87ee872f36046ba82531ae10e46b8a8cbe82cb1acc5dc406b872e297a030c06b080650441fe83f700c205941c8800100c50e4603194370722416c9d6439194e646c43ea8a9a82cb01ac201941107ee1f5403fcb0b14d22d2459b406180d60fdca0880611b4e01bc12784e302ca06441fe84030722016c22689cb00fd0e46621869b1721059603580611b4e01bc3ed806b07ee5044030894f07fa100c042844d00ff01fc9eb80cd02f6507cb0098b6810b2c2c42a8b3480ff0d0428f941f27ae000c10e807f2746411a035c061010a01ac57387d903a20d046fa816517662f0c36f8e1709ae3854396862d1c2616745db41658b46421435e8e1302631cb470a406b80c20214037850f026210243ec84dd07e20ffc1a08477099e1f5c035415d991e4684618406b82c20fc41a0846d02ca0e44646806b02b911de0b081d107e201bc1a08fbb210a) (ReplayFast.packedGroup 6 0x40d40fe93d702b2424a08dc1bb023600dc320808300c201344a7894d038a11240d0909327ae11cc0fe903515f60cf409a8a68838b020c08d8037065625344a7859103761904030804d161646cc48390b71ec64c94534850f032a17dc31d91a728660714ab090b502de07a44b583851da65ee41cb93050b5907a601b8b0b049e0eba0accffb02b232da0ddc11b006e2c7402641b58db253e208dc11b010601d49458ad6823701d402687d51731020e08d8082826b3feca0d81591dd5046e03a8a07006e27f203ac04d036a01d408d81350e56624209ac075009a1f64599411b80ea020e02687d914b101d60308075036a020c09181c90c4a041c08d85f725c6017c21d813482470bbc59b4083836a27f48d88a5e80eb01343ec821d036a01d407c841f0106310c19c8b0a8107063c04192ff1f9620cc45d8909213a46cc65f4083831e2cdc599877701062f3203ac21d036a01d46248c4303762c2a03ac1e9024601d413984450c4a0c72091c123166d01d60e7824f1eca3f2c41988bb121242748d98074843b06d452f89fd269e28ca0dac7d500990546b419738826b03942c88e4905b1041e83d961b117503e6030987280f7310c1918cbc80d70dbc061404d84661f5c07c806100d60cf403d87a9009a086c19b81510be604d42568701210a056c95081072bd257bc69a88fe82a301ec026806100d60cf423980f90466086c12e40f980c201ac19e823300f61ea4026821b2a3a06642fd817702e605b4bdc950b072e10742258151066e0a6c00f925701f2032c1cd95c306b24e241f7415f84360dbc06183d92b3d01ee0af807b0465057e035804d04360cf4030815f1d4e06541b797b90185057e1d4823280f701ec026c04d0466021e320815e809b013459a40838c063dfa026c06b036a086c030833d046601343d480830be61f5c256813502b60a1419b8701210a021caf492a111fe57ba0dac06100d60cf402687a904661f5c04186330be60134035833d00c20cdc0da940b059609d4474827d0f6a087c10e88ff05423d646b082e710460aca150d0852ba649dcaf782a084eb1c0461d86630efa09d410e83bb06aa1664ae543bba9c218cc2f990332ba6325c76282a1878a0a7a13ec6330be604d420492771be20a8213ad0190c6617cc09a84091d8a3dda0dac2330fae020c2f9804d00d60cf40308e4b2a3a06641cb817502de4d8438095e9003e021c10f827d036a406c39d83ce836b1c0431985f32a0249d429585212ba6032c17380ad0c361b4c331877d097606d2043c2330fae020c319806b067a04d4065840705c24dbca808b130d95020e035833d009a020c595808704e90cc610d833d00c20e8c185945d27ee5ad43c795b52b8509d6035808304360134119833d00c211cc12ec25d2b5653e4a69959d28b6421492e8f7684bb0e8c1cd93f707860f041df8033230d021e1198061010601ac10d804d067a0544043829a82a3018423981990bf60f1c1df839b2b5653e4231959c810f08cc035833d00c20134a8e9361010605b42fd83972d1a06643eb8337083a086c07c937f2b861bccaf7408384661dac3eb804d0c8201ac19e806108e6107c2248083021e0eea041c76b0fae143c32085fb1c9654740cc93610106055c0c0825d029e1d4c0878e9704fa0f3c3b88b372446240458c8fa72dc501360308233010e01ac10d8275050a17cc19e84ad026a056c0a88701210a041c36e95ef009a49720a8c21b00c20e64a97903302a257bc36e42858be60a1213ac06b010e086c119833d00c20dbc061959f210a3efc13a833087530184035833d099d0cc6035821b067a01845dd95972b3a517a073cd9b1cc616d4736408f9d2e42d4670408784661f5c320806b067a0184043808f01ce0cc43808135043a0ea42cc8f1b07a10ea631985f328163eb41aa88e922be5e2c912975c86ab18cc2f98c3b203219a439e959711b60f9417341358c6617cc09a800506a90cc6c2582a780b62c02047c08704661f5c320806b067a01842fd84cf08e60e5c04d8e1b032a107c0ab808f010657d4af482a702de1c042d4801e854f143c02d8377166d021e11987d70c8201ac19e8061010e0a9c9fa9085066210b410f821d07a24bd435c869f0d420ea2216c0c325e63a5a073c7d70c82016c0734409a066431447495af1c1a1ed4159902329f10a9e030806b067a08cc04387d70c82143c3b5817f210a0cc46708811054d0cc60878b00854f05fc02d953f0656125a061d59f0d72582ca3640878c6a1f5c2fd84cf210a1944ae983970136386c0ca95e90132020c043816f003e075c06184fd0cc2198ca8140c38c6a12ec2f195cf0f0a1d0406140879cd2066c0c0407b80d6086c19e8061010e01ec2f98633095a1b74361869f0d463b0414c407b80d6086c19e80610662539c03d82a724ba534cae1433184363efca2d877e810f01ac10d833d0bf2021c2569085026b18cc21683310269021e035821b067a018420494e7010e567c32b925527ee5342204c21b00c20cf43eb83d99f7e516c9ab86b70bf2136404393f702fa62ac0a585e287a317cc1e892f32b9e0f648af8e5f2b960a7c02c846287b30244b9b43d18be64fe480c800f029649dc9f8829e877705fc5098b0081f356e407c43a9a7f240640a58fb884bb097431a95d30ca2309c2b48789182e28ac5f68c08872f))) (q (ReplayFast.packedGroup 6 0x6ee035804d068201848d384730a1e107c07b8b0b0c3e1e34a878b18819b2c0403fc36900fe06ec12c807f00d606ec06681c5809a4904312905711760c0c32496d7082106ee03f81c9009a0184000834108e617dc06687b9038a370a066c06b0faa01fc0668001009a0d040308473083e2e648c58ac2819b01ac03f81c90c7600041b4804d068201842fb84730faa03dc0f980cd037611a410187b103d106ee2fb804d00c25c9c90d40cd8bee033490d816f037507ce02680610faa0d0423985f70c76034437a81e985d6020c0e2d53508b106ee0ab80010166031c0dd92ed06e233c20ddc95d12be380a03fc147009a0d04030812700fe1ea40daca6929aa2b5a03fc1270f72051c03f41ab835629a20d8d32127e606741e641ab95ae2c841b1970e82c71f540354147824e01340a38195211601ac03087d5194e0d042398449083e013407b80611616253458c87770f1a23ac8df861f0a1d051e0268147024e03dc0b195350bee143c30f8ff31631058e58c8ae702bf162c8da8707120a23740ae414780d6013403087d5068255ea093cb1d00d5046e0c8808481f7188c3c58a6909964e9c2878ad7030e41ecb9088bf2ac62b9c3a490d90dbe0e7c88140f58c72080a035c04d0682018403597e7089a329c22481ab00de343407a8147023603ec093816302be06c46558c83193906c638b8ac50d162f1cc6583251db9058e09380fb009a018403597e70892058c0d88799184906c607d81b082c703ec030804d068201acbf3844d194e06ac07a814702362b02093c0fb00c201341a0806b2fce113465381ab01ea051c08d844902c6121207dc061009a0d04bf381ab00de143c20f8629024e058c0da80fb12023afa0dac04d0356049c0b1806100d65f9c22680f51a1a327c3068cac82c70184026834100d65f9c22681ab194e03d40a3811b00de11240af8b0b14d20b9457341278356021c02681ab00de143c09393a71601049e030804d068201acbf3844d194e06ac07a814714d2046e04d8e1b032a17ec8ae8fd501122f2c09397b481eb01340d5806f0a1e01841a0806b2fce107c224844d291e034431a908521c2168c49085e50282051408d80f500be00d404a815f02c612140da81bb02c207a43c681c483d3058c030804d00d65f9c2248c46838b06243bb87f50f7906ee0b1804d0356523c56041b582c606c6030804d00d61c7cbf3416380c201341a0806b2fce11340d5948f00de112406885a3028203d40a290850c6a248408d8035012a057c043804d035601bc030834100d65f9c226948f089203442d1814101ea051484286351242046c01a809502be143c20f8b3706ee06c40b18b00836301340d5948f14d106ae026806100d65f9c22687da828f197c104866d028d0576192917682b31acc2669822820f160435988a4810b041c3118084820f05642f7864711764204083839082b329848478a6c810b0214535411b8dda0baa04bc1cf2d41021656c94d5167101ee04b93ba80d701ec026834100c201ac08d8159035601bc239850f083e02140ae81b1172e33045988ac083631e2c0d88a7b06662dfa0d8c78b03626094add8aaa82bb034484285a3028205140ae93a283631d6456141ab832201341a0806109ea32f45c88cbf20ae4a5c21f8631103a23bc41591210831060e7dd860f0991057602582250129056608d806b00f601341a0806101ee1f6c037948f0a1e0884bcc815d2a3a392c0ab805f106a056446a831b1c21057635e979902ba2e5c6608c4717863274646878d20fa120c2c085e90d66240c8e7824c82bb0744bcc8159030605748798ba683072d948d08b7e82bb1af4071815d18ed056664f8c8f09063842042c04d06820184042411b80d601ec026834100c22cd456b8b370f121f6c03784730a1e107c22c91b503a62404483888d1f4e413c278811b14d2061c0f980e101de2c9c2ce8f8b2c26050c2b298b3012a3ff4b7a87670661046e026806f0a1e03dca47951d163259ec590408584360cc4ad594f929a65674a2e80d1287101ae03d804d06821f5cb4d807b0fae01ac0308191197a2e446218437010a086c49640858fae06446218bbd010a08bc2894085977a01341a080f70d7a2474644406b80f601341a0806b166629a4b4d8383166901ae03d804d0682018407b84732d361f3c0358ab90d7a046c58c88b3295e1acc1928eb31afa0c2477b406b843654e4035407b80f619043eb82a700f61f5c320805b009a01bc2878b37166a1e243a98085036229a2042c04d00de143c31480f7291e2c6459086df2522189a03dc04d068201843ed959500f630840c88b0080f701ec0c88084826b03940748ad082370dd458540f992a607244e740838bee3fa4a069587040501d655f803714d901964fe800114b1013602680750faa046c0418061026a060c4e58cbf157a2ccc4e381590e0e112423980f900b610f419e80651c423344b7a88cf293a237c1128dc083071f64026415980c232fc55e8b3318861c1c19591b31206216c466896b177a37fc02d821b16461a740c14135809a01d43ea811b010601843ec8195139632fc59989c70e0e0cac02d91b5026a241446e815912d62ef4bdc821b1912030c2c78661036a1cca0acc7d5197e310c38381ab01c207f4237824f065646a4a588dfe80eb046c03a804d0fb22e4209ac1a10892) (q (ReplayFast.packedGroup 6 0x11cc091876302d6057c13c83c90a86079a0afc15f074505aebcb879a82bf606c68e87ad2881048e31d98870356438c07bc7b1207e2052030c0b5039217dc0d891a70c76066407b802d006e01ac06687c3024611cc141806082470724026906b234e11bcc4387bb018503360d887d5006e02d403580cd0246297c31288e48247282c2c68b78819b06c4016806b016a1f5406688bd2096146c52f40cd8faa43bc9b08ac2816b06c43ea8b3700d60a94016804d016a03341a181be819b00dc09140b5806e06d2035c037036201343ea8270806f01ac0168037016a08cc4fe8afb14d102d6016936103621f5405a8037019a16442c589f6819b01ac0af80cd0a1d01ae0d887d500d500b60d887d502d601ac016416b805a00dc320819d0342112402681fd30160e140708b2b065a1e34152843d20423f5c1a3415f834244cc0b5402d805a06ec0af81b5036200b458e41bb805a048e0d887d513fa048c56b415f805a2b9c0d89783005a1f5459b815f163100b60d882590faa0134016841f045606ec1bf831922c506ee31290ef117a412c02681d122c6078c16182b91b8e53046f2402d83621f54026802d04e105e631d87ad2f1d058e31d939d1bda03243d887ad0a5232c4805402d836200b412c81c90faa01340dd8163043e097445e904b2721058e31d81630ec60e8c0bc815706163514bbf90c50d7a09cc11a98170f5a1ba43778ddd2556090c06482750d7e34aa13ad2ed19e217bc2b488a7096a480a139d79720c5097610f88bb1f963b520ddcdc30c762214c4a981b042e1ec42fa93f3077900b612c81b103921f54026825d037611bc11587630c7609cca6084a9005a605475086ef1c2d09ce3b1863b074605e406187ad0d9651049ce42719f662fda12ec6411b86013457684f7145509660d881c90c761f5402691a709da0974bc1825908de1af43208dc315da0596197816484bb07240d8863b033203dc2fb91a7009a13b43ea8641037611bc6e18aed01861eb43658c69273909660cc91350bee05bc426898a84670d0c3d441b1832206c2115ca8d169a49045fb421d87aa19040e28372842f1af4100c32f1c2907a61638e16838b084c6e341b1810a2cd20d5d88104f2150a07bc5f701ed02160d580851f22143a0d5c79f010a01a40cec04d15f1058e11084a92b65046e64880da81f729d423c40f1858e348a061cd37205237b2042c04d010a00dc57c80f1010a080410b844901f6529c01b80c281f7021407883f1034208045a7887281e3021401b804d15f202140d084490f3e013407883f704021e040e58873250a3f8454c87a903421124026827927ae424481a83651fa61b9c5e78d3f007257e2078c085034211243cf804d04021e0422e84711f1a4f5c1e983650cb61b9c1158224810b1e7c026816303d202141f881c502c61e7c02680fb0686064408d844b043a06ac31c87811fc25dfc0788225044649bc23d848b045e0f241e6823f033a433c68290552f0e3ec49c140f181e25adc30c8f250df103ee3cf8191036217d407d41b18f3e058c04283f10236112c02681b10dfa093411a82210c225e1c1199764846b08d469f424da87a5e5cbc34235a97e606a119c38d04e108be1c682ec844b4b9c6f641b18f3e058c0e2808507e2046c3c0844b032206c407d422191a649ba0d8c8d1091616848a183c9079a4d042724165a8c252fca3140fb95ce0cb40a34085809a059457c816502c6190404283f701f62b741968478810b0714110834302ca058c3cf8085036208762f2975f28ed06c622581cb2f0e01343c081b10c721bf47b591fd287a08749c141b183e606c47238f6a844305940b1864101f62c0210fd0ef060508764578d3883e747f472841e983222b1c8748a62838b0714026816515f107160b1879f0322030ebaf80c2837701341e541658f3e06420b1c20108964e042fb94ed0d5a0fe40cc976c828f188c5738b190dc2546a093d4ad079d030e31180c281ef05d4b2040c382ca41ec4ec407f83a64ec2035c037166d018e0ca92de80c30664c4483c8809b049c03587d900fe01341a0806101861f543d48063157a32fc5988b9080c70134035834100c2030c03187d900fe03dc23981470d7a322448e8bbc828f086c04494eb1eee0efca7140c380d61f6403f814718862af40b18cbf2366240c42d80c3119a2ef2061c06300d601341a08061043606ec31d876329c6517c33187430186567c2fa808d0b7e0a649ab805909a506ee031821b00d601341a08061066206ec3d8935729f2023433080c28377003ca2d952e828f018c03587d900fe01341a0806101ee11cc3ea8c43197e322422c81bb0e0e0e1435e8325046a1acc0a341bb832a086c04482da828f3bdca588e8480c7049c035807f00c5049e03587d9166601fe035804d068201840dd87a900fe049c0e491a7028e07148de8a7a838b01ac0dd807f024e051c0e491a70389051e0e491a7009a0d0403087a90faa0bf2093c04d068201840dd87a915ae051c09394d514d103368dd932480ff01ac03f81e9019906ee03f806b03760724000862503d2469c0f982f9211e17bc53d41f383921f548d3800117323124a6c8ac283d300040f491b116b507a63ea8c26837707a409380cd03761904035804d14d22c2c56b85ef2366240c483885b216e2334a0e83852de62c820f4c8ed024d) (ReplayFast.packedGroup 6 0x5542e083b709aa071a030c78100ae0664abf87932f0e030c8d3863b0e2a33ac06640578bee60cc3e987930faa00dc8d3863b29da066402b84b700d601843e785510aae186c066809302a6031a049c7930c76186c8d3816f0f6a552c0568fd32bb2080c32d809321ed03363ea91a70f0206642fb8238812718ec29f849501f641ac0498029019a057c2c58a3702462bba0afc02915aa2bdc091c42f1a4103366a68af881272f746a68d210126162c21d8b68812710ec5b7406180ae0664c1985f729da00dc3ea80c30fa612dc03580cd0f2618ec030816f003e220caa585010c3602b40418203297a18ecc1980c300ae06642fb94ed006e1f543e984b700d60334030816f003e552c3c985010c3602b43db80838ebe1d6c3d88a450ce5018602b8199306617dca7680370faa030c3e984b700d6033431d86c3234e446c2e08cbb24361ec404197250b2e14b4049834b05d60182066c0370bee53b425b8793018618ecc19855d0aa615646d7947d014e5e7c88d92e524361d6c3d896d70ce60aac36b406ba4ce113c7f38fae80af030c2fb94ed033212ec02b941500d5031e7e9911a80d717dca7680c3097600343c091ff30661e4c31d81d92fbe1b54906806b0a0a19e42fb94ed018612ec00687930f0247fc0ec97df0daa18ec906806b0a0a1d6c10185330f6d01ae3c997df0f0217dca7680c309763edc0cc964523fe18ec36198330fa61f5401b91a70cd213ec36383651abe0f3c1fd979d00d662b403040af8c761d7cc2284950d2d01ae8d3863b07f6020c0618037033217dc00b806b015e429c17195d70dea1bac3d880fb1a96409c2f183e506ba080c04584d11ebe109a057c3fb07f20d2c00b80af0186469c31d83fb01060fe401b9171019a113c37587df0be20ba2057c0c3002e01ac8d3863b07f6020c1fc85f702462ad406686eb0ce60ba405780c7026e1ed43668f2e819b17dc31d80c307f62ad403583f9006e1df43ad874722361edc1db81b901f603348f6952082470fec1fc834a80d718ecb024017a34e18ec1fd808307f2030c0cc85f7002e0b8c174806b02460ee410783bc82470fec1fc81992d96115c09185f1201d048e05a899d000224f205ac029129901ae105863b0f021f4cb658ab51fb2403c099813701ee01ac05a8ce4802f006c00b863b07f200dc0cc85f702465b2c0af87df29da113ca2a86f50cda005c32f8505095e03ea0afc03703323ee432f863b0e021ec407d84d10405048e1fc83fb01ee17dc31d80c3156a19b4105865f234e020c01b8781024606e407d87df185a1c44672815f00522504382895082bf26ac3828998824f2604014893882471ec488d411b9afe2eb207bc965005224da066c63b0fbe3eec07d40c3810a17dc0cc91ee816b1c8438e8e751d56095468b4085819a030c042834b0169033606180850f06198c01b81990bee469c1fc80cd0f86049c44f40cdabb2227a061c199234e198c1fd8783047e0f3caec8cba810b1e0c33181990bee469c04283fb047e030c4d84085833217dc3c18663234e02141fc9135205e030eaec83ce810b469c31d8083016a17dc01b80852236486c05787b1019a030c89383450daa0ba2066d48f29da1f7a057c13322f902160b791a70c76020c32b803701ee03ec057948f01a203342de92ef010902be01b865701f6469c31d80830f06199c33281990bee127410187ab015e178c17484b92a9103ee31d87b10dea127410140f7868a02d2066d24d0f6d032606484fd224d030e09c9178816b1e0c3318661006e06642fb91a7016a41ac061902f079e47bc9c485e32e7e12e4c3d86670cca17dc31d939d1bda1a3410185c10f5e05bc87f40c3833217dc81783fb07f202d483580cd018634dca5a40c3806e02d41fd85f7033247bc9c487830bc612e406187ab019a00dc05a83f907f617dc0cc93890f06178c25c906b0cfa199c33286610c761e7c7af98ad003e05bc15785c11bda14b419a8b9d17d22bcc128857915ed033601b80b507f617dc0cc91ef27121e0c2f184b90f62030e83586570c76446c101816f037243dc44a8b9d018614d445898b88187199c3328d371a0a030a05ac7830cce19943318657033217dc8d3863b016a033488d820302de57642f191ef205e12e487b83cf26fe0fecaf082ea819b02d433094f90bee06643c1902f0cc6469c31d808307f60f3c06695d9033217dc3c185e3097247bc3338665006e18ec2e0921b0a4e4dfc0a99420819b17dc0cc902f07f61e0c1e780b50cc619848d382e723ea0aca05ac6f5006e06642fb863b016a0b5c3d8820323de588a05ac7b10dea06642fb863b2236080c8f78468815f17dc0cc867d015e1e0c333866523de178c30d921b097202b489d40858cc20acc174406b8422334a030c7b12b521d2c1a2932e806f18ec0cc9560805b021401683f7006e2f0c23c804d06322fd201bc02d07f20fc402686410faa00dc030800115da50dc5464061833a00de01683f107f20fdc01b8ae7063211e40164037839218ec02688850002087407d821708f2371c3d88179218a627c9d0402d805a01ac01b8343063e37d201bc1b1016a072431d806b006e013406680610246057c237988701ee18ec50990e311d2046caef81ee82bf01340e4816b0ec618942379815218a46c41204123836200b403580b5039200dc066863b009a))))) (q (q (q (ReplayFast.packedGroup 6 0x834104820f01aa035c06d8e55057e3b1c23880f78f623a5a06dc0d7130a0824207847106f1035e4c2820d0412083c75c8e4506d611c475e40d5809a00dc10682091bda5754106804d006e08249ce8ded0a6a26143d880c9b16e5bbc07a9896817318449f04089a85608a401d80f6803b0914c538b8100aa62946f68531028500360088073001a070200cc01d017200b406a85f700320d0cae6804d006e00b40448afd2ca610d415280c881130c5c00084e122c5006606a85f7003a02e401680d708060224288801881af18ec026803731024e749ee8ded005a573473c965300021eb40b196ec81ab02e40e48b00819311bc73d401d817200b40268037041a232c00c937516d60074bcb80d5011604cc09c812d055650f445880ad0192158c63997df05920724b2940d58016007405c820d01aa2c040e491f108e263040e040d5809a0074bcb88cb015a5f7c72b84710381033602688b0803b013405c802d041a00649ba8037003a033469b976f02750336026802d16d64dd405182af0cb2198435d8170803b013401b80b9005a083400c937501161af40b24019809a100c1a198a90112003400c801d26ad02fe80d95d90e8a1eda05ccc210fb20266601805780522c0200ed5752e9d0036005800d0171006614f97510531001e28380bf0dca1bf406d8d508007000c580802d0006001c00e8019166d00760ca804d006e11340fe93d708d60d7c94f8eba800f00b4585400380063e6428783ff2ace46740894003801600b400183ff06d2065400e912b283e001c59b401d809a0654c41802d00060ffc7cc8037003a015c7d5834720ce047a00ecf990a1e179c1b4804d006e19040038065166e3c9c42c4019a36624048908439009a00dc1a887ec800f00b458591b3120e42dc58c8b010b163e64992850e8007000c0ca83ff2d1a05cc28a800680272c2c8d98b36801700744e9894f01f2002c09789ca801703e4026801d002611ec005866b00321974037983101aa033408c401d803a272c3ec80f8803b253c07c802d000218943ea899312b6275cbab88870ad21c0c23e4013802600a44a74013803a004c04c847b0cd6197406b89a91386013401b81270dfe26d43eb897f1c8224941d980bf1aae35542cc8483135d049e00e80130cd6197437c88fc81af269c00e804d0cd6197400986f911fa26cc01b80990fae39041d9892301ae355c2cc89ac81f305444a740d788f626fc4d98923017e3462009c013003b253c01489cb0392269a009c1551c820cdc0aa80130a1e007407c8ca701ae00044e540d7809a002c00c80d5129600b449d890f01ae500c99240d788f611fc2b4858716a624fa00ec7d90027253c0aa815f133e05ac04c8d0d024e002c00e80291336035c0be8013027905ae04c85990379004e0b080290016004c4ca809100ce331a06bc02901323434093847b001600642fd95d3185a035c4cb8d271329057e000894e82ab253c3ea81518052269a09ec92b005224a2095c0e5085e0542093c90f0052246208cc6ff0231048e0e4805a823319ac00c82af018d03ee15780f7a7060b9c01b40cd813211ec23f97e2818f0ba469f8036817713ec3638538813b4e043ed408384a63a6a01bc083006e2be40148bdd013a043c3eb8bf2813b020c3cf967e81072be40148bdd005a000401b8bd917a22d340418a8d01762be40148bdd005a2f640008b4d0c4a02745fb8445110e5d5c392916281070f6c86e403795f200a45ee8083006e2fcc00081c90c4a2d3406391a70faa0b7454640c7805206445ee409d80521f545ee40938322469c0e4403797d2020c57c802917ba25ec4bc897d17b2024c01b8549018e287c3eb8bf7087244dc04e8e0f169a2a342368f5c813b05843c581d10bd218c48d98237087224041a991211f4e23c44468e8324021e9c360809d0e9e129c2ea40c780522f743eb8bf708720cac8b140ab8bd206240b08067215d024e0418af917b200a45ee8be92f4642048d9934881072be40148bdd01062fa404987d70a9225ec4be8b4d17ee1e2c284844927ae424c848947b151a185c05580370be601bc50f80672462333a055c0e1151a2fa457c86310b6205841998be51b1a05f401c80410a8214ec36c85a30b2a5d2450f8beb030a23ba049caf901062fa40148bdd0fae00a45ee8bf720ae2354a7e88ef2402055c1a787490601020e57c802917ba00b45f9406bae763df4b5940618af610c409586030c0256642e7925e80af369cbdc40378a1e2f740148af4802f1f543c980370f020664aa083fb01ee469c093820d0412005c02b982b0669015e4a680378faa030c8d3863b0bee53b43c0819900ae55fc030844f006e01ac3da85c12c6e13548be406b806e01843e787810332015cabf85f73066030c3e987d52a96029c0568083218a01ac04993610e960d2c980406b8bee53b402b863b3066030c01b80ad00c21f3c053954b0106080c26887810332134c3ea806b26c238bc715834b082501ae2fb94ed00ae18ecc1980c3006e02b403087cf014e552c041820309a21e040cc957f09aa04f201bc0610f9e1e040cc80572afe45a42fb983301861e4c01b863b29da5f7c36a806b201a552c0558503010619cc101874709aa0edc97140938126031c2b78d311649031e62c8029163d024e2bc81190b0a00a458d406b818618ec0cc85f702de) (q (ReplayFast.packedGroup 6 0x6406287d502a200b470090e3044e607202ed05d2a59000e00580b1001a013402e801d0dfa523c03984d700c601a403e800315c901f602689e7006d01ce006804d006e00b403e405d809a02c4006803700ba00b4039807d95ca279c5e04073801a17eca478e4b109a01f4042808912d9017604e800b009a003426b8195310604f41048813170214548ae80850bae01cc02e40b1801a1f5c058802d177902c6006831480d32bac0348bc0810b021405880c5801a2b9a058c00d009a00dc04e80c501ae07245df86e10161035e005804d006e17dc0cb86391a6e088440940c58322027402680370fca02c618f8ee6813b0034a478bc301135dc45d94085801600340268037068602140628089026607040b6801f0142028c04e818d1c9611bc3eb8b4520bd022600580c50a1e02141a1800d009a035c0ab816d003e022404e93b7291e392c70d979901622b8407b884115be15a42ce8f8509e62b8a058d48f276e0d0c006804d006e04443708d5101822e8c59f8441016104465da8bb10dc60304a9140b1809a00dc370846f1e450226026808b027204b408884fd011230e4058815f093d04461a1800d009a00dc1798e1681ef2ba45708adf0dbe520206bc343001a01348868119102208b434982690a1e0d0c006809b2a3a11bc3eb8b451e3d03160428343001a01bc753881709ad02160058343009a204c0428133038203140b7801f014604f2062c133038203dc04ec343012700341344085809a00dc1a188130ded020e02680370746534cad581631bd9007632f969e801b0214127804d001a14541ff801d206253145fc401d801a0ffc0428093003a020c680826f1b89020e00e8093010a09dc1368cc8803b024c00e846f010a00341ff81c12566613c28a824f009a00dc10488d3045a0e2c04181111d861a3c1e486bf028e1f64a47809d04ee09846748cf519de0e9c06b409d879202741318d071a0633fc1d680d6813b3a4474a844101ad024e00683ff010a024c74d8d0b04be3c3a049c01d08de021400683ff03824acc127804d018a020e1c596471701003600e8471001a021400e824f009a00dc409846f0126092c10980831e1e09ac6854083809a093c409809d065d0036005801d010a11c40e080f7256611bc026824f28920324006816b032e34143d18193079a44ac12286bd028e020a0b5c01d010a11c400681c1007201341279449006e0374c5780a30bee1f0c1228171040e020c78a816b19ad03de026948f00de62ba04ec08503820134bc18ec322264cf42d08a7721c600645fe86fd17a639745ad84410761024e12795e3003a01347ee803703520074238804d1fba42e43d890e30031021600e8471003a093c0268093148205cc042919101ed021600e81330272022c0498173010a2904127948f013a370401694a882e305c4136825682e3619471d4085948202140b841738116093c35e40859482093c6a78dc1009a00dca5494ab2d4618f4042892103660af20b8c24f009a464481394ab01073c3c0418e6681270074096808b0266093c026803701261f5c35e8171057639dc32b96f5295638cc6b4830d1bbd05c670b800b012601bc2fd87d9003a04e40458171083a093c237812d2a521afc32886130c1e523c099804d006e05cca2b80b1088244a411e80d682e7093c00e8133009a00dca6086f6828f05940e4809d8d663222049c04d006e007409986f70016093c00e804d1cee195ca559431026611bc03e820922e2022c18b94c1009a00dca2b809d0faa626c0498cca813b093c04e804d006e0c4c0498147166903dea558dc0811304cc424401d849e013404486bd011600740b595470b42051200ec04d003a03dc1ff824f0112423401b8d370146578c1574089803a03dc1ff824f009a4dd40444171849e0cbc0438164811303dc1ff824f009a00dc0b8808904ce022c0db8173065e084ca2c8e3a82e7399c5408ee482e3007407b83ff049e013401b946102e2225480a813a82e3093c04581c5065d05963598b1881130ac400ec24f01ee013401b808907f20072044c04d006e093c07b83ff01124e7406a816502d7409caa386bd096214d429894f282cb093c07b83ff009a022401b8e7928b2518a0aacedb02aa3bd20b1c04d266d03de026803701ee093c4098515045a1a3c40a80f7049e01344098515045a057e32c82ac82ab098474340f782aa093c02680f72d461bf4a478f471c6e570412340f78f661ec43d6804d01ee006428a839b022622c40058473049e013401b939d2cb644ac35e8e37077e0076a54801c81ef002c3d88473009a00dc1b48e9719c203dc8fb95d9273a4ed40cb87a282ab0134112803682a30da402d408786d2021a0a1cfd1018d04f6026981b006d04beb808c510aea317a093d72b2ef228f2017c681005e09b426093d50431047e6978d1f060e349208cc04d0dee00da06dc04d063e00da06bc6e30dc230d2064c0c9016b02d44d140d585c637b401b40c9809a00dc06a820d041e046433682090cbe032406b80db1caa0afc37c8ec681930834104804d006e4e746f6865f0cda035437f8535130a19c49fd80c8823303544c2804d006e19c41068209041e11bc6f6846d27f63a5a07cc04d006e19b410682090cbe1be46f640d581aa261407bc46f009a00dc10682091bda0824107846d01ed03564c2804d006e) (ReplayFast.packedGroup 6 0xad411840d381a600da065c0cb006d060e10d803682f30ad41a34173856a0aaa0b8c2b50df9037615a80dc82d70bac01b416385c200da0afc33f006d0556b91803682a31bd401b40d181a200da0a4c7cf1b0504e693781f2825b0a24148828f04f6093c1fe8da707ee0ad48fe8fcf08da04e4096414786a22c2209cce1507aa07742d88ccf07023b8473f848700920eb411d887c825b3b4477e82f51d1500ae0268037027204b49cd8693289a1d8c7e394b329760da43d88147029207a402680371a92234c22d91631da236847708cfb074e069c015887d1102194c4318e7f07d633b454a402b9dce19d40158ee5097a1af20a4c12d009a1a4ca5d8d22828f04b43d8804d0d2652eca59944d0ec63f1c9cd8139006e11bc16082cd079207046678d8d1c0e37641d581a704be29fa096c04d11a6051c347822d007e04b20a3c04d006e051ca5d8659266e20520a3c04d006e53041604139809a33cc469986f025b3e54067d2fd0a1d01d6026803700ea279c5334073819e01ca091c21b07e60e6208cce171b8e0b146fa4111904a5d9a005c00b26fd041e005941a8043002c01040fb8016330a07cc00b2fe503de00582f081e7002c21940d780163412062c00b101d030600580f28163002ca77409d801658ca04ac00b2449024e005965a8113002c98e408780164aaa042c00b2af9020e00588fe80ff002c938407d801651f2039c00b22e101be005923480d3002c98440638016474a02ec00b2291011600582428067002c339401f8016007a00cc7db001b1f6400680330e2e00641a1806f0006013402296a3204e5aec23881231c320174c31985880bb0a1c52093f729a50116022800d00661c5c1a186bd00ba168c797405d80661c5c02680372d5e0172022c00d00661c5c00c804d006e169484287d90dfa01140318caf1942632c3718d5880c71b847988c9f0ade32b2022c033210a1f6402680370dfa1c5c03186e10089018e02686fd0e2e00dc02ed8cb0df638d2022c7071e7900ce006834300de00cc842818280671f6400c800d068601bc2878003009a01140198bc51586327c0838c8e8067013401b89e7003300341a1804d166e0064019805d00c6167468687d90d7a059442086fd1ea211bc7a48447159e160456640638fb2003402e803300322cdc1a1804d10821bf438b86bd02ca1c1c7ab405d8066006459b800d068601bc02687d90d7a059402287170ee90116a9396f520062002019c00d06862b9a00ccb37001a0d0c037804d0b4a42143ec88410dfa060c38b80450e0e3d4a006c01900de00346d38ae7003201bc0068da7009a00dc01985a5210a060c3ec88410dfa0cb47798045964215bc593403380320594037800d1b4e1af402e8dfa80331f64037800d0a1e0064019806f1b4e000c5438bc707aa013401b846d010e2e7c1f88ba91f062d0c68687070e2e0c7c02240338006013401b803300c61bf42b895e480c701bc287816100660064001804d006e1bf402e8c9d01821b8c6d290cb1a8d01760268319006d00ce00c800d00de143c02e8161006501760018ac08067002c236806f1b4e421435e85a301f20f542878003009a00dc0198063165201a404a9171009601740a040698b46013401b80cf24da00d40d640638016421435e85a31b5605148b8805d8166458435f832d1b4500ce0378da7210a1af4001804d19e6516c73282668033003400c803300ba01bc2878003009a00dc5618c9f02c2030418c8da12196350a02ec06f1b4e013401b90850d7a0cb477286b3191d00ce0378da717890066037800d0a1e0f54026803700de369c001812307e21b8450d88ef11f2420440c8019065a3b9c37e96a3210a168c8138ee31dca1acc3908931186100665d3936515090036037850f000611cc006803300c6017400c8bc5009a00dc1968d6718920f84561405d8fb2330403187d900b9018e239841f0fb2000c0268069006d00ce00687d900de143c001806300e600cc59a4073809a56acb5d807300fa1a4c11694bb000a03ea03ec04d006e020c69b4073809a00dca2e939b055e37b2019c04d006e000c037850f0fb20034031807328b62b9c19686e1006600fc11686570d1e1a24124815480671f640378003009a00dc9fb8033007236ac2e94073809a0e8c469804d006e2b9c196953e80c705fc5738b0114d20f9c3f3400d88e6107c3ec806f0a1e000c0268037001a018c034c7a913ce411456287591735018e00687d900c63304239841f009a411401b406388e61f64006801900bb013401b849b188d006620f804d00ba00da006c00d166e013401b831f0e0e018c68680190e2e0a9475b406388e6107c3ec8b350e0e013401b831f00de143c00187890f7e241448388dd29b61cc43588b0b271a29a43bb85eb101a128c25f93bf16310036037850f0fb211cc20f804d006e1ea40068b3915b618a403f400d809a00dc18f8707001a0066026943d1dd10036383804d006e0c7c6ff87d9009a00dc18f96f5200636e2001c003068601340ef8036800703140018063003200343ea86250002106c5a08bc5110e11e4392975680c70064001800d034a052200cc00307fe0064031806f0ed6143c026948f0dfa003401b8b9f2d9e0bcc79f4063801a2ef200cc00307fe00343ec801915ca1f540a8400380c6000c3ec809280c7000c026906b234e))) (q (ReplayFast.packedGroup 6 0x5c943538fe2802b00bc024804d301e13e40188a4f0a6e14d400a85612e4a175c0e387c7043207cc067401580920134c07853508de1f5411281e3000a11c404f95db0436017400a80ce80630134002981a805f0124002804d00e2606c026847108de001402480310faa0714c078229149e14dc29a8d3300fe1f4430c81cb037e0da42838e131c22381c6e3802f1c2901fec0785e10f8a404c0fe822080e3077402640399bce38841848d648063012402681dd00620124026980f00460014238981b0a6214d43d88e1321c6043403880391f2a5d540e48a290afa3052038c7ad00920134c0785290c7a31d4050861a80631f6c011c049000a11c402686410fb21f5c03f8031044e078c0e280a5015a008c03885fb0be65ad4a69805a804707140118270815b190405182cf09be086c32c803d29c2534402d4023ad5e008a052c00508de11c4037947b007254bc02d407f809a01fcc078087a10a1654a938701136d01feacd82291fc6549a018c47108de001402487d90fae00c438b804d301e07146c99085045601fc01e803929c2021c05281df28f612445c740a5966a1b846c88d8b0d9e2762043d7550372092c580407f809a603c31a8d930e2e31d405080a5166a1b8479e821d149e14d430d80bb0f3900c638b804d02f200c42fd839700e201fcbbf81992a3a338cbb683c9029e007c051981a80ff4494bc0804d09be101409a827080e3566c31a85310ca1012602680050092347202ec01d038e06c40dc95af2fee0174a974049819a013400286f680472e1c5298a08800b008c02680051029009e262916d004e01c2011c0ad00fe09e4145828d0686093c002846f08e20134043823701be381c70a811f199e376428381891f0201246f38de904b614ac41f8deb0ff6131c0114189831245b443e883d0092096cc2041899bc237bc0b9c2ff1c41037e347803b04d9021e2388005015a1ec43d687d50fb201fc13c828b051a0d0c23780870a4a14ac026863d007e06b43478317077a037c24581732e2241bc7fe85430c36054c1b341738e2e384c08681c9137a3862086c27306b615f459240df8716070424f822f2fbe175c2a1815306ce3ff42af8e1304ba2782043c04d0c7a00fc0d6985b010d02b603f8343000a11bc05695a50f621ecc3d680df007f00fc0219413019d037e02698130d1e06f4931811e815b01fc1a1800504de0132043c5c7019d01fe026802b000a11bc40a8de51c1e08dc1824015a81e171a002c04d00fe01340bc828b000a4b1ca3582cd08de11c400a83c90a861f0c04380ad1b22299469640ad807e0e2c7ff4087809a11bc00a81df005a00141518317010e087c12086e30faa292c58f8c9b0e0e5c2a043c04d0fb20c8200ac005258e51ac1668e171a4611bc238804d0dc60eac5168b04800b01340da80150fb20034842863505aa05e41698005156e15041118269093d0056026801500ff0d0c0c84015809a005431c80de800b06d400281ba802b0634026846f02f20a2c104847105ee06dc0b980ad002a4acc03f9544802b013423782d302f20a2c166847102e607a40c4945d002a0f24086401582e6005417b86690cc206dc1048367071a08d404387da831b0634026410d88de11c418b83ab021a09744ef427386b627ea12ec84b04b909c65af8d8484df603c160426db01e31d429b80a11ebe1eb4109426b8fb205c2134c63301bf06d40db80df02e506ce02b8afe806300c401c81c0800b06cc002977c8487090c6e741e983d2099e0d586f684c31884adf425f8ae65c5ca46408f8616023a03fc65900fd045e2be811684bb11e4703424987f20922096c12d0099096e1308a26815f1bbc05742598aea4ada006c7d70019002600480c884af32640264163a73a058a089c11301910956ab380c884a715d4445406b81de1c2c035416b9a6e05aa128cb1102c22a7a126cd8918a5014627c863500a1043e1b4810e8497338474b817f029e4fe2124c3f51805023e9ef808f06ba3a5a123cdf504b6348a122c153073904e601483d71615024609c8b1080a301446df809080a3012c02841279f9622ec417889d2b26172490a4079848a01e409342458b0a162451e4079848a08ecb888078848b3164b88823b8476317c2be8a3c847716442bc8a3a825f04bc014823a8487374438e8dca84831b8c5be423d82de007a0ddc1bb0a8108de3478236847708ec5928575162d08ee2c58579162901fe33084fb00fd08e61f98452827300046354123856a04e201bc123006d050e15a8142800f0ad40034237856a400a00ec2b5003908d615a824c846716dc01b400b801600da026c04d006d08c6b588036845b0ad481b422b856a142a114c2b52d45089e15a8cdc844b0ad46544221856a356a10fc2b50fc9087615a86e684370ad49344219856a31a210bd643006d03ce079803684270ad46224211856a5552106c2b520d9081e15a919084070ad481541f3856a51020f7c2b5268d07a615a8bd683cf0ad443841e3856a61fa0efc2b528d1077615a94be838f0ad472341c5856a4a620d9c2b5036506fe15a953a837b0ad495141bb856a47f20dcc2b52d7506de15a9796836b0ad446541b1856a490a0d6c2b52b2106ae15a88b083530ad49da41a7856a57520ced551006d065e15a95468327538c01b4191856a53020c6c2b52879062615a929e830b) (q (ReplayFast.packedGroup 6 0x13c061817d0736028c0ad80f307c62fea027c1510fa60134005863d0bf6386cb2b817701620e5c842808700be013c2b486bd083e018c0148dc115cd018e126806b175a318463885e902b1011602680b4807f00240ab804d01b61d243b180910152358a019c0fd00d25602004c04d001201c40a880c7001e00fc005804d01a2002406980d5018600cc0c09007069617dc02680d10196054403a807707f60a0414a95b1008a16b425b80d92a85011605c8bdb1df20372019c151018e034c00780c3007e002c02680d10012032c31e83950ec21d741c79077082a00bc1cb80770bae02140228fc9053a1aa403180330fbe13ec0568aac808b054402680c701a2032c0228c2301b318f43d580ba808b486406e403f82a2031c004800f007e15a40268949019200440ab80d3019603640bb80db0e92484c02240db809a01c206cc0d3009a030c038d24d02a9011632a8944807f05440048011009a031c06880cb01fe00d64a480350b1600fc2c88f8f0d0900d610580d91bd500be0268151018e03441a580d4804f098c0134009805e1e543cb81510fa6013422b80c701a203541a5800f01a6032c31e80db0a5a002410780bf070e406ca25800b008a540434b961f2d6a0a5c959400982a2031c31e800f01b614b4017879701a601c400480c90302404401a80a681b71c04b2b96b4805f0544063800f01961ed4069863d02aa030c2919656801f0544007802f0fa6021a009c0db11462c44009846681b700a432a8a3f01b6201448081210b1e46d462a40db8c56067a06bc05b036500260a8804d018e034406a834b01a6032c1f98009032501c63e9804d08aa0ef2017c151018e034403f800f0fa601340a784570779003e0a6814f0296006c0078151018e034c06580d101aa013431e8507019a1e4c0aa96890a46186c29380d70202036c1a5824f00e22944140839509d203743c0802f07f61f3c0bf82430b6212247138e250e4e388a06ed36908a204bc70e4071809a01c402694fb09d204bc70940db8296053c026834b05060a4c038c07126d211445f140d7801e0ed2067c1b300ae000460040cd809a1f7a061d65d02f9020e38b8a3f2996008c2918e2e80131d8c06181990012020a061c34b01860f3c3c180b50139030e105823f013902a6462806a809735cc02580a9018d03061a486e1054a0c7c75781ab1dcd02ee2ee810503b244f2056c70d1901029e0bd80f50301028e331865b00c60552002c75b0ebe00ca001c00501b602b400180a7056237f4051804d28ce07bc12b86d11bfe38c438e8c2f0b4237e2053c005015a000c053804c800702b4002804d102a000c2988df51e22371c6f282df1c26109413f8130815b00140269811009a00140668e1701e237d2053c2b1023101d603a85f7072d02966b48d6d0e3635aa050c7c91075027e3e59648811f05a432a407f801e4f8c0cd40318c8201940148b0b02720d44018407d83a2074c565407582ea08f2039c139162101c6ad483ce8027004c437406b85a22cb202ec24d0d66046a02acd1b18dd012662d8029164100fe0868029047500ee21e8c70807310f455040358ebe1d6c061803280631084302402f81060f4a016c0bd0c5e0c449bd8483115100aea378fa32fc1008e2be858f18990076223806a80330db4afe4015913a153a006cb37000232fa001c04d000651ac0068005048d004e84080128007006400a804d040e06a40d38171001a00140b1868f00561ecc3d687b1006606f43648003302a00b4017818507fa0074011402f807e058a00ec04d302a058c0c2801d005e054c0a6839c805f058c026802f0a1e05f497e402f805e048a00ed491240a04ec14f8055003900be2eb85f50b4e03042b3402d809a00340d481a7040e058c34786c70065008e0d481a7040e058c34780330d9206f40a08145009600d40468185003a384cb5e89cc803b029c03e824503b1000e02680050006605200ac005009a05c410381a9034e00340b1868f005604b401981bd08e61ecc95d845e801b0134006803b01ba1a3c0508014801b0ac40268171301e000c10880050f661eb43d8820300190066135804c802b005436382131fde1eb4809400da016058cb5a800c802b1ecc29b8170801b058c026850f094254fc6a982b701cd0016026804903ba0054238846f003a00640028343009204cc018813d0f661eb4026800d1e160de4011819707622e7c10183a2804700342378005002a00740248137025204f401787170071003600a800d003a008cc4d802d272d00c600a801d0032001402687b13035008e00a8049025204cc238846f003a00641a18005009a51ec27f80310f62008a018c01d002a0124094846f03f61864309947b08e20064002804d02261edc03981a917f60ef200ec005003a01340ee8266803b0054002804d003a04dc68e401d8faa00541a18005009a007409e82291a66409c70a8e130e42386200ec005009a34740268471000a00541a18129041a1f54c0d959b003a08a4b928f8f01ae409c0e3808f06160802017c4f900b9008e5c78bf92fb50056024804d03ba0134024822503c60014238802f013e576c10d8031149e60747098015005a00042c8952f13e10056026804908e200bc04f821b002a0894aed822d03ce008c18b825d00e900be0268005009200bcc078015303613e4527805d8ac2) (ReplayFast.packedGroup 6 0x2f6c51f802301a607fc03392791a11007e15492008013000c0178033004e19542f495150c62001c601800900361af40714009800602d40ca85fb07265a3400484010182225c51f80770136060c2c7816d003e075c981973318c2012c07087091909009e001878b03a2001c0198039005e17cc3198045032a009cab0804d147e013cae98c611856129489f88910e1203a421a889b0d6600fc890801b013e410c20b91091d3a100404c404f8006572c0ab850d18b501360018633032a5584a4795cb02ee414468d8e16808b000c0228007009a343c51f404d800601140038c5b006634340038047800618346304045800600cc003968b147e0114bd18899005e163c71f859500a23422022c003000e00ccb458a3f005e019c54f4027889e06842fd80272fed00fe0a48d868067000c019403980061f4c019c0070121009e04f81fc800f00cc003879f0049001e0198029005e00e401f8b27000600a45078423008a17ec43a80072ba60f740138b20808b00a44fe8a691d9210345854007800600a421189fd016a1e7c2fd8875032a574c9818b21000e1b7c0138e1707aa01ccacb809b00ea06ccac2818328bd00fe014803913fa00bc89f942f114100e601780291a1a2c9c2528033007e2c2c01c948f164215d427993b90e121fcc2a3403f80523434593802f0342113cbfb81fd0aea108c04f864f006d00e60148a6900663434593802f08420f7c2ba80370b462c84bb993b8806f3c8401ac7cf0e123cca019c02900662cd43e98b32806700bc2118ea5065259da017c003049900ae2188959016e0ca42e5860325d5009e47d93b8804b000c3f0401b8006046a00cc3291f25004e00187dc8023000c0af8171291e1f82007c0030fbd002e0a1815e8013100470d400180020134004949f1c1d00260a880c701a20024000800b23a205543c3879501aa003c18b80d3019602cc026801107460e843ef83d5052a0fcc149820f20320d9c07b810901c23d54009801904a2319a00cc0d5062e00fa008c15123a2032404a81f8801f013410b800f00ae289460291f300fa44145aa400f99c20df41fd83608017002c1b4802f049e0134008803b00020544283879f001d0046005836902a200bc12780010a0e1e7c211800f9bce372470f84eb0429002e00781510f56000400480c701960344026863d0fbe190404c80110846002c7e980bb02120754b44401180b62c42007c009009a003c00887df0c824f6406b4011801e054406a802f00020024063804d006e0e64140801101a6013405a806e80232d845f1400f801e05443d587490002031c06980cb0166013431e820f00221d8c7078423114600e4633802b039a03dc03e40118e7e3f4c1028153227a1c5c291949f2c41003e31e8151018e034c3d580d500120004017800f041e024c02687df0bf65d2a007c00f08020e62007c04d2f02003c1fd93690132002e1ab8db2800300240a880c701a2006400d80110f26113c000952f03aa5a2403f4001803200443c981550eba1d840268151018e006c00483892422000405a80330015000600887d302a2031c068804d0032035400d834b080200243c98155071248441408293049e29443e7975b22821f3406980cb0c7a0094013925b0016252400080a5128203a4486402782065d6425986af013900963e685ad259617fc5ed802501425d6407c402583ee00d404a4011801200640a880d5018e034400d80cd2d86034c0268087210a401403f802704aa0e641d1952f00160efc1e187ab25960e94008975b01120d2c35082970d32068c0fa80830052364c71a8e291ba237840128cd8804f013411c834a804b19ec012401b8c7a01340a88019018e032c068802708ae1e4c3e780ad02aa02ec31e92b9227a12d40ec801b0139009e02681510032035406380d1004e115c026807d200a107c18b80d1016605443e9879300f245040228047147a27d44c894d6808f107c4c89614808b0c5c0268a0515964024569862b13225f4a013c0d5200a013406380b30052009c5028045020a04d405240458052013406a8a05200a041409a94fb1ab9009e014841f13fa00a418b81d3164e15f41f4401980120064026912f009a1f7c3c98155013260749ec83b72f7900660268099009a054406380d501a2002401387df010e01fc064800b008a011c00c8fd30495011e026802701a205443ef808700fe123c9ec4045813617ec96e900e804f01343e98793089e033c0aa97bd27b10046bad80110112628c013403f805227f459b8b191616328c53440278972178c02c86ae801f006404c40098c7a00fc0a880bf009a002406380d5001e009c06780d303024044064800b01a200bc0228029019a1e4c00b803102aa30a40a3875b0eaa1fe43e68fd90502014c2324045809a0242013c0c90016011c06990110302032c026863d0132595c29680a70eb6009c03a8dc2804f034c31e96570bee032c0648095015e4214af7852d02a21f4c043804d034a0344c0c84290fa6013406580d3019202542838f1d0e2e114c0318453299600ec7518d131e86009c7a5403f8012003c0a880c701a6032c068804d007e1f4c02280950016013c1ca91d10146201c0be92a702b617cc24580f30a5a12e48178fb90f061a9490c845300c628fca6580231d5205cc76740638052108c6c98e20809f002c06580d3012a)))) (q (q (ReplayFast.packedGroup 6 0x28fc588803d18e2532c3c480410c82523c08780270e020924035912b03b600ba020c003162200cc0488fe4807b000c01d81a500420e940f08039007e2c4401e803301222dc4077843b262a20ac7e5904b224223c445d8f6904c900f60018039007e00b451f948f1eda295c0138d1b00362dc419280ef221d00ee001802103c200e401f802d147e2c4454f803d0076004c0208b71039e03bc33f8c63105620bc013904b113a22e412c8c03005e0234739815f01a2060c0ce813f1a22058a020d1e31f76002201ec003007900ee001801b153e00e401f803b004e1c24192908504a600ba01dc003153e000c01081e1007200fc588870100d600ec017856b111100ee0018039007e00b451f8b111f7600ec6318b708077000c01c803f1622478c3c58c710076074430e402180060084021804516e2011c0208012808f000c0f080270072011c588404580062a7c01c803f162201146318026808b000c5888a9f007200fc33f882f113a07840778259005e32d40018b11153e30ac220875900d5010e0018a9f007b00e401f8b11006602443b98b708043000c6158039007e00b451f8b11016a0084019809116e203bc2209131024e009c4a1806b16f660bc0174021800630ac0f08039007e00b451f80b50e02523c0358027007a010c5b88021180615bc0254043800600e401f8b11039e063c220936a807b00e401f88f3005d00e6001802d147e2c440248b71007200f4021859d008a2a7ca4780272cae18dc0f0804b009a30ac220804f01c2025c7b8882a809f000c2ce96570c6e183ca4785b10aca493c2b0802f094617a424192fb18e21f3c02a8f4109323d12026c00318061674a4785fb0b620664124949922564924794802e809716c41b487530ed63cd2022c003005a28fc021859d007a2c440248b71039e061c9878161105620b48258fa721b25f844188e590166120402f9627005e4dec01386352181010e0018033007201245b88b11007a179c4148c2b008600bc0228a9f264a22f4825804b049210ec73e818b11763f2c98a80ed01d6073c31590e7117e473c0168a3f1342269402681670fc61fdc43083ed009e009c241806d11cd013e2cb8f0c809b000c588803300922dc421d81ec809718ac2d8808f2161011699288bf21b222f47d385e70c56061cc308d791062396417d830f098a070a021c003006600e40248b71162200f42f3882918564c9445d905718e210ec00184af30c20cec54f403d800600e40248b71005a28fc58880b500d600f4017804b0066008c3128649185622ec02280428047000c0168a3f16221104011404b8006012c03540458b3612bc022878101f501162fa808124c100f6001806b007201245b8802d147e2c4401e8a9f2c1e00cc2f688291856011400b8024808b000c0168a3f2c1e00cc2f680391622189432288bb00922dc4021d05718e100f6001803900922dc4588804b006618944644039800601245b8802d147e2c4401c802f007a010c2c08027291e2a7c022806b0fa6367c0f04045800600b451f948f153e2c4421d93bb00f620ac26180448087000c01e804916e200b451f8b1118e2010c013948f16622a7a021c0390b0200ba01ec039005e162c0194039800615a40248b71005a28fc58880b5095e00f401986250b0a009c7c7971101c235e454f80390bfa022c28b8b7b117622f4273869d00d63f2c7d384810d0e179c89885b90d7626ec615403d800617e40248b71005a28fc588804b00d600f402686352c7230fc02f8e53153d00f60018569005a28fc7dd800b8bf212bc04084e7008600f4246849323da55bc307863725c2233ca43800b02d50136001802d1f7628fa025c003005a583c51f4049800600b451f8d0d012100b6001802d01222dc45888033009243c4017404980060124016809116e2039458880330c4a12bc4bb8d7918562a7c19d87de8093000c016809116e200cc588803f0e1211d2022cfa7106100b60018b11005a00fc02288e3004d0116001802d007e4214017913f177215dc450889d0d662a7c419880b120a006c2fd811700be01145b893191b2a30aa022c0030012386c63883fb236630aa016c003021600b40138635210a1654b2b802f00a23e7454f402d80062c4405e85070216162401685f92a561664257860f1a5249ec2b0402d800616240858897162202f4017802d153e3b2c0d7880316e24204004811c805b000c016806b162219040228b7100121f748d3805a808b000cc1a8b10805b000c58880bd005e162408588970a0e02d42d887c1005a1fc42c1864f02ae023c00d8a9f180639ac0628b711c9a30aa020d085001100fe001888f164d00e60018029016a42741308f691d4a28fc013806b16f600ba019c0031add009e00180488047000c01480b5039e3d947e588bb1d4a09848c59323005e316c54f8b7b00d50026001800700122c4200fc7cf0f920d32004c0030072001c637800303a2001c019802f0c62009c32a85e90012545454f8c0302c2007c3a48023185602ac51f8d0d18c214742ba86350b4636d401f88ef11f221b441288ab09e207949958830807f000c3c587a72e3a1b64068823304622044020840b27ed008e0018033004e19540048007153e18c43c581d10342113c08888f927721e9cb8e8c5b0db2321c01184811062209c4564023800600bc11990a30a7a) (q (ReplayFast.packedGroup 5 0xd2c010802913fa0c9c002800d007e009c2c4801b1bf2166435e81651bf5005600186bd00ba3d347a8400bac1e16742fd800b183d004e8da8003001a00fc0ca9303000a004c31b96570ad230b401785fb2ba6009c0108029166e1c1c2188329016a240448289091f4e237488c815d003603140d9801500d65584ae5807502de0fec0839788802b4dec313837b08c100160198021005200940028ad70006074c0108029065200ac08a8f7308562cdc534861f1616005c03540058066000c006803f004200a405a802b27862cdc43b8009216e09847b4802700d65c44862870f0e1a0012006c021001a0054019842f01de15e4384970303e25294b8485d10c125d1200ac019001a0054013859f16ce00ba00ac0210052005400680ef198a2db200ac021005200540064019804200a40068019002b364c59b801d0c16005200cc00300460084014800d01de1f4c3e781e1065233140138019004200342178f208047000c38487d303c238bc0108029001a03bc6628027065200662be89fd291e003e08a8a68801b1c24010802915ae008c007800d006600642d08027004255341304019800600840148329004a15a400680330a8a01942d580e90c7a01844708b3700321e4c36c87b70e9200b445d88bd118e22647d3880b0ef2048427880b30a82120424595c900d500b6001802100523d8c7b48a6900d6005c8d380310365003e011800f006600842118579006d00360198021005e001c2b985ed001a10c412f92290c95008e010802915ae008c01a856f0aea00b201ac54500720384a94803517c100e600180210072002484287d3004e33140f040398a8a2f82016c02f210a009a011c021005215a4016802313fa03a4be793c7005e167c013402d913a2414010802915ae008c01c859f000e00b201cc021005227f40138021005203a46628b35113a24143e9802da36a2cda011c02100522b5c2d285a3005e001c01398d1166d00860018b11005a28fc01c803f0042008c5b880910b4a168c0048027190631c2011c039007e1c240018039007e03bc58881cf004215a40168a3f004600cc2d285a3005e009c65993af18c622646158a9f11ae3db40ae801a8047073c312970303d617342e893590c8900860018039007e2c440118c7129960084048803b16e1008600180390046532c010803f005a28fc31b8fbb0e2e1d5c017403b839e0056077801d12160494303882f0b9e0052011c0210fa6000c019809116e200ec0118c2a8077000c01c803f01222dc4077803300422c442bc8709007635e40358017153d00ee2f38f69247622ec2e892528043000c010803b0332078401c803f005a) (ReplayFast.packedGroup 3 0x1c010802915ae00240098b36800f008401489fd2abe0082000c017004200a44fe8005001a00fc00094450032001caaf8ad68033000c3ee80050c6e595a000c003003a00641a48017049e008401489fd064e00143588a51052e386c56b8001004e006c00180050fa61fac0f04001800600740108029001a00fc0028019002e0a5c127834914a2386c56b842f0c6a13e4000801f1e410006001828d004200a459b87dd00021c1c5a88e2e803b008401489fd000a17ec006803f0b12574c0134019800a17ec006803f2ba6006200dcb3720ae43b200cc021005227f419380270b1237e200bc0050bf6003401f95d30006))) (q (ReplayFast.packedGroup 2 0x17e4a958e2d0c1e565c341806925c1002e002800d007e0084014800713fa000453490850b2a00bc0288f9c800f00840148329001a00fc0028d0d15ae003c000c003000a003401f80210002523c2ce960f004e01acb2b863700160ca40f0802f0dbe16042418e2d1bf2004400a4001801a00fc00280010b32) (q (ReplayFast.packedGroup 1 0x1c4fe800b004e1624194800114d2000c017800900ce04ac56b40038006002c01380050fa6078436f80210052001c4fe8589001a00fc05a8599095e) (ReplayFast.packedGroup 0 0x4200a40008b3728f20082000c0210052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37911 : (runProg 6 (evenMask 217) (s37911,get4 s37911 0) p37911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h56 h60 h64 h78 h80 h87 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s37911 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4768,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1453,Z5612,Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3637,Z180,Z180⟩,⟨Z1020,Z4946,Z1020,Z1020⟩,⟨Z1731,Z5802,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7504,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R u23 Z1160 23),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1931 109),(R (R Z6839 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2786 u120 120),(R (R Z7700 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4430,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1329 u30 30),Z5290,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u56 Z2061 56),Z7129,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z923,Z4811,Z923,Z923⟩,⟨(R u29 Z1573 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2331 45),(R (R Z7374 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1041,Z5020,Z1041,Z1041⟩,⟨Z1782,Z5837,Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z7541,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4039 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1206 23),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1970,(R (R Z6920 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u56 Z2846 56),(R (R Z7770 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4577 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1358 u94 94),Z5351,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2088,(R (R Z7229 u30 30) u94 94),Z2088,Z2088⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,Z4868,Z972,Z972⟩,⟨(R u23 Z1589 23),Z5697,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2435,Z7408,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨Z1105,(R (R Z5054 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1849,(R (R Z5872 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2687 49),(R (R Z7598 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4162 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1241,(R (R Z5205 u60 60) u124 124),Z1241,Z1241⟩,⟨Z1994,Z6967,Z1994,Z1994⟩,⟨(R u113 Z2930 113),Z7797,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4686,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1398,Z5411,Z1398,Z1398⟩,⟨(R Z2203 u105 105),(R (R Z7293 u16 16) u80 80),(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨Z146,Z3581,Z146,Z146⟩,⟨Z998,(R Z4904 u78 78),Z998,Z998⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5771 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨(R Z1142 u94 94),(R Z5080 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1880,Z6785,Z1880,Z1880⟩,⟨(R u56 Z2749 56),(R (R Z7653 u30 30) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z472,Z4262,Z472,Z472⟩,⟨(R Z1302 u93 93),Z5248,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2044 u111 111),(R (R Z7056 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2990⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4742,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1421,Z5481,Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R (R Z7317 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1463 u124 124),(R (R Z5622 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z7356 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z184,Z3653,Z184,Z184⟩,⟨Z1026,Z4951,Z1026,Z1026⟩,⟨Z1756,(R (R Z5808 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7512,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3886,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1164 23),(R Z5133 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1946,(R (R Z6850 u30 30) u94 94),Z1946,Z1946⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7709,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4468,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨(R u56 Z2065 56),Z7149,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z4833,Z930,Z930⟩,⟨(R u23 Z1577 23),Z5667,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2335 45),(R (R Z7380 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3712,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z5029,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u43 Z1793 43),Z5846,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2614 113),Z7554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z382,(R Z4052 u78 78),Z382,Z382⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5177 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1979,(R (R Z6926 u16 16) u80 80),Z1979,Z1979⟩,⟨(R u56 Z2853 56),(R (R Z7776 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,Z5361,Z1362,Z1362⟩,⟨(R Z2098 u120 120),Z7238,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z4876,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1604,(R (R Z5706 u60 60) u124 124),Z1604,Z1604⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7424,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1114,(R Z5061 u78 78),Z1114,Z1114⟩,⟨Z1858,(R (R Z6764 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z429 u41 41),(R Z4170 u78 78),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5214,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2018 u47 47),(R (R Z6992 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2946,Z7808,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4699 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1407,Z5431,Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R (R Z7299 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z160,Z3595,Z160,Z160⟩,⟨Z1002,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5778,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3861,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1146 u94 94),(R Z5086 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1886,Z6795,Z1886,Z1886⟩,⟨Z2768,(R (R Z7657 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z478,(R (R Z4302 u60 60) u124 124),Z478,Z478⟩,⟨Z1307,Z5268,Z1307,Z1307⟩,⟨Z2049,(R (R Z7063 u16 16) u80 80),Z2049,Z2049⟩,(R Z2994 u124 124)⟩,⟨⟨Z724,(R (R Z4748 u60 60) u124 124),Z724,Z724⟩,⟨Z1430,Z5487,Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R (R Z7325 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4790,Z883,Z883⟩,⟨(R u29 Z1484 29),Z5630,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 Z2316 109),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3671,Z189,Z189⟩,⟨Z1030,(R (R Z4988 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1772,Z5818,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z7523,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3990,Z359,Z359⟩,⟨(R u23 Z1170 23),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1956,Z6858,Z1956,Z1956⟩,⟨(R Z2834 u120 120),(R (R Z7737 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4503 u60 60) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1347,(R (R Z5304 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u56 Z2069 56),(R (R Z7184 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,Z4844,Z934,Z934⟩,⟨(R u23 Z1581 23),(R (R Z5677 u60 60) u124 124),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2339 45),(R (R Z7388 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨(R Z1093 u93 93),(R (R Z5039 u60 60) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z1818 107),(R (R Z5854 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7570,Z2628,Z2628⟩⟩,⟨⟨Z389,(R (R Z4112 u60 60) u124 124),Z389,Z389⟩,⟨(R u56 Z1216 56),(R Z5182 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1985,(R (R Z6930 u16 16) u80 80),Z1985,Z1985⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7783 u30 30) u94 94),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4639 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,Z5388,Z1382,Z1382⟩,⟨Z2155,Z7255,Z2155,Z2155⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z4886 u60 60) u124 124),Z990,Z990⟩,⟨(R (R Z1619 u87 87) u93 93),Z5756,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7430,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z289,Z3794,Z289,Z289⟩,⟨Z1125,(R Z5066 u78 78),Z1125,Z1125⟩,⟨Z1864,(R (R Z6771 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z7634 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4186 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z5221,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2028,(R (R Z7005 u30 30) u94 94),Z2028,Z2028⟩,⟨Z2964,Z7833,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4722 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,(R (R Z5440 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R (R Z7304 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨Z165,Z3615,Z165,Z165⟩,⟨Z1006,Z4922,Z1006,Z1006⟩,⟨(R u128 Z1669 128),(R (R Z5787 u60 60) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2519 113),Z7465,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨(R u23 Z1151 23),(R Z5094 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1890,Z6800,Z1890,Z1890⟩,⟨Z2778,Z7673,Z2778,Z2778⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨Z1315,(R (R Z5274 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2053,Z7074,Z2053,Z2053⟩,Z2999⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4755 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1440,(R (R Z5496 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u43 Z2251 43),(R (R Z7332 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z4798,Z907,Z907⟩,⟨(R (R u29 Z1490 29) u30 30),Z5636,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨Z1036,Z5000,Z1036,Z1036⟩,⟨Z1778,Z5830,Z1778,Z1778⟩,⟨Z2575,(R (R Z7531 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z366,Z4012,Z366,Z366⟩,⟨(R u23 Z1202 23),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1965,Z6875,Z1965,Z1965⟩,⟨(R (R Z2838 u87 87) u120 120),Z7749,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4562,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1354 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2080,Z7192,Z2080,Z2080⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z954 23),Z4860,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u29 Z1585 29),Z5691,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2360 109),Z7401,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z258,Z3756,Z258,Z258⟩,⟨Z1098,Z5045,Z1098,Z1098⟩,⟨(R u107 Z1830 107),(R (R Z5861 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7579 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z398,(R Z4138 u78 78),Z398,Z398⟩,⟨(R u56 Z1220 56),(R Z5192 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1990,Z6942,Z1990,Z1990⟩,⟨(R u49 Z2902 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,(R (R Z4681 u60 60) u124 124),Z605,Z605⟩,⟨Z1393,(R (R Z5405 u60 60) u124 124),Z1393,Z1393⟩,⟨(R Z2177 u41 41),(R (R Z7262 u30 30) u94 94),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,(R (R Z4895 u60 60) u124 124),Z994,Z994⟩,⟨(R (R Z1624 u87 87) u93 93),Z5763,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3827,Z296,Z296⟩,⟨Z1133,(R Z5071 u78 78),Z1133,Z1133⟩,⟨Z1873,(R (R Z6776 u16 16) u80 80),Z1873,Z1873⟩,⟨Z2734,Z7647,Z2734,Z2734⟩⟩,⟨⟨Z460,(R (R Z4243 u60 60) u124 124),Z460,Z460⟩,⟨Z1284,Z5240,Z1284,Z1284⟩,⟨Z2035,Z7031,Z2035,Z2035⟩,(R Z2972 u60 60)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4733 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1415,(R (R Z5451 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u107 Z2229 107),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z176,Z3619,Z176,Z176⟩,⟨Z1016,Z4931,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5796,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,⟨(R u23 Z1155 23),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1918 109),Z6819,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2782 u120 120),(R (R Z7688 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z505,(R (R Z4357 u60 60) u124 124),Z505,Z505⟩,⟨Z1322,Z5284,Z1322,Z1322⟩,⟨(R u56 Z2057 56),(R (R Z7109 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3019 43)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4761 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1445,Z5508,Z1445,Z1445⟩,⟨(R u107 Z2273 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4771,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1456,(R (R Z5614 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2300 45),(R (R Z7345 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,⟨Z1021,Z4947,Z1021,Z1021⟩,⟨Z1742,(R (R Z5804 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7506,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3883,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1161 23),(R Z5125 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1936 109),Z6840,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2787,(R (R Z7701 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),Z4450,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1330 u30 30),Z5291,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2062,(R (R Z7137 u30 30) u94 94),Z2062,Z2062⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z4812,Z924,Z924⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5646,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2332 45),(R (R Z7377 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5022,Z1042,Z1042⟩,⟨Z1784,(R (R Z5840 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z7543,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4040 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1207 23),(R Z5170 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1973,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z1973,Z1973⟩,⟨(R u56 Z2847 56),(R (R Z7772 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4578 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1359 u94 94),Z5355,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2090,Z7233,Z2090,Z2090⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z4869,Z982,Z982⟩,⟨(R u23 Z1590 23),(R (R Z5699 u60 60) u124 124),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7411,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1107,(R (R Z5055 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1850,(R (R Z6715 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z7599 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4164 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1244,Z5206,Z1244,Z1244⟩,⟨Z1995,(R (R Z6973 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u113 Z2934 113),Z7800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4688,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1399,(R (R Z5415 u60 60) u124 124),Z1399,Z1399⟩,⟨(R Z2204 u105 105),(R (R Z7295 u16 16) u80 80),(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨Z152,Z3585,Z152,Z152⟩,⟨Z999,(R Z4906 u78 78),Z999,Z999⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5774,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z307,Z3842,Z307,Z307⟩,⟨(R Z1143 u94 94),(R Z5081 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,Z6788,Z1882,Z1882⟩,⟨(R u56 Z2750 56),(R (R Z7654 u30 30) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z475,Z4266,Z475,Z475⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨(R Z2046 u111 111),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2991⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4743,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1424,Z5483,Z1424,Z1424⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7320 u16 16) u80 80),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4783,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1464 u124 124),Z5624,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2311 45),(R (R Z7357 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z1027,Z4953,Z1027,Z1027⟩,⟨Z1768,Z5810,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R (R Z7513 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,(R (R Z3962 u60 60) u124 124),Z353,Z353⟩,⟨(R u23 Z1166 23),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1947,(R (R Z6851 u30 30) u94 94),Z1947,Z1947⟩,⟨(R u23 Z2807 23),(R (R Z7733 u30 30) u94 94),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 Z525 43),Z4494,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1341,(R (R Z5300 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u56 Z2066 56),Z7167,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,(R (R Z4835 u60 60) u124 124),Z931,Z931⟩,⟨Z1578,(R (R Z5669 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2336 45),(R (R Z7383 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3713,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5033 u60 60) u124 124),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z1801 43),(R (R Z5850 u60 60) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),Z7557,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z4084,Z383,Z383⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5178 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1981,(R (R Z6927 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u56 Z2856 56),(R (R Z7777 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4586,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,Z5362,Z1365,Z1365⟩,⟨(R Z2099 u120 120),(R (R Z7239 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,Z4878,Z986,Z986⟩,⟨Z1605,Z5707,Z1605,Z1605⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7425 u30 30) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z283,Z3769,Z283,Z283⟩,⟨(R Z1119 u30 30),(R Z5063 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1859,(R (R Z6767 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4172 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5217,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2020 u47 47),(R (R Z7001 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2952,Z7809,Z2952,Z2952⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4700 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1408,Z5435,Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R (R Z7301 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z161,Z3596,Z161,Z161⟩,⟨Z1003,(R Z4919 u78 78),Z1003,Z1003⟩,⟨Z1656,(R (R Z5780 u60 60) u124 124),Z1656,Z1656⟩,⟨(R u113 Z2516 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3866,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1147 u94 94),(R Z5087 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1887,Z6796,Z1887,Z1887⟩,⟨Z2769,(R (R Z7658 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z483,(R (R Z4304 u60 60) u124 124),Z483,Z483⟩,⟨Z1309,Z5270,Z1309,Z1309⟩,⟨Z2050,(R (R Z7064 u16 16) u80 80),Z2050,Z2050⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4749,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1434,(R (R Z5491 u60 60) u124 124),Z1434,Z1434⟩,⟨(R u43 Z2246 43),(R (R Z7326 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4793,Z894,Z894⟩,⟨(R (R u29 Z1487 29) u30 30),Z5631,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2317 109),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z190,Z3672,Z190,Z190⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨Z1773,(R (R Z5820 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z7526,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3992,Z360,Z360⟩,⟨(R u23 Z1172 23),(R Z5156 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1959,Z6860,Z1959,Z1959⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7738 u30 30) u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4504 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1348,Z5305,Z1348,Z1348⟩,⟨Z2076,(R (R Z7185 u16 16) u80 80),Z2076,Z2076⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z4846 u60 60) u124 124),Z936,Z936⟩,⟨Z1582,(R (R Z5684 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R (R Z7389 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R (R Z1094 u87 87) u93 93),Z5040,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z1819 107),Z5855,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2647 56),Z7573,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z391,Z4116,Z391,Z391⟩,⟨(R u56 Z1217 56),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1986,Z6933,Z1986,Z1986⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7784 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4640 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R (R Z5394 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2171,(R (R Z7257 u30 30) u94 94),Z2171,Z2171⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,Z4887,Z991,Z991⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5758 u60 60) u124 124),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2496 49),Z7434,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3813,Z292,Z292⟩,⟨Z1127,(R Z5067 u78 78),Z1127,Z1127⟩,⟨Z1866,(R (R Z6773 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z7637,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4188 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1267 29),Z5235,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2029,(R (R Z7006 u30 30) u94 94),Z2029,Z2029⟩,⟨Z2965,Z7837,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4724 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R (R Z7307 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z172,Z3616,Z172,Z172⟩,⟨Z1007,Z4925,Z1007,Z1007⟩,⟨(R (R Z1672 u80 80) u94 94),Z5789,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2521 113),Z7474,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨(R u23 Z1152 23),(R Z5095 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z1892 45),Z6801,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2779,Z7674,Z2779,Z2779⟩⟩,⟨⟨Z499,Z4338,Z499,Z499⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2054,(R (R Z7086 u30 30) u94 94),Z2054,Z2054⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z750 u47 47),(R Z4756 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1441,(R (R Z5500 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u107 Z2269 107),(R (R Z7333 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4805,Z920,Z920⟩,⟨(R (R u29 Z1491 29) u30 30),Z5637,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1037,Z5001,Z1037,Z1037⟩,⟨Z1779,Z5831,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z7534 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z4018,Z369,Z369⟩,⟨(R u23 Z1203 23),(R Z5165 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1966,(R (R Z6885 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u56 Z2841 56),Z7759,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1355 u94 94),Z5312,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2082,(R (R Z7193 u30 30) u94 94),Z2082,Z2082⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z4861,Z960,Z960⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5693,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2361 109),(R (R Z7402 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z261,Z3758,Z261,Z261⟩,⟨Z1099,Z5046,Z1099,Z1099⟩,⟨Z1833,Z5862,Z1833,Z1833⟩,⟨(R (R Z2676 u120 120) u124 124),Z7580,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4144 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1221 56),Z5196,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1991,Z6953,Z1991,Z1991⟩,⟨(R u113 Z2921 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,(R (R Z4682 u60 60) u124 124),Z606,Z606⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨(R Z2178 u41 41),(R (R Z7263 u30 30) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z4897,Z995,Z995⟩,⟨Z1625,(R (R Z5765 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z7448,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3828,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,(R Z5072 u78 78),Z1134,Z1134⟩,⟨Z1875,Z6779,Z1875,Z1875⟩,⟨(R u56 Z2736 56),Z7648,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z465,(R (R Z4244 u60 60) u124 124),Z465,Z465⟩,⟨Z1290,(R (R Z5244 u60 60) u124 124),Z1290,Z1290⟩,⟨Z2038,Z7032,Z2038,Z2038⟩,Z2978⟩,⟨⟨Z676,Z4734,Z676,Z676⟩,⟨Z1416,Z5452,Z1416,Z1416⟩,⟨(R u107 Z2230 107),(R (R Z7312 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z177,Z3620,Z177,Z177⟩,⟨Z1017,(R (R Z4934 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5797,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7493,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z341,Z3879,Z341,Z341⟩,⟨(R u23 Z1156 23),(R Z5101 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1924 109),(R (R Z6820 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2783 u120 120),Z7695,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4358 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,Z5285,Z1323,Z1323⟩,⟨Z2058,Z7110,Z2058,Z2058⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4763 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨(R u107 Z2275 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4774,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1461 u124 124),Z5616,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7347 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨Z1022,(R (R Z4949 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1754,Z5805,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7507,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3884,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5130 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1939,Z6843,Z1939,Z1939⟩,⟨(R u56 Z2795 56),(R (R Z7702 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z512,(R (R Z4458 u60 60) u124 124),Z512,Z512⟩,⟨Z1335,(R (R Z5295 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u56 Z2063 56),(R (R Z7141 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4828,Z926,Z926⟩,⟨(R u29 Z1575 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2333 45),(R (R Z7378 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5023,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u43 Z1789 43),Z5842,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4044,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5173 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1975,(R (R Z6924 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2850 56),(R (R Z7773 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z565,(R (R Z4579 u60 60) u124 124),Z565,Z565⟩,⟨Z1360,Z5358,Z1360,Z1360⟩,⟨Z2093,Z7234,Z2093,Z2093⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3536,Z87,Z87⟩,⟨(R Z983 u87 87),Z4870,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1591,Z5701,Z1591,Z1591⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7414 u30 30) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨Z1108,Z5056,Z1108,Z1108⟩,⟨Z1853,(R (R Z6732 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4166 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5207,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1996,Z6976,Z1996,Z1996⟩,⟨(R u113 Z2937 113),Z7804,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4697 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1403,(R (R Z5416 u60 60) u124 124),Z1403,Z1403⟩,⟨(R Z2205 u105 105),(R (R Z7297 u16 16) u80 80),(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨Z158,Z3589,Z158,Z158⟩,⟨Z1000,(R Z4913 u78 78),Z1000,Z1000⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5776 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3847,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1144,(R Z5083 u78 78),Z1144,Z1144⟩,⟨Z1884,Z6790,Z1884,Z1884⟩,⟨Z2754,(R (R Z7655 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R Z1305 u93 93),(R (R Z5255 u60 60) u124 124),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2047 u111 111),(R (R Z7060 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2992⟩,⟨⟨(R Z696 u30 30),Z4744,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1425,(R (R Z5485 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2242,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z2242,Z2242⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3401,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4787,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1465 u124 124),Z5625,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7358 u16 16) u80 80),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩⟩,⟨⟨Z186,Z3665,Z186,Z186⟩,⟨Z1028,(R (R Z4963 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1770,(R (R Z5814 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z7514,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,(R Z3978 u78 78),Z354,Z354⟩,⟨(R u23 Z1167 23),(R Z5136 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1950,(R (R Z6854 u30 30) u94 94),Z1950,Z1950⟩,⟨Z2827,(R (R Z7735 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4501 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1342,Z5301,Z1342,Z1342⟩,⟨Z2067,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z2067,Z2067⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z4841,Z932,Z932⟩,⟨Z1579,Z5670,Z1579,Z1579⟩,⟨(R u45 Z2337 45),(R (R Z7384 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3715,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5034,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u43 Z1804 43),(R (R Z5851 u60 60) u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2617 113),Z7558,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z385,(R (R Z4109 u60 60) u124 124),Z385,Z385⟩,⟨(R u56 Z1214 56),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1982,(R (R Z6928 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R (R Z7780 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4612 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(R (R Z5379 u60 60) u124 124),Z1371,Z1371⟩,⟨(R Z2100 u120 120),Z7246,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),(R (R Z4880 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1608,Z5754,Z1608,Z1608⟩,⟨(R u128 Z2475 128),Z7428,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z285,Z3773,Z285,Z285⟩,⟨Z1122,(R Z5064 u78 78),Z1122,Z1122⟩,⟨Z1862,(R (R Z6769 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2718 113),Z7609,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1253 u120 120),(R (R Z5219 u60 60) u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2021 u47 47),(R (R Z7003 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2956,Z7818,Z2956,Z2956⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨Z1409,Z5436,Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨Z1004,(R Z4920 u78 78),Z1004,Z1004⟩,⟨(R u128 Z1658 128),Z5781,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2517 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3868,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1149 23),(R Z5089 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1888,(R (R Z6797 u30 30) u94 94),Z1888,Z1888⟩,⟨Z2770,Z7664,Z2770,Z2770⟩⟩,⟨⟨Z488,Z4306,Z488,Z488⟩,⟨Z1310,Z5271,Z1310,Z1310⟩,⟨Z2051,(R (R Z7065 u16 16) u80 80),Z2051,Z2051⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4751 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1436 u60 60),Z5492,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2247 43),(R (R Z7328 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,Z4794,Z905,Z905⟩,⟨(R (R u29 Z1488 29) u30 30),Z5633,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z1033,Z4990,Z1033,Z1033⟩,⟨Z1774,(R (R Z5825 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z7527,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z363,Z4002,Z363,Z363⟩,⟨(R u23 Z1173 23),(R Z5158 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1962,Z6869,Z1962,Z1962⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7739 u30 30) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4556,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1349,Z5306,Z1349,Z1349⟩,⟨Z2077,(R (R Z7186 u16 16) u80 80),Z2077,Z2077⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z941 23),Z4848,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5685,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2357 109),(R (R Z7392 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z249,Z3735,Z249,Z249⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R u107 Z1827 107),Z5856,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),Z7574,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z392,(R Z4124 u78 78),Z392,Z392⟩,⟨Z1218,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1218,Z1218⟩,⟨Z1988,Z6934,Z1988,Z1988⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7785 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨Z1385,Z5395,Z1385,Z1385⟩,⟨Z2175,(R (R Z7259 u30 30) u94 94),Z2175,Z2175⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z4888,Z992,Z992⟩,⟨(R Z1621 u93 93),Z5760,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2505 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3823,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R Z5068 u78 78),Z1128,Z1128⟩,⟨Z1867,(R (R Z6774 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R (R Z7643 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4241 u60 60) u124 124),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1278,Z5237,Z1278,Z1278⟩,⟨Z2032,Z7018,Z2032,Z2032⟩,⟨(R Z2968 u60 60),Z7838,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4726 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7308 u16 16) u80 80),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z174,Z3617,Z174,Z174⟩,⟨Z1008,Z4928,Z1008,Z1008⟩,⟨Z1678,Z5791,Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z7479,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨(R u23 Z1153 23),(R Z5096 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z1904 45),Z6802,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2780,Z7678,Z2780,Z2780⟩⟩,⟨⟨Z500,Z4340,Z500,Z500⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u56 Z2055 56),Z7087,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u43 Z3016 43)⟩,⟨⟨Z764,(R Z4758 u78 78),Z764,Z764⟩,⟨Z1442,(R (R Z5506 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u107 Z2270 107),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4806,Z921,Z921⟩,⟨(R u29 Z1492 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨Z2329,(R (R Z7371 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1039,Z5015,Z1039,Z1039⟩,⟨Z1780,(R (R Z5835 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2602 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,(R (R Z4037 u60 60) u124 124),Z372,Z372⟩,⟨(R u23 Z1204 23),(R Z5166 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1967,(R (R Z6908 u30 30) u94 94),Z1967,Z1967⟩,⟨(R u56 Z2843 56),Z7763,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4570,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1356 u94 94),(R (R Z5324 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2084,Z7200,Z2084,Z2084⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z4863,Z970,Z970⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5695 u60 60) u124 124),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2363 109),Z7405,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,⟨Z1101,(R (R Z5048 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1837,(R (R Z5866 u60 60) u124 124),Z1837,Z1837⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7588 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4150 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1238,Z5199,Z1238,Z1238⟩,⟨Z1992,Z6959,Z1992,Z1992⟩,⟨(R u113 Z2924 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z607,(R (R Z4683 u60 60) u124 124),Z607,Z607⟩,⟨Z1395,(R (R Z5409 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2201,Z7279,Z2201,Z2201⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨Z996,(R (R Z4901 u60 60) u124 124),Z996,Z996⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,⟨(R u113 Z2509 113),Z7449,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3829,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(R Z5075 u78 78),Z1137,Z1137⟩,⟨Z1876,Z6781,Z1876,Z1876⟩,⟨(R u56 Z2745 56),Z7649,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z466,Z4250,Z466,Z466⟩,⟨Z1296,Z5245,Z1296,Z1296⟩,⟨Z2041,(R (R Z7054 u16 16) u80 80),Z2041,Z2041⟩,Z2979⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4735,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1418,(R (R Z5470 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R (R Z7314 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z178,Z3632,Z178,Z178⟩,⟨Z1018,Z4936,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5799 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7502,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R u23 Z1158 23),(R Z5115 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1925 109),Z6824,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2784 u120 120),(R (R Z7697 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4360 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z5287,Z1327,Z1327⟩,⟨(R u56 Z2059 56),Z7113,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1450,(R (R Z5595 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u107 Z2277 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4781 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1462 u124 124),Z5617,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2309 45),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z183,Z3652,Z183,Z183⟩,⟨Z1025,Z4950,Z1025,Z1025⟩,⟨Z1755,Z5806,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7508,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3885,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1163 23),(R Z5131 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1943,Z6844,Z1943,Z1943⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7703 u30 30) u94 94),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4460 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,Z5296,Z1336,Z1336⟩,⟨Z2064,(R (R Z7142 u30 30) u94 94),Z2064,Z2064⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4831,Z927,Z927⟩,⟨(R u29 Z1576 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2334 45),(R (R Z7379 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3710,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z5026 u60 60) u124 124),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u43 Z1792 43),(R (R Z5844 u60 60) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2613 113),Z7553,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨(R u23 Z1209 23),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1976,(R (R Z6925 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R (R Z7774 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,(R (R Z4580 u60 60) u124 124),Z579,Z579⟩,⟨Z1361,(R (R Z5360 u60 60) u124 124),Z1361,Z1361⟩,⟨(R Z2096 u120 120),Z7236,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨(R Z984 u87 87),(R (R Z4873 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1592 23),(R (R Z5705 u60 60) u124 124),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7419,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1111,(R Z5058 u78 78),Z1111,Z1111⟩,⟨Z1856,(R (R Z6755 u30 30) u94 94),Z1856,Z1856⟩,⟨(R u113 Z2712 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5209,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R Z2017 u47 47),Z6978,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2942 u105 105),Z7805,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z615,(R (R Z4698 u60 60) u124 124),Z615,Z615⟩,⟨Z1404,Z5417,Z1404,Z1404⟩,⟨(R Z2206 u105 105),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z159,Z3591,Z159,Z159⟩,⟨Z1001,(R Z4916 u78 78),Z1001,Z1001⟩,⟨(R (R Z1650 u16 16) u64 64),Z5777,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨(R Z1145 u94 94),(R (R (R Z5085 u60 60) u78 78) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1885,Z6794,Z1885,Z1885⟩,⟨Z2759,(R (R Z7656 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z477,Z4278,Z477,Z477⟩,⟨(R Z1306 u93 93),Z5257,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2048 u111 111),(R (R Z7062 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4745,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R (R Z7324 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),(R (R Z5629 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3670,Z187,Z187⟩,⟨Z1029,Z4982,Z1029,Z1029⟩,⟨Z1771,(R (R Z5815 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,(R Z3980 u78 78),Z356,Z356⟩,⟨(R u23 Z1168 23),(R Z5137 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1953,Z6857,Z1953,Z1953⟩,⟨Z2830,(R (R Z7736 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4502 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,Z5302,Z1343,Z1343⟩,⟨(R u56 Z2068 56),(R (R Z7180 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,Z4842,Z933,Z933⟩,⟨(R u23 Z1580 23),Z5671,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2338 45),(R (R Z7385 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),Z5036,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1815 107),Z5852,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R (R Z7569 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z386,(R (R Z4111 u60 60) u124 124),Z386,Z386⟩,⟨Z1215,(R Z5181 u78 78),Z1215,Z1215⟩,⟨Z1984,(R (R Z6929 u16 16) u80 80),Z1984,Z1984⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7782 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z589,Z4616,Z589,Z589⟩,⟨Z1381,Z5384,Z1381,Z1381⟩,⟨(R Z2101 u120 120),(R (R Z7248 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨Z1617,Z5755,Z1617,Z1617⟩,⟨(R u128 Z2478 128),Z7429,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z286,Z3774,Z286,Z286⟩,⟨Z1124,(R Z5065 u78 78),Z1124,Z1124⟩,⟨Z1863,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7620,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R Z2022 u47 47),(R (R Z7004 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2963,Z7819,Z2963,Z2963⟩⟩,⟨⟨(R u45 Z622 45),Z4708,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R (R Z7303 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨Z1005,Z4921,Z1005,Z1005⟩,⟨(R u128 Z1660 128),(R (R Z5786 u60 60) u124 124),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2518 113),Z7463,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3873,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1150 23),(R Z5093 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1889,Z6798,Z1889,Z1889⟩,⟨Z2777,Z7668,Z2777,Z2777⟩⟩,⟨⟨Z489,Z4310,Z489,Z489⟩,⟨Z1311,Z5272,Z1311,Z1311⟩,⟨(R u56 Z2052 56),(R (R Z7073 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4752 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1437 u60 60),Z5493,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2249 43),(R (R Z7329 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R Z4796 u60 60) u124 124),Z906,Z906⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5635 u60 60) u124 124),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3677,Z192,Z192⟩,⟨Z1034,(R (R Z4999 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1775,(R (R Z5829 u60 60) u124 124),Z1775,Z1775⟩,⟨Z2574,Z7529,Z2574,Z2574⟩⟩,⟨⟨Z365,Z4004,Z365,Z365⟩,⟨Z1201,(R Z5160 u78 78),Z1201,Z1201⟩,⟨Z1964,Z6874,Z1964,Z1964⟩,⟨(R (R Z2837 u87 87) u120 120),Z7745,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4560,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1353,(R (R Z5310 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2079,Z7191,Z2079,Z2079⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z953 23),Z4859,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u29 Z1584 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2358 109),Z7399,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z256,Z3739,Z256,Z256⟩,⟨Z1096,(R (R Z5044 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u107 Z1828 107),(R (R Z5860 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z7575,Z2664,Z2664⟩⟩,⟨⟨Z395,(R Z4126 u78 78),Z395,Z395⟩,⟨(R u56 Z1219 56),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1989,(R (R Z6937 u30 30) u94 94),Z1989,Z1989⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7787 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4664 u60 60) u124 124),Z599,Z599⟩,⟨Z1387,(R (R Z5400 u60 60) u124 124),Z1387,Z1387⟩,⟨(R Z2176 u41 41),(R (R Z7261 u30 30) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R Z4891 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u93 93),Z5761,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),Z7442,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3826,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1131,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1131,Z1131⟩,⟨Z1869,(R (R Z6775 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2731,Z7644,Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4242 u60 60) u124 124),Z459,Z459⟩,⟨Z1283,Z5238,Z1283,Z1283⟩,⟨Z2034,Z7023,Z2034,Z2034⟩,⟨(R Z2970 u60 60),Z7843,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4728 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1414,Z5446,Z1414,Z1414⟩,⟨(R u107 Z2228 107),(R (R Z7310 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z175,Z3618,Z175,Z175⟩,⟨Z1009,Z4930,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5793 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z7480,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z333,Z3877,Z333,Z333⟩,⟨(R u23 Z1154 23),(R Z5097 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1913,Z6803,Z1913,Z1913⟩,⟨(R Z2781 u120 120),Z7679,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z501,Z4348,Z501,Z501⟩,⟨Z1321,(R (R Z5282 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2056,(R (R Z7098 u30 30) u94 94),Z2056,Z2056⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4759 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1444,(R (R Z5507 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u107 Z2272 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R Z4810 u60 60) u124 124),Z922,Z922⟩,⟨Z1572,Z5641,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R (R Z7373 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,(R (R Z5018 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1781,(R (R Z5836 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4038 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5167 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1969,(R (R Z6919 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u56 Z2844 56),(R (R Z7769 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1357,(R (R Z5349 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2086,(R (R Z7218 u30 30) u94 94),Z2086,Z2086⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z4865 u60 60) u124 124),Z971,Z971⟩,⟨(R u29 Z1588 29),Z5696,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2381 u78 78),Z7406,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1102,Z5050,Z1102,Z1102⟩,⟨Z1843,(R (R Z5867 u60 60) u124 124),Z1843,Z1843⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7597 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z402,(R Z4160 u78 78),Z402,Z402⟩,⟨Z1239,Z5200,Z1239,Z1239⟩,⟨Z1993,(R (R Z6962 u30 30) u94 94),Z1993,Z1993⟩,⟨(R u113 Z2928 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,(R (R Z4684 u60 60) u124 124),Z611,Z611⟩,⟨Z1397,Z5410,Z1397,Z1397⟩,⟨(R Z2202 u105 105),Z7288,(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z997,(R (R Z4902 u60 60) u124 124),Z997,Z997⟩,⟨(R (R Z1646 u16 16) u30 30),Z5769,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2510 113),Z7451,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3830,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R Z5079 u78 78),Z1140,Z1140⟩,⟨Z1877,(R (R Z6784 u30 30) u94 94),Z1877,Z1877⟩,⟨(R u56 Z2748 56),(R (R Z7652 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z471,Z4252,Z471,Z471⟩,⟨(R Z1301 u93 93),Z5246,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R Z2043 u111 111),(R (R Z7055 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2989⟩,⟨⟨(R Z693 u16 16),Z4739,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,(R (R Z5478 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z7315 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z179,Z3633,Z179,Z179⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5801,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7503 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5117 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1930 109),Z6829,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2785,(R (R Z7699 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z508 u78 78),Z4364,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1328 u30 30),(R (R Z5289 u60 60) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2060,(R (R Z7119 u30 30) u94 94),Z2060,Z2060⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z776 u111 111),(R Z4767 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1451,Z5597,Z1451,Z1451⟩,⟨(R Z2294 u124 124),(R (R Z7340 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37911 ok37911)
