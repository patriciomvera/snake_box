import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s35867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 131954281685164) (lf 954876376337989672) (lf 131954281685164) (lf 131954281685164)) (node (lf 12249124496039062568972) (lf 116010289004552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192090831) (lf 855775199403425830) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 109960357789828) (lf 102258474024995) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 837769590141796398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 950362887414054962) (lf 581655) (lf 581655)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175943) (lf 1135014320695902262) (lf 3691175943) (lf 3691175943)) (node (lf 16980091053) (lf 9150449851752004452406) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 936842190108573704) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 846777896827060280) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 126455045701766) (lf 138551552344160) (lf 126455045701766) (lf 126455045701766)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 936852085981806604) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 1044949475376562236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3260781) (lf 1597579) (lf 1597579)) (node (lf 16443187379) (lf 102266124582958) (lf 16443187379) (lf 16443187379)) (node (lf 1062962225558880396) (lf 1062965519932293132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 13960085664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 909820592747806859) (lf 136352529055784) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953526455) (lf 1135009369000722478) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 1071972722408276028) (lf 5973385289) (lf 5973385289)) (node (lf 16712130803) (lf 1153029267752779812) (lf 16712130803) (lf 16712130803))) (node (node (lf 1270046982567772170) (lf 900827140743299136) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1581121) (lf 9298113876334496874550) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605)) (node (lf 1720442135784570942) (lf 1062957276011003972) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 10994736881380318601250) (lf 138550008840232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729259970569) (lf 9298276011418640646208) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 936842190511226894) (lf 16846282987) (lf 16846282987)) (node (lf 3277107) (lf 1153049061109858372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 846777896962130068) (lf 1116992774689718326) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 936862535504150670) (lf 950357388916310052) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818464107210014928) (lf 1071957877122252856) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301985295) (lf 13087637600) (lf 5301985295) (lf 5301985295)) (node (lf 138001528610987) (lf 954875276826345518) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 140753327775852) (lf 1007699) (lf 1007699)) (node (lf 136905775554745) (lf 8781478932684030279718) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12751995022) (lf 918844280247222307) (lf 12751995022) (lf 12751995022)) (node (lf 106115288670369) (lf 7822320309438543102010) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449944167) (lf 1044949471886901256) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 7010591508201761865778) (lf 3285391) (lf 3285391))) (node (node (lf 130303739125925) (lf 927841584031383592) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788193594314408012) (lf 1153022669206519822) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957911) (lf 1135012670757371968) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 950367284923760682) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 114362363936836) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 136350381572142) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 139101174472891) (lf 1135039055815114798) (lf 139101174472891) (lf 139101174472891)) (node (lf 23623114844) (lf 6125057697579801018376) (lf 23623114844) (lf 23623114844)) (node (lf 9445854497302006923448) (lf 6936804527508742930474) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315106069256880132) (lf 1117004868713644108) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 1116994970223116346) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 114359947853836) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457297) (lf 7231979461982978293816) (lf 3457297) (lf 3457297))) (node (node (lf 34637770743847) (lf 927847081589604392) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 1080977167783559246) (lf 13893214411) (lf 13893214411)) (node (lf 139104127393965) (lf 140749300727828) (lf 139104127393965) (lf 139104127393965)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 11289920813158002606098) (lf 1135020364117164072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130306155323595) (lf 1062965519663857672) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317913796814) (lf 140748629737510) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1138699) (lf 107215269134376) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 954863182198259758) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 140751649783858) (lf 1777863) (lf 1777863)) (node (lf 16712114405) (lf 828759099465728036) (lf 16712114405) (lf 16712114405))) (node (node (lf 1499287) (lf 900827140340645946) (lf 1499287) (lf 1499287)) (node (lf 4362592315) (lf 900819987475267638) (lf 4362592315) (lf 4362592315)) (node (lf 1925283) (lf 846773496096194568) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 1044936280431722552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 22542605918217) (lf 1135039060579942512) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 8855365002464456196160) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110461640) (lf 140751448145932) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227943) (lf 1153049060572987452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 12013838485) (lf 11543511086) (lf 12013838485) (lf 12013838485)) (node (lf 1504262753983479878) (lf 116010289053710) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 141303419363505) (lf 134152231059572) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1207006482449645572) (lf 107214867365946) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136352328261814) (lf 954868679756480558) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 140751649882174) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1153051257985663012) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684796045) (lf 918841539252813888) (lf 12684796045) (lf 12684796045)) (node (lf 175926223028284) (lf 9150666024534118629430) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 1153022668803866632) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250817) (lf 129756332163180) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 129205167038635) (lf 109955994992680) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123534344) (lf 7822347338732888768584) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15772246187) (lf 882802293517877262) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 140753059315816) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675520786580) (lf 927843789363068986) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 114912858317001) (lf 950352991003951142) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464106941382832) (lf 882808891795603516) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113259295359110) (lf 136352529481848) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004373065261226) (lf 1135019264605519918) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2056403) (lf 936825697433911304) (lf 2056403) (lf 2056403)) (node (lf 141303956283625) (lf 1153024869840420902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 319523) (lf 109962102308936) (lf 319523) (lf 319523)) (node (lf 7121298999747529801888) (lf 9298059835337991585850) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6912794663) (lf 140751448113160) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1153025970157371442) (lf 3350935) (lf 3350935))) (node (node (lf 130304007577765) (lf 1116992771199516712) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 954875277631717452) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 1153025967741452302) (lf 132507057873101) (lf 132507057873101)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 135802505339063) (lf 1135017068803883080) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1071972721200316458) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 130855843659886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243039678052057092) (lf 878304194132918326) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685107373) (lf 7527109351664846848054) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 8560027915313891016712) (lf 942181) (lf 942181)) (node (lf 8389615675) (lf 1153022671085568042) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 113262784675918) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9298276008120105762874) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1153012773467504652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277077) (lf 1153029269094957112) (lf 3277077) (lf 3277077))) (node (node (lf 61027123585067) (lf 1116998268757737512) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 9298239990318203011150) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368015970476) (lf 747687708834709540) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 16308953267) (lf 1135023662652096552) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 950352989259120652) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 846770199171924010) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 113262784528424) (lf 2885804043) (lf 2885804043)) (node (lf 3825655849) (lf 1135007169977434158) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 1062965522885083192) (lf 2023635) (lf 2023635)) (node (lf 16443547861) (lf 6936804524210208047140) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825377289) (lf 107214866743354) (lf 3825377289) (lf 3825377289)) (node (lf 34638576148527) (lf 7822338321638029361206) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 1044931879700856840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606910140) (lf 882808892869345340) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 57727112241161) (lf 102266124582952) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 8855392024062220468288) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 1153055654421626892) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 936856487383826494) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 12685090965) (lf 837769597792239670) (lf 12685090965) (lf 12685090965)) (node (lf 12322920480632667160590) (lf 140751649538068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057856689) (lf 855781796473192498) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758472325) (lf 107215270019136) (lf 13758472325) (lf 13758472325)) (node (lf 33539064487979) (lf 1135012667535654958) (lf 33539064487979) (lf 33539064487979)) (node (lf 991321) (lf 140751649931332) (lf 991321) (lf 991321)) (node (lf 66528306077753) (lf 846773498109460518) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12617777292) (lf 107215269396544) (lf 12617777292) (lf 12617777292)) (node (lf 106115691389105) (lf 7527136375461634375738) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 1153024867827154952) (lf 16443613413) (lf 16443613413)) (node (lf 141304157569216) (lf 1071984266475061352) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1053936882281627786) (lf 6442827816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 9298086864632337252424) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 140749300678670) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277113) (lf 1153051262549065832) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 34638441930791) (lf 1116994973712973882) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791199944) (lf 1062965521677123622) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852679219) (lf 1071960076145508412) (lf 7852679219) (lf 7852679219))) (node (node (lf 18253725708) (lf 109964249595950) (lf 18253725708) (lf 18253725708)) (node (lf 173727132655674) (lf 116554675683374) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510321741) (lf 792714907404632072) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 1153052357631524902) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 9445602263833815416992) (lf 9298077849736501100602) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 7010609525898806263864) (lf 3178765) (lf 3178765))) (node (node (lf 103915460010125) (lf 918836583665713192) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 1080976068271931468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091621) (lf 1153049057485979662) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 107215269134371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015642841239) (lf 1135019267827138636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 116010826203192) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724918087124272316500) (lf 1071986464424575084) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220741) (lf 918834390481076278) (lf 1220741) (lf 1220741)) (node (lf 1581245) (lf 9150422830154240180278) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 792724803009429512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980598971) (lf 936856486041649194) (lf 16980598971) (lf 16980598971))) (node (node (lf 88858040197222780681601030) (lf 1080980469741125716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 900825485033406528) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751456828358694338600) (lf 114361021595660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424537) (lf 1153049060304551992) (lf 3424537) (lf 3424537))) (node (node (lf 61026049777679) (lf 1080973869248479272) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 9150666041026793046100) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 855774099891798052) (lf 7584210991) (lf 7584210991)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 1117024657037197352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130305886822541) (lf 950362884863918092) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723697256) (lf 97868347342898) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 13624254603) (lf 13087014952) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 954865381221548078) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 950367286131720252) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 936852087592419364) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832359645192) (lf 1135014320964337722) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575611) (lf 9298077847537477845046) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 936846588155150344) (lf 7047258181) (lf 7047258181)) (node (lf 210014909153390) (lf 114361961414718) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 57728185999369) (lf 116559775957032) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1116998268757999680) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1071944681774759950) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 140751448555582) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 16443187349) (lf 927841590339813430) (lf 16443187349) (lf 16443187349)) (node (lf 131405666967695) (lf 127557510103144) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419314385) (lf 882806692772347960) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3154239499) (lf 116561320181844) (lf 3154239499) (lf 3154239499)) (node (lf 67624059232299) (lf 1080973869248479278) (lf 67624059232299) (lf 67624059232299)) (node (lf 136354006204616) (lf 1062977069569114216) (lf 136354006204616) (lf 136354006204616)) (node (lf 13872496543862660726840) (lf 140749300875302) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12819112079) (lf 1080971125838446656) (lf 12819112079) (lf 12819112079)) (node (lf 141300197744817) (lf 8855301948771138011194) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1153025967338799112) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 140753327489132) (lf 3187075) (lf 3187075))) (node (node (lf 103915728511147) (lf 837769590141796392) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013061) (lf 1080973869248675912) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792429645) (lf 6936804512115580141582) (lf 68726792429645) (lf 68726792429645)) (node (lf 3277117) (lf 1153055660864077932) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 954868685662224448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 950357389318963242) (lf 696403) (lf 696403)) (node (lf 16846348531) (lf 1062953976402378814) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 10939531310) (lf 3422724115) (lf 3422724115)) (node (lf 173731159212093) (lf 131948912312366) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369933) (lf 828750301493657608) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360920) (lf 114361021841450) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315073083908046852) (lf 954875276826345539) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 614467) (lf 8855392020763685584954) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 96767761809420) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 8707709980683172020280) (lf 3162383) (lf 3162383))) (node (node (lf 8707655931444491223180) (lf 1116994970222805032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 9298239989218691383372) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 140748226986004) (lf 139104396091565) (lf 139104396091565)) (lf 3342663))) (node (node (node (lf 598025) (lf 13086605352) (lf 598025) (lf 598025)) (node (lf 105015642742935) (lf 136350985551968) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 127557510234216) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 792724804888477732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 107214598307894) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 7600923349557583544374) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 1153049059365027882) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 131952334995552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 7600977398250670227520) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404873) (lf 6789203536828359393292) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 936853188714676284) (lf 3178789) (lf 3178789))) (node (node (lf 12886352044) (lf 112156629106728) (lf 12886352044) (lf 12886352044)) (node (lf 51132458639373) (lf 1135039055815114848) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 765703206855852070) (lf 7449927759) (lf 7449927759)) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 113256140750888) (lf 1466419) (lf 1466419)) (node (lf 12249124504285601153036) (lf 950362884595482632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192058063) (lf 114360350670886) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 109960357789828) (lf 102259078152232) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 864791188308672558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 950367285460631602) (lf 974871) (lf 974871)) (node (lf 139104933028053) (lf 8781397866791225835556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237139) (lf 864793393975787578) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8707628889501600137224) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 855785096081817656) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035927981061849222) (lf 1117024659922944112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 9298077853035035983936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803273) (lf 1153024868095590412) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 1062963873886076988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 12685041829) (lf 105564659515438) (lf 12685041829) (lf 12685041829)) (node (lf 1062963875027648652) (lf 1098994316951322636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192074449) (lf 127555161292904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1155085) (lf 138551552344104) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 900825483422728238) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1098994320172548156) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 1044949473765949476) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 918839882200645667) (lf 10805747853) (lf 10805747853)) (node (lf 35738356260921) (lf 1080963973644025910) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564549) (lf 936849886690082824) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751857) (lf 1071964475265761348) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10994736874783047434250) (lf 100059182383144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57730333745161) (lf 7822338331533634011208) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 828759097989333006) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 1153051260133146692) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675520901284) (lf 1135007173199233078) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1071971074416656526) (lf 1044951123033391140) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014896) (lf 1098979474886524984) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961593105863866925062) (lf 131954482970736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138001260109995) (lf 112156629106734) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 140753461993582) (lf 1007691) (lf 1007691)) (node (lf 141303956300009) (lf 1153022670817132582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12751913102) (lf 918844288233209928) (lf 12751913102) (lf 12751913102)) (node (lf 141300197695665) (lf 900822186498523194) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 1062963870396416008) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 8707691962986127622194) (lf 3293443) (lf 3293443))) (node (node (lf 130303739125901) (lf 954863182198259752) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 9298276015816687157320) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590604) (lf 936852086116024334) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669491) (lf 954873083708735560) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 116012436766762) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 140750643003460) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 136352529055790) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1135043453861691438) (lf 12685107373) (lf 12685107373)) (node (lf 23623114840) (lf 792723703497785352) (lf 23623114840) (lf 23623114840)) (node (lf 9445854496202495295672) (lf 7010591503803715354666) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11611185285) (lf 1117004870861127756) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1135009369001033786) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 1062937482385784844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 9002866893062316474424) (lf 3490065) (lf 3490065))) (node (node (lf 25841409253391) (lf 954868679756480552) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1117005965339394126) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 1153022669609173012) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920815357025861650) (lf 116554675683368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912724082829) (lf 1098994316682887176) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268750) (lf 96768433061930) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1006739467) (lf 109964249595944) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558569) (lf 100062001020974) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 950362887816708152) (lf 2023641) (lf 2023641)) (node (lf 16712114389) (lf 1044931881579905060) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159239) (lf 918841538850160698) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211759) (lf 8855337975369133785142) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 855780695350951944) (lf 1990851) (lf 1990851)) (node (lf 141304224653501) (lf 1062950678941237304) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727112241189) (lf 1135043458626453624) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 9150512907644345892928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1153049057351761932) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 1153051259596275772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 16443138213) (lf 131952938975278) (lf 16443138213) (lf 16443138213)) (node (lf 1504245711217672206) (lf 140751649488910) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507191877809) (lf 17181311136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988683) (lf 105564659515427) (lf 11610988683) (lf 11610988683)) (node (lf 1531963) (lf 105559559241774) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 116012436979780) (lf 794713) (lf 794713)) (node (lf 1117028513516142774) (lf 1153052357497307172) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 103364831641740) (lf 927848738507571264) (lf 103364831641740) (lf 103364831641740)) (node (lf 175926223028280) (lf 9298239977124063477814) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 7231970428395444469768) (lf 16443580645) (lf 16443580645)) (node (lf 141304157634800) (lf 130855843790958) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 129204227498123) (lf 112155286683688) (lf 129204227498123) (lf 129204227498123)) (node (lf 12101532535098123517960) (lf 927851480844189768) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9224444023324234301610) (lf 114361021612046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 140753327751276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 954865387127341114) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 116010289250342) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818463007429755056) (lf 114361827065916) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1006739465) (lf 107214597963822) (lf 1006739465) (lf 1006739465)) (node (lf 1126003273486450858) (lf 954876376337989678) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 2056395) (lf 1152998479547695112) (lf 2056395) (lf 2056395)) (node (lf 141303956283609) (lf 1044949473900167206) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 352291) (lf 109964249792584) (lf 352291) (lf 352291)) (node (lf 9445602264933595545776) (lf 7822338323837052616762) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 140751448457266) (lf 3449251) (lf 3449251))) (node (node (lf 103915728511117) (lf 1135007169977434152) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 8855392030659290234956) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 1153029266276384782) (lf 132507057873069) (lf 132507057873069)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 927853684967718988) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1098994318964588586) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306045013) (lf 134154378543220) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220755) (lf 864791194952532022) (lf 1220755) (lf 1220755)) (node (lf 139100906021037) (lf 7822257256844736544822) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 8781388844198808289288) (lf 876647) (lf 876647)) (node (lf 1007675) (lf 936852087995072554) (lf 1007675) (lf 1007675))) (node (node (lf 30239724216359) (lf 1117005970372755534) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820872) (lf 936842190377009164) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293461) (lf 1062963873617641528) (lf 3293461) (lf 3293461))) (node (node (lf 61026049810447) (lf 1135012667535654952) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 1080980466318442580) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 96768030408740) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 131948912312360) (lf 12550824083) (lf 12550824083)) (node (lf 130306155323589) (lf 116010289037324) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 855777398426681386) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 116559171977256) (lf 5033287691) (lf 5033287691)) (node (lf 66524279136297) (lf 864793387331960878) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 140749837066296) (lf 1728663) (lf 1728663)) (node (lf 9298276040563618513108) (lf 8560118002699601379364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1261038683465875464) (lf 1080966176089964602) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228341815) (lf 918834385984782390) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 1062946278210371592) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703804) (lf 114361827196988) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31338833158153) (lf 105564659515432) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 9150539929242110165056) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 96767761825806) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 1044949475510779966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 16443220153) (lf 864791195556511798) (lf 16443220153) (lf 16443220153)) (node (lf 114912858300615) (lf 116009886548010) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 140749435043890) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13758734477) (lf 109964250415176) (lf 13758734477) (lf 13758734477)) (node (lf 33539064487963) (lf 927851479636181038) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368585) (lf 129756533751916) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 855780697364217894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12617678988) (lf 1080969471201902627) (lf 12617678988) (lf 12617678988)) (node (lf 106115691389089) (lf 7600923351756606799930) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676933) (lf 936853185225015304) (lf 15906676933) (lf 15906676933)) (node (lf 141303889133760) (lf 1099005864239333480) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 8633913990596238000266) (lf 131948911902760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 954873078608461896) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930661) (lf 6789203537927871021070) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178813) (lf 1153052362060709992) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 31339772698647) (lf 900825490133680192) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422773452) (lf 1098994318696153126) (lf 131955422773452) (lf 131955422773452)) (node (lf 16577896691) (lf 140750106132540) (lf 16577896691) (lf 16577896691))) (node (node (lf 18253725704) (lf 112163272884270) (lf 18253725704) (lf 18253725704)) (node (lf 1423205656265465914) (lf 1080980466318344238) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389402717) (lf 936830095480487944) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 828759099868381226) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 927853686511222860) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 927843784262795322) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1152999579327774732) (lf 16577847527) (lf 16577847527)) (node (lf 3244301) (lf 7231970454783723536440) (lf 3244301) (lf 3244301))) (node (node (lf 130303739076749) (lf 954865381221548072) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 1117004865827766348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823949) (lf 1153051256509267982) (lf 132507057823949) (lf 132507057823949)) (lf 3293509))) (node (node (node (lf 1122313) (lf 11544059944) (lf 1122313) (lf 1122313)) (node (lf 135802505322675) (lf 116559776055380) (lf 135802505322675) (lf 135802505322675)) (node (lf 972894631594852500) (lf 116011094638652) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 140753327358060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408773) (lf 918841538581725238) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 9297996782744185028662) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 6567788562548890320904) (lf 1892581) (lf 1892581)) (node (lf 16846315707) (lf 1153029268155433002) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811120685952419553314) (lf 1080980471888609364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487591464) (lf 1062946278478807052) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490073) (lf 1153051259327840312) (lf 3490073) (lf 3490073))) (node (node (lf 61027123585039) (lf 1117002666804314152) (lf 61027123585039) (lf 61027123585039)) (node (lf 42336231399437) (lf 9298239993616737894484) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 114360216453156) (lf 62129856700463) (lf 62129856700463)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 12685090995) (lf 1135039055815114792) (lf 12685090995) (lf 12685090995)) (node (lf 1062963875027697860) (lf 950367282910494732) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192107241) (lf 101166882226232) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 131952334995496) (lf 11476787339) (lf 11476787339)) (node (lf 8120705081) (lf 102261024309294) (lf 8120705081) (lf 8120705081)) (node (lf 1108004269683425430) (lf 116012436914236) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 974963) (lf 8560136017098110894116) (lf 974963) (lf 974963))) (node (node (lf 1261056277933637640) (lf 900825483422728227) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953575607) (lf 9150512902146787754038) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 8560090965708674318344) (lf 7047258149) (lf 7047258149)) (node (lf 210014909153342) (lf 1071961176730878014) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 10920940896786378440712) (lf 11543511080) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259987013) (lf 1135012667535917120) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 140748226936846) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1153049060707205182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3228021) (lf 9463472261) (lf 9463472261)) (node (lf 12684927125) (lf 954863188104085558) (lf 12684927125) (lf 12684927125)) (node (lf 113813078204559) (lf 17181597856) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314353) (lf 114361558630456) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5301723147) (lf 11543511075) (lf 5301723147) (lf 5301723147)) (node (lf 34638576115755) (lf 1117002666804314158) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 1099005866588143720) (lf 761931) (lf 761931)) (node (lf 13872496542763149099064) (lf 8560090982201348735014) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12819030159) (lf 1116998271643877440) (lf 12819030159) (lf 12819030159)) (node (lf 106115557171377) (lf 9150449853951027707962) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 936856483759947784) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 140753461706862) (lf 3219847) (lf 3219847))) (node (node (lf 97318390292621) (lf 864791188308672552) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 1117002666804510792) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630988) (lf 7231952417295469838350) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326269) (lf 1153055660998295662) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 105564659777600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 950360687853895722) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 1071961175657136190) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812127763) (lf 13087014958) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 136347495694382) (lf 12953559227) (lf 12953559227)) (node (lf 193520556802136) (lf 855771899257929736) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445854497302812360888) (lf 140749300908074) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1315106069458231330) (lf 954875284275494988) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1614019) (lf 9150539925943575281722) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 828750301762093068) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 8781496956978144444472) (lf 3375377) (lf 3375377))) (node (node (lf 8707709976289488486540) (lf 1135009369000722472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 9298276018015710412876) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 792727002838024212) (lf 132507057627309) (lf 132507057627309)) (lf 3408201))) (node (node (node (lf 4899282953) (lf 100059182333987) (lf 4899282953) (lf 4899282953)) (node (lf 135802505322663) (lf 138550008840288) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 129756533489772) (lf 974937) (lf 974937)) (node (lf 16712114419) (lf 6789149506826970382372) (lf 16712114419) (lf 16712114419))) (node (node (lf 188435) (lf 1080963977066709046) (lf 188435) (lf 188435)) (node (lf 1548461) (lf 7822284278442500816950) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 8781397851398063046664) (lf 1876131) (lf 1876131)) (node (lf 68727732084845) (lf 828760199782662194) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 127005875298439) (lf 131954482479200) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377182341) (lf 7822338327135587500096) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 1153019370537369612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 1153025970828460092) (lf 3195173) (lf 3195173))) (node (node (lf 16107577516) (lf 1080976068271767592) (lf 16107577516) (lf 16107577516)) (node (lf 59928551661581) (lf 1135043453861691488) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 96768164626470) (lf 7449927727) (lf 7449927727)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 11289668611578869858322) (lf 1080977167783411752) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12249124504285601103884) (lf 114358336774152) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080995317913796814) (lf 1062940782262845478) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13422895238) (lf 107214866432040) (lf 13422895238) (lf 13422895238)) (node (lf 9076653869361651826838) (lf 900819985864507438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557378146326) (lf 1062965522482430002) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16980582645) (lf 1153012775078117412) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 7600959378354602573878) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990891) (lf 1153014972222357512) (lf 1990891) (lf 1990891)) (node (lf 141304224768245) (lf 882806693846089784) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1035927981061849222) (lf 1117024662070427760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 7822347334334842257472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063176) (lf 936853185493450764) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162407) (lf 1071971073140834364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685041813) (lf 112161729380398) (lf 12685041813) (lf 12685041813)) (node (lf 1695823) (lf 140751649472524) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 129754184548460) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5167489035) (lf 107214598930486) (lf 5167489035) (lf 5167489035)) (node (lf 136902151184567) (lf 918839882200645678) (lf 136902151184567) (lf 136902151184567)) (node (lf 729173) (lf 140750105501756) (lf 729173) (lf 729173)) (node (lf 16712130743) (lf 140751448342564) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684894357) (lf 918839888039215168) (lf 12684894357) (lf 12684894357)) (node (lf 1441187619047702584) (lf 1116992771199860790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751809) (lf 140750643134532) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10994736881380117200906) (lf 102258474074152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12101532535098123534404) (lf 918844281589432392) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943787) (lf 846773496498847758) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 1153052359644790852) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675520901268) (lf 864793394579767354) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1071971074416623758) (lf 140748494888996) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8892402629997261095088) (lf 140749837697080) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892706443) (lf 136350985551907) (lf 13892706443) (lf 13892706443)) (node (lf 855787295844221098) (lf 1080976068271767598) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765696388744587329562) (lf 140753864646772) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 141303956299961) (lf 936852087726637094) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1581217) (lf 927851487487967304) (lf 1581217) (lf 1581217)) (node (lf 141300197695649) (lf 8855337977568157040698) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274535) (lf 1071971069651173384) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 1153022671622438962) (lf 3318163) (lf 3318163))) (node (node (lf 103915728511141) (lf 100062001020968) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668971721) (lf 7822347340931912024140) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429788193594314358860) (lf 1153024868229808142) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091751) (lf 109962706288712) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1044951123436044330) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 127557308776552) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704425491) (lf 138549404860462) (lf 5704425491) (lf 5704425491)) (node (lf 1548475) (lf 7084387493895012302902) (lf 1548475) (lf 1548475)) (node (lf 843877) (lf 6789140484234552836104) (lf 843877) (lf 843877)) (node (lf 2056315) (lf 936849888971784234) (lf 2056315) (lf 2056315))) (node (node (lf 15369347237) (lf 1135019269370642508) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692805) (lf 9150666026733141884986) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642281) (lf 140748226920460) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 1153025970560024632) (lf 3522833) (lf 3522833))) (node (node (lf 61026049810471) (lf 105559559241768) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1135020364117311566) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 1153024868632461332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 12550856883) (lf 1080980466318344232) (lf 12550856883) (lf 12550856883)) (node (lf 130305886871749) (lf 140751649439752) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235982) (lf 801734202898137130) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812045835) (lf 112161125400616) (lf 1812045835) (lf 1812045835)) (node (lf 4362543159) (lf 1080963973643681838) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 950367285863284792) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 140749300858916) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393685) (lf 927848738104918074) (lf 3825393685) (lf 3825393685)) (node (lf 4362592311) (lf 9150485880549023481910) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 882802293115224072) (lf 1990819) (lf 1990819)) (node (lf 1153060609606975724) (lf 1071957878195994680) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 31338833174537) (lf 11543101480) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 9298086860234290741312) (lf 13893181639) (lf 13893181639)) (node (lf 1117024664621465800) (lf 1153051256375050252) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424553) (lf 1153052359107919932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 16443138197) (lf 136350985551918) (lf 16443138197) (lf 16443138197)) (node (lf 1504262753983479822) (lf 950352989795991572) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 141303419347177) (lf 828760198708920370) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13758472331) (lf 105564660326464) (lf 13758472331) (lf 13758472331)) (node (lf 34638710399027) (lf 1080969471201902638) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 1044951125180874820) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1153055656032239652) (lf 2039929) (lf 2039929))) (node (node (lf 10738630796) (lf 954870336271843392) (lf 10738630796) (lf 10738630796)) (node (lf 175926223011896) (lf 9298276005921082507318) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 936852085713371144) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281792) (lf 17181573296) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 837764100167843978) (lf 113254932529192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614661) (lf 8855365006862502707272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1062946278613024782) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 140753461969006) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 34638441930803) (lf 102266124894266) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 950362886608748582) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 1044938478381236284) (lf 1990771) (lf 1990771))) (node (node (lf 149534520999944) (lf 107214866432046) (lf 149534520999944) (lf 149534520999944)) (node (lf 1548349) (lf 113256140750894) (lf 1548349) (lf 1548349)) (node (lf 16778936522) (lf 936826796945555464) (lf 16778936522) (lf 16778936522)) (node (lf 141303956283577) (lf 140751448358950) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 9445602264933595545760) (lf 8855355991966666555450) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1153049059901898802) (lf 3547567) (lf 3547567))) (node (node (lf 130304812916909) (lf 864793387331960872) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 9150539935839179931724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 1071971070053826574) (lf 139104127639725) (lf 139104127639725)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 954875282731991116) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 140751649718314) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329300565) (lf 17181573280) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295408787) (lf 878307492667850806) (lf 14295408787) (lf 14295408787)) (node (lf 16980091067) (lf 837769592691966006) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 1153011673687425032) (lf 942183) (lf 942183)) (node (lf 16980599027) (lf 1153024870108856362) (lf 16980599027) (lf 16980599027))) (node (node (lf 30239724199943) (lf 1135020368882270286) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 7600959383852160712768) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 828759097855115276) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375385) (lf 1098992670636671032) (lf 3375385) (lf 3375385))) (node (node (lf 34637770711055) (lf 927851479636181032) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 1117009263874277460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 828752502127525924) (lf 1957999) (lf 1957999)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 16308986035) (lf 136347495694376) (lf 16308986035) (lf 16308986035)) (node (lf 114912724033677) (lf 950357387305697292) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713644) (lf 114360619106346) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9597722763) (lf 116561319460904) (lf 9597722763) (lf 9597722763)) (node (lf 8120639543) (lf 900822184887795758) (lf 8120639543) (lf 8120639543)) (node (lf 2023623) (lf 140751649833016) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 8781478931584518651940) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275651919880) (lf 1080971125435793466) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228341807) (lf 8855355989767643299894) (lf 4228341807) (lf 4228341807)) (node (lf 7315726437) (lf 1098975075229401096) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609204256956) (lf 1062952877964492860) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 57728185999397) (lf 109962706092072) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 9298113881832055013440) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 855771899660582926) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 1062963874020294718) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 12416491669) (lf 900819992575541302) (lf 12416491669) (lf 12416491669)) (node (lf 131405666967755) (lf 14161412256) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347121) (lf 846777895753318456) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 918828891447050372) (lf 112161730093132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 67624059232307) (lf 954873077803057198) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 130856045379694) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 1044931881714122790) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764239) (lf 1080969474624847936) (lf 10805764239) (lf 10805764239)) (node (lf 141300197744825) (lf 7822284280641524072506) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 8781505937789120135176) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344281792) (lf 140753059053672) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1053944578863022218) (lf 136347495284776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662989) (lf 8781451897892126474254) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195197) (lf 1153055660595642472) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508519) (lf 918839888643194944) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422773448) (lf 140751649685542) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846332147) (lf 114361961283646) (lf 16846332147) (lf 16846332147))) (node (node (lf 18253709320) (lf 113262784528430) (lf 18253709320) (lf 18253709320)) (node (lf 1423205656265465914) (lf 1117009263874179118) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6241820749) (lf 1153002877594271752) (lf 6241820749) (lf 6241820749)) (node (lf 141303956054201) (lf 846773498377895978) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1466531) (lf 954875276826345507) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8855364999165921312826) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 738678309214519308) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 936852088934596664) (lf 3293453) (lf 3293453))) (node (node (lf 6936768500368374268044) (lf 102261024309288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 1135019264605683788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823917) (lf 96767761874964) (lf 132507057823917) (lf 132507057823917)) (lf 3342661))) (node (node (node (lf 4899020805) (lf 13087637544) (lf 4899020805) (lf 4899020805)) (node (lf 100617327796375) (lf 1135023665873649748) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070630109332) (lf 116011631509572) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 140753461575790) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1745045) (lf 927848737836482614) (lf 1745045) (lf 1745045)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (node (lf 16846250171) (lf 1044949474168602666) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811084653856798556166) (lf 1117009268907638868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205353373736) (lf 1098975075497836556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522841) (lf 1153052358839484472) (lf 3522841) (lf 3522841))) (node (node (lf 11142328850567594819598) (lf 1135017065582231592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710733) (lf 9298276022413756923988) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 1071946882005975076) (lf 7449960527) (lf 7449960527)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 12416606373) (lf 1135043453861691432) (lf 12416606373) (lf 12416606373)) (node (lf 936861435992506508) (lf 116012436520972) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363565) (lf 103365905481788) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13624270987) (lf 131954482479144) (lf 13624270987) (lf 13624270987)) (node (lf 8120639529) (lf 1080966172666970158) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 1044951124644003900) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 1153024869706203172) (lf 974951) (lf 974951))) (node (node (lf 1261056277933621256) (lf 900825489529700416) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819325111) (lf 954863183003811894) (lf 12819325111) (lf 12819325111)) (node (lf 7852630117) (lf 1153019370268934152) (lf 7852630117) (lf 7852630117)) (node (lf 210014909087806) (lf 140750240481342) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1400875) (lf 131952938975272) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9150666030031676768320) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1153011674090078222) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 1153052359242137662) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 16443220133) (lf 100067101638710) (lf 16443220133) (lf 16443220133)) (node (lf 131405532717199) (lf 950352990869733412) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789224625) (lf 1044936279357980728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3154239495) (lf 11544060000) (lf 3154239495) (lf 3154239495)) (node (lf 105015911276715) (lf 1135017065582231598) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 140753059340392) (lf 1007709) (lf 1007709)) (node (lf 141303956300021) (lf 6936804525309719674918) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10738647182) (lf 1116999922857476160) (lf 10738647182) (lf 10738647182)) (node (lf 106115557105825) (lf 9298023806540972556346) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 140753864360052) (lf 3227907) (lf 3227907))) (node (node (lf 130304007577771) (lf 900819985864507432) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 1135017065582428232) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314408036) (lf 8781478919489890746382) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 105015777091763) (lf 1080969475228827712) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 950362886877184042) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 1098982773421408318) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 131952334995502) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187757) (lf 138546787385390) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556802136) (lf 114359947821064) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445854497302812229816) (lf 8560090984400371990570) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773348921001831055364) (lf 112163273048140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 9298113878533520130106) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 846764700271607820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 9002857885863061717048) (lf 3408145) (lf 3408145))) (node (node (lf 8707709974640019669132) (lf 900825483422728232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 954876377143345230) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 846773496901500948) (lf 139104127590573) (lf 139104127590573)) (lf 3424585))) (node (node (node (lf 4899282953) (lf 100060054863912) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 1117024660526923888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 134154580000884) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 6936723459416915230756) (lf 16980549875) (lf 16980549875))) (node (node (lf 188423) (lf 1080971125167358006) (lf 188423) (lf 188423)) (node (lf 16980091053) (lf 864791190456238134) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9002758780282980319240) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 855781797546934322) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100066766635142) (lf 136350381572192) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670172896167502018) (lf 918839883542921280) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803301) (lf 6936804511016068513804) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 936856487249608764) (lf 3227941) (lf 3227941))) (node (node (lf 131954281685164) (lf 1117004865827602472) (lf 131954281685164) (lf 131954281685164)) (node (lf 12249124504285601153092) (lf 9298276037806919712880) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 801732003874881574) (lf 7449731119) (lf 7449731119)) (lf 3440993))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (node (lf 11289920815357227327522) (lf 1117005965339246632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912724082885) (lf 116012436488200) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436268774) (lf 1098969579281874982) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13422895236) (lf 105564055535656) (lf 13422895236) (lf 13422895236)) (node (lf 9076653868811560468630) (lf 918834384642424878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 1098994319501459506) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 1153014974101405732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237127) (lf 900822190994817082) (lf 1237127) (lf 1237127)) (node (lf 35738356244527) (lf 7822320307239519846454) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925315) (lf 828759097586679816) (lf 1925315) (lf 1925315)) (node (lf 141304224768237) (lf 114361558761528) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 31338833174565) (lf 1135039058432458864) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 927847082797678656) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 1153025967607234572) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211559) (lf 140751448539196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 16443220147) (lf 116559775957038) (lf 16443220147) (lf 16443220147)) (node (lf 61028197523471) (lf 950352989393338382) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363537) (lf 130853696176238) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5167489029) (lf 102266125443130) (lf 5167489029) (lf 5167489029)) (node (lf 16711688377) (lf 927847081589604398) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 140751649865788) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 1153049058962374692) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684894349) (lf 918839882200670272) (lf 12684894349) (lf 12684894349)) (node (lf 1441187619047702584) (lf 1135007169977778230) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 8781478916191355863048) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686273) (lf 127557308907624) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 102815948431499) (lf 105557411610664) (lf 102815948431499) (lf 102815948431499)) (node (lf 12101460469257547055112) (lf 9150503904843137646664) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846250155) (lf 855780695753605134) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 1153055658179723332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675118133396) (lf 900822191598796858) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1071970524325265550) (lf 140751649669156) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9445818464107209818288) (lf 855787294031331388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13892706439) (lf 136350985551939) (lf 13892706439) (lf 13892706439)) (node (lf 1126004373065261234) (lf 1117004865827602478) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1728715) (lf 6936606350433440595976) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 8560136018197622521894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 141300197630113) (lf 9150485882748046737466) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 1098992667415445512) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 1153024870645727282) (lf 3326211) (lf 3326211))) (node (node (lf 97318390243469) (lf 1080963973643681832) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 927853679867445324) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104396091627) (lf 936853185627668494) (lf 139104396091627) (lf 139104396091627)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091735) (lf 1117002670294368328) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 1062965521945559082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 129756332032108) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704425477) (lf 138551552344110) (lf 5704425477) (lf 5704425477)) (node (lf 16980091067) (lf 7379535399074901999670) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 936838891573641224) (lf 876645) (lf 876645)) (node (lf 1024123) (lf 8707691958588081111082) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 954876383787122766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 9298239979323086733370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 1153011673955860492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178773) (lf 8707746009480191049784) (lf 3178773) (lf 3178773))) (node (node (lf 34637770743823) (lf 1080969471201902632) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 9150666037728258162766) (lf 15772278987) (lf 15772278987)) (node (lf 8855504637150434525356) (lf 1153049057888632852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1117009263874179112) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 950350790235832332) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 828755800662409258) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2885787659) (lf 112163272884264) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 1116992771199516718) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 116012436881464) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 1153019372147982372) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825393673) (lf 954870335869190202) (lf 3825393673) (lf 3825393673)) (node (lf 4362592303) (lf 9298059833138968330294) (lf 4362592303) (lf 4362592303)) (node (lf 1597603) (lf 114361021562888) (lf 1597603) (lf 1597603)) (node (lf 1153060609606975676) (lf 140749837828152) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 57728185999399) (lf 100067101294632) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 954868680561950784) (lf 15503794375) (lf 15503794375)) (node (lf 1117024664621449416) (lf 1153052355886694412) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162411) (lf 1153055657642852412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 12685090981) (lf 138550008840238) (lf 12685090981) (lf 12685090981)) (node (lf 1504262753983447054) (lf 116010289102868) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507057856721) (lf 846774597218435122) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11610988677) (lf 105564659540032) (lf 11610988677) (lf 11610988677)) (node (lf 34638710399019) (lf 1116998268757737518) (lf 34638710399019) (lf 34638710399019)) (node (lf 729161) (lf 1098994320709419076) (lf 729161) (lf 729161)) (node (lf 66528440393833) (lf 828759099599945766) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12617777300) (lf 105564055797824) (lf 12617777300) (lf 12617777300)) (node (lf 106115691421873) (lf 7379562422871689527354) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 8707709954294892953608) (lf 15638241445) (lf 15638241445)) (node (lf 141304157634752) (lf 1062977067220303976) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1053944578930204834) (lf 116553870065704) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147973) (lf 9150512912042392404040) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 1098975075632054286) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211577) (lf 140753864622196) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772796967) (lf 1080966176693944378) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 950367284655325222) (lf 132505178579145) (lf 132505178579145)) (node (lf 8255348851) (lf 1062952876890751036) (lf 8255348851) (lf 8255348851))) (node (node (lf 149534520999944) (lf 107215269134382) (lf 149534520999944) (lf 149534520999944)) (node (lf 68723839311931) (lf 1117005965339246638) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321749) (lf 1152999579059339272) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 1153049059096592422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595480224) (lf 9150503897146556252218) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257863) (lf 1153052355618258952) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 1153052358436831282) (lf 3383707) (lf 3383707))) (node (node (lf 130304007577741) (lf 900822184887795752) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 9298113888429124780108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900154029) (lf 140751448162318) (lf 130307900154029) (lf 130307900154029)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 13086605347) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841255) (lf 112161729544268) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 116010423550002) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681444) (lf 140753058922600) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 8855274924974350483510) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 6272640657369000624136) (lf 942187) (lf 942187)) (node (lf 16980599019) (lf 1153025969620500522) (lf 16980599019) (lf 16980599019))) (node (node (lf 56628540203047) (lf 116561319559252) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 7822320312737077985344) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 846773496364630028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 140751448506424) (lf 3408153) (lf 3408153))) (node (node (lf 61027123585063) (lf 109957605818408) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 1135023662652194900) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 846766900637040676) (lf 7584211023) (lf 7584211023)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 138546787385384) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323533) (lf 950360685840629772) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723713640) (lf 140748898172970) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11476770955) (lf 10939531304) (lf 11476770955) (lf 11476770955)) (node (lf 4362543145) (lf 918836583665713198) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 950363987596787772) (lf 1630359) (lf 1630359)) (node (lf 991351) (lf 1153022670682914852) (lf 991351) (lf 991351))) (node (node (lf 1261056277933637652) (lf 1116999922454822970) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309039) (lf 9150503894947532996662) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 140749300629512) (lf 7852597349) (lf 7852597349)) (node (lf 7986864191) (lf 140750106263612) (lf 7986864191) (lf 7986864191))) (node (node (lf 57727112224777) (lf 112161729380392) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 1080969471202164800) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 114359947870222) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 1071971073275052094) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 16443187365) (lf 918834391085056054) (lf 16443187365) (lf 16443187365)) (node (lf 114912858300559) (lf 14161674400) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 855785095008075832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 113262785298510) (lf 1171471) (lf 1171471)) (node (lf 33539064422427) (lf 109957605818414) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885001) (lf 17181573203) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 1062946280223637542) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112087) (lf 1080969471201927232) (lf 12819112087) (lf 12819112087)) (node (lf 106115691323553) (lf 864793389479493690) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 9002866866674037407752) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1071986465498316908) (lf 3162371) (lf 3162371))) (node (node (lf 97318390292645) (lf 138546786975784) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 9298113886230101524552) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 1153019370671587342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244349) (lf 1153052362329145452) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 34638307680295) (lf 927847087897952320) (lf 34638307680295) (lf 34638307680295)) (node (lf 131955422757064) (lf 116010289283114) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443662515) (lf 1044939577892864062) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 116561319460910) (lf 1204243) (lf 1204243)) (node (lf 173731159187514) (lf 1135023662652096558) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389369941) (lf 96767761776648) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 855780697632653354) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 954865382027067450) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 747685508469276684) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8560136028093227171896) (lf 3326221) (lf 3326221))) (node (node (lf 8707709976289488486564) (lf 1080966172666970152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 9150666036628746534988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091597) (lf 855771900063236116) (lf 139104396091597) (lf 139104396091597)) (lf 3293511))) (node (node (node (lf 335881) (lf 10939121704) (lf 335881) (lf 335881)) (node (lf 135801968418983) (lf 131952938975328) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 14161674416) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 140753864228980) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408773) (lf 954870335600754742) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472877) (lf 7527136373262611120182) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990885) (lf 936839991085285384) (lf 1990885) (lf 1990885)) (node (lf 1135045111048913082) (lf 140751448391722) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 88859811120682653817520134) (lf 1135023667417153620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 9298059838636526469184) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803303) (lf 140749300662284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293467) (lf 1153055657374416952) (lf 3293467) (lf 3293467))) (node (node (lf 132504104607917) (lf 954875276826345512) (lf 132504104607917) (lf 132504104607917)) (node (lf 59929625468997) (lf 1117024657037197408) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960495) (lf 140748495519780) (lf 7449960495) (lf 7449960495)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 12416606357) (lf 100067101294638) (lf 12416606357) (lf 12416606357)) (node (lf 1062963875027697804) (lf 1044951121422778380) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192107217) (lf 107763951992900) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13624500363) (lf 136350381572136) (lf 13624500363) (lf 13624500363)) (node (lf 11511308769138242404392) (lf 1116994970222805038) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288981) (lf 1062965523153518652) (lf 6510288981) (lf 6510288981)) (node (lf 974903) (lf 1153025969217847332) (lf 974903) (lf 974903))) (node (node (lf 3959644171) (lf 900825483422752832) (lf 3959644171) (lf 3959644171)) (node (lf 105565935583414) (lf 8855392018564662329398) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693637) (lf 7010591485112017682440) (lf 7315693637) (lf 7315693637)) (node (lf 210014640652350) (lf 114362364067908) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10994520702000933650442) (lf 136350985551912) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333745221) (lf 9298239982621621616704) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 8781397854696597929998) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 140751448604740) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 16443023509) (lf 1080963977670688822) (lf 16443023509) (lf 16443023509)) (node (lf 1071971074416656582) (lf 116010289233956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419117745) (lf 1062950677867495480) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5301723143) (lf 11543511107) (lf 5301723143) (lf 5301723143)) (node (lf 138001528610995) (lf 927853678659469358) (lf 138001528610995) (lf 138001528610995)) (node (lf 680011) (lf 1099008065611399276) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 8560118003799113007142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12751995030) (lf 1135014321366990912) (lf 12751995030) (lf 12751995030)) (node (lf 141300197728433) (lf 7600959380553625829434) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 6936804531906789441586) (lf 3252619) (lf 3252619))) (node (node (lf 95119232770189) (lf 918834384642424872) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 9150666034429723279432) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144652) (lf 9002839848374808018958) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957927) (lf 1116998272247857216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 950363986388828202) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 140750240350270) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 131954482479150) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 1117024657037197358) (lf 12953559227) (lf 12953559227)) (node (lf 193520556802136) (lf 140748226887688) (lf 193520556802136) (lf 193520556802136)) (node (lf 9187586568371679461560) (lf 1153019372550635562) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10773348921001831055364) (lf 1080976073842098252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 1080966172667281466) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 855771899526365196) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 1153024871048380472) (lf 3440913) (lf 3440913))) (node (node (lf 8707709976289488437388) (lf 918839882200645672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 8855392031758801862734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307497500845) (lf 114361021661204) (lf 130307497500845) (lf 130307497500845)) (lf 3244363))) (node (node (node (lf 9195012228) (lf 107214597963816) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925158) (lf 1135043457082949752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 17181597872) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 936839992964333604) (lf 16443662549) (lf 16443662549))) (node (node (lf 450583) (lf 1116999922186387510) (lf 450583) (lf 450583)) (node (lf 2072765) (lf 8855301946572114755638) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 1153012773199069192) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 140749435174962) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 126456052375714) (lf 136352529055840) (lf 126456052375714) (lf 126456052375714)) (node (lf 7822338331541218279556) (lf 8855355995265201438784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388489) (lf 1153022669072302092) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260709) (lf 1153029269363392572) (lf 3260709) (lf 3260709))) (node (node (lf 16107700401) (lf 1135019264605519912) (lf 16107700401) (lf 16107700401)) (node (lf 12249052438445024641036) (lf 950352988990685192) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110620845065368920025317422) (lf 846768000148668454) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p35867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c69183230dfa19d441d873f0f6e0b523b3c4f304aa053c8154739932e334c80a825514d634ec6028d4708ca053c39c824b207a14d40b3800d02f91ce64cb901514d634ec6028739044640fc696473999a6351c23280371a32036445a879b0e721d9c0744c05932e334c80a901f1a4608ac11e8d191a5a0364156824d064608143cd864f8e721ecc168439b8b3e06c212ac2551a8e0e6c32748b581b208122f5c1e10bd634021cdd015073622d468082551a8e301480a82551a8e14e40a79029801e059a3d0c7410f4130160a782cd035a3fd411582c68bd707bc0f685ea916b405480f8d23073634cc1918cf704aa351c29c8149029e0784157874f19921dae02281668e9f023c168819f0e7740e43d9439b84aa351c67b8149132e334c80a901f1a460e6c6a1823d1a5a1cec680874f004e01140268cc91a76023c28f83fb205202a468c875101b2093c15887390f3608123a7c2551a8e14e480a874b829e059a39dc2551a8e0e6c29c8cf7202a053c0b38d43029e003c022804d0362332469d84230b4a0fec45a8d448c9f08f4696439b9a9240541cd425599ee265c6699015203e348c0a786610ed6094469982551a8214bc53581671a760114232903d0c6228da12ad015206e346480f8d2304a234cc1118d2d04aa1bf46a18d4907370ce481d4255a02a407c691818f0a8a1ac428b899719a61cec2b88399107219d441b8739202a407c69186b10a2e265c669818f0a8a1cec2b88399107219d441e87410fa215b412a825304a21984820839f073634ea1cfc35b009a14ec1c0439b932e334c1cc8839202a145c3308c05180e0d541b08037073e0e6c1b584850fde1fc43a7874b0ff2219c23b864f1a860fdc26d8a728c9f201c30885450a2e052429a85e70b2213c4327871aa083265c66983ef208234ec1aa803706d5410680a901f1a4609446998997180e0d6c026853b070611d425a86111a920ce4399483988c6119469d87b586b6013429d83828e77405480f8d230d62145c81b8d19132e334c408873b0f6a207441c86750cde118c23284ef1a760d6c026853b070a0fbc11190410b86350a820cd2d05b20c846a4903b8c6a07f23b5c76b19ed20561118d2c8ed7405480f8d2314d634ec291903b1a821ac4691818f0a8a07ec308856d102a1d043d8829f064207e23a2c7450ed540fe4cb82cd026540f66648d3b180e350c21183fb08ee29b281dd015132e14bc81b8d19029e088c0b38045026540e6429878ea06f05244cb8cd3202a407c69180d90ca2093c104879b0e721f3441b8a6b1a760d54291803708ca19c41b486ad0d620e646a08d490c7616324cbd015029e01244cb8d430a6a059a3cec78710aa1e72815c24b02fd265e4cb8cc9024633724cbd02b1a02012480a8a6b014616b480a814f1a76108c1fd8167202a407c691814f09e613d42978d41132e063c67b9031830200540d8502b811e40ac11d8d2ca05b12341425015a02a34ec29d81c91a86071469681c7199206dc6808163011e16548158cd3205a34641158d470a3a351c37e8cd3005e023c2ca8c07206240d62e190338152208c3aac7f70ea940c61ad83ef07020e14817c4b308e940b6017835b011e052c15880d9034a1e3c39c87510ece02a407483ef08c60e12815c595029608d4114823f1a4634646a382b10a3a1bf432881a50f1e1e4c39c873f0f6620dc3cf82d30cde0a3c1035015838e33240db8d01011e07246a1859502960714696851f07f600cc8148d190562069480a878ea05300cc1aa82290456334c6a3846501520dac813c753204b210c3e750158e724052811c1390255407e0a78a6b1a76407c00780270092334c10e8237045e34646a38d2d029a0364328846501d21d9c39c879b04160aac15881ad1a01408604780a8a03f29ac69d814f02ce08d410e8237045e13d4289853519a634646a38d2d1a860364232814d0ca21bf433988370e721e6c10582ab056206bc6804a6b829e013429d8166946f07f419b8cdc916b289445a81e503e234046668a37013606b251bc5a51a8a28945358cf703de34cc80f831d146d407e0b58996a03b207c80dc8430ef929ae2d285a9144a29ac27e88b5203301a40c04a6b9a8a110c2fe8a6aa02f148401a8160a02b1d4405445eb999a351404d85a5036117a62f484f50bd5404e0a5805903c605d2808c3631a75403e7c383231f31403602a854502e9402e50d8a190cd22832804c2fb02c603c41245007813e1332802c487013a1332801c09b0b3e06d2800c32b1092212c3e1458f8c7216362c784f30b193ffe31f81fe9ffb0efc1d7849a9ff716943044ff998ea126a7fbc2bd043214140da4ff58b4e06c27f9c2cb07af1bd4379851087a30f5c24483d08b470d6c2378537070916862d185a109993fc61f384cd0b42111a7f7c7fb0aeb216c3f545738aea13942b94fed90b61fea7f5cb230b6e2c9a7f4c3db07fd3f9e1f484469fcb0c745454fe389061c6a7f0c38d07c211242204fdf871a11127eec6f10e253f6e1f0841a9fb333c4683818f1a2118362d281b48c17183427e860a9faf06c42d385a909993f562ca85bc9fa715042cb85fe9fa3040c0a14fcf8b9a17742884fcd89620a5435b4fcb893e133c26f4fc989a20ffa7e3c4ab09c53f162688fc38956136a7e0c09909993efe0a581e9055e06827dec14702b9) (ReplayFast.packedGroup 6 0x51c290803102c21dfc414883d0efa210c3a9815509ee1414285864d0cae06d46a3800f01121bf4339903f015106ae12581bb199206e41118ce7028e06f46a185210062086c69181610efa210c3a9877910a61e140aa8c070f5e003c0108089035602a412483ef07f634ec29b838507021444236853f0d520e3c1ea849b0aa2152c1388cf71a8a426469947af849606ec66481b91a5a086c691822319ce051c0de8d430a4200c40b0877910a61e143bd88550f5e05540da860d09ea13f428385911a8a425c37c86fd1a8e352484d8d330646427c0ca8d410c76301284fc21b1a460a7c3568cdd068e1cba84dc24b0446339c10d8d23028e09bc67b81870a8e05cc0f89040a12f088c67381470a4200c410d8d231a5a05843bf8829107a1df442187b7103e301c16c85c30b7a1cfc1918d4907de0fec3088d411a6634ec13882731ffa0df42c284630d5a1b2433a8d46a0f3086c691822319ce051c0de8d430a4206ec6648031037234b40b0877910a61e1484a877d1086207c0aa80df045a351c37e9097213634cc84e8cf7030e427c125821120f206d430685071a8a00942a3805102ed41e610d8d230446339c0c38147037a350c29081bb199200c40b0877d1086207c3bc88530f0a055401081ab20f214fc27585450a22170c6a083fb0a5a34ea84fc0df02aa301c10c8ff70cba401a84ec15504de08647fb84ff002a061284dc6fd0446339c0a385210062086c69181610efa210c3db832305b142660a3818703de05ca84bc22319ce1484007804b1a760fec2e18591036942561118ce7028e1484018821b1a4605843be88430f6e0aac15e8d3306460b42849c09b036142463c2878f02f1423e81c87788fa71fdc3e9508d8112023c68081bd0735422e80a8778a113051c0b0508788221332842c18b19ed420e2ca808f09d240e40d15081881e133283fc5450ae141f60dd81a1812e06b20bcc1e1055e06840cf84eb000a05e283dc5950b8541e60aa822319ce051c0da801d01360864666824b00b205da83bc33103fd41d60dd81b28e7f184c39f50738446339c29290728437343c10f8cd3043634b41108d470446339c0a38525006a05843be8843103e352483a90738c2218a431a9072a0eb343c6a4834303fd41ce6a28d430dfa1cfa838c35508ca0da2837c79310861df40b0506d82aa13f4282906b830a005c10c50699a8a34cc7dfc5971f7d419e0aa8015003a061427f8218a0cb00c466981291991411e298822319ce009c01c8035006234ec6698cc906b611bc823479f828e14940ad473f8b2616f235fc77d10861edc16845a38c22178a274c08f0446339c01881470ef213a40d184e702c113a63bc822319ce00c469981470f261cfc3cf85a319ee05840ac84e90a4214940c38d431a8e343c69181cd1a5a0abc1108d1904ae081a2d1c7790446339c0188d3320ca35042d181831a3109d630d8588830715440a8822319ce051c60381610a26148429285271a86351c69d865706b614442e585870b121afc7fe827500da060a2d1d0651a8215440a887790446339c01881470576058427485130a42149429382070416350c6a38d3b0496093406c81831a46334c00686cf0b46176c2c350658ef2088c6739063806241860a3851b02c1417e03781829083012c2d147498e92210236dc6db09161b8a409c843102541760a587850f1e05d400281a28f131e4c3c490128c9f193c3c7505b8a0a181a39bc737001541668288d32a0af05241278206a0ab195c6a3505390861eda828c13919b9413e2d384cca09b210c40f504b824e3372824c35b208f10641c2436b86aa148c232836a881b1034266479b90a61e6a3bac11b0e9b1d343ba50458996107a41fc67301d21d1441f503f87de40fa821c5930a8216f4278881b10a6201a820ccdd0272333281fc46308ca40f61c28d3aa0770d6c1c2474190421d043dc82d8a06f1f44414883ca063024480c8ccca05705f40bf801509fa06d2814c17f203f15446a042238446343a412c749104940564298784980b1b242c349978c3a35223c4c73f0f1122d630886069073178c40ac59b0b3a133239cc5990c0d0b56288802502f6144401286a902160a1212ac78710aa1e42111c99719a6405480f8d23029e09545358d3b102a1d9c68082231a660b540b3800d030205f42a8824b04de350468c851901b21ce41588d2d047a351c23286b10ca240dc1044739a02a09543b38d01044634cc0a782d502ce00340c085571a8a165c0be826f1a320114664808f049620544cb8cd3116a1e7c39f87930349088e12a88150e72088a16ac99719a614e46a3901504aa29ac29783d11072407c6918d410d62144c27987671a02205469d803706aa053c0bf818100a201a46668091180a0b54699826f1a320364328800b0ce240ac39b4c058496265c66985391a8e405412a8a6b0a5e0f4441c901f1a4635043588513102a088c699826f20751d9e0a7876702ce13cc27a9030902b40540a7814b029a340468c876702ce13cc27a817f041a06ba3b3c00d001e060427e81b08e7340540a782ab05aa34040d781ad09ea40a216ac2af0576205468c4223932e334c80a8a6b1a7630146a384650a46407c691814f0e7201140b3852f0a6a35046a186b10ece0b5469682232077346432888b5206f19c43cd902b90a620da16accd308ca)) (q (ReplayFast.packedGroup 6 0x57e81e8c050ef2214c3c281cb1a02057c6a441cba07a058400181550446339c0a381ad035e007404d85050b4a086484e8ccd1a8a092c67b81f100b205c20afc161207a057c6968c050efa210c40f877910a61e3c0cf822319ce051c0e590730c52351c6a2822d0306408c66641cb82c20ce4113415f844a0584197822319ce051c6698d4902be350c80b877b10aa2044113903d0c7635043dc833e82bf088c673819f199200c481e800302aa423431a870b02be17a43be83ef108606863a980a8833f0554001819f034234040e5904b1a59072e8148d43207a30143bc885302c2055420887911a8a165c3d78cf704de01a40e5479182c2000c326c621146d10468148d43207a067c602877910a61e3c0b0800302aa088c6738147199a02443c88cf704de19340c18d450aae18840c28609002e01bc10c844109ee10442f35029a07a30143bc88530f1e05840aa822319ce051c2ca9029002a022404a9031034540a60b090412052165481e8c050ef2214c3c78161000605541118ce7028e02443c881a319ee07ac1378d450aae061400680b4a05316541118ce70a4240f4602877d1086207c0b080032051067e81e81610446339c0a382ab057a3404602877910a61e3c0cf8d430b2a40fc0d2502987de16fc3088a36833f058415e8d010446339c155903d180a1de4429878f028e40a40cf903f8122410281ec1610436348c1118ce7030e065467b84e91a8140a60b082bd20523402818cccd03d6078c6a28cf70aae09bc0c25029a0a233340f590290b323512814c1eb03c6351467b85570c42181a80fd0530ef9058680f8160980f12dc24d41618006058410d8d23180e264c146898e980f086c69181550446339c0c38195205233da0b0c20d02c117ae034806d02850cfe1118ce70a361844314856d0a823512113c00303f9079e2cf81ae82c334cc2f581611a5a407c60341618436348c1118ce7030e33dc0ca8d410aa240c400181611a86079c31885290b1212dc11386dd067e0802818c1550cb609dc83545eb9a66000c2f58d01206234b4001899119ba0cf41848992a0630abc4c845eb8bd634ca0afc22319ce051c11382251a8e334c292803502bd17ae0018155131a06b40d785eb002a13f40c08cf6a03f33741a38d48980f086c69183230006055452282af1a02088c6738993030e06bc67b84fd180d079e31885290aa2161a0b0c22319ce1484001821b1a4605540a3818719ee15443ac8ccd180e34042ca809103ce068c3c988430efa058480b9064980f06b400a81808f73086c69186b1044e351a274c15504de15440bf41ab8b3207720c1c59703d602440d14003835634043dc8cf7000601a40c1901e839740c40c24183830606ac68081cb180e023c66441838f7233dc001806909d206ac6808183203f407c696503180d213a4602877910a61e3c2ab8d451f7e416280fc4e9180a1de4429878f02aa06040be855704de41a23acc551203113a610d8d2302aa088c6738195203e06020c1c1ab1a02072c664822319ce00c40e68d430a421ee467b800302aa051c0ae877910a6060c69981e91a8a155c80c4183835634040e68d430b2a088c673814703963324047878f034a0aac3dc8cf704de0cbc18f40038f7233dc0d58d01199a000c0f381eb1a663514061c5570d91000e0d58d0101221ee467b800302aa088c6738147180e34b40c184e904de30143bc88530f1e1d640d185950b2e350c6a286210aae18240c2842500a2030a602c22319ce051c60244e98446339c0a38d33055e067c3c9878f1086214c3be84e902b6332429081cf1a85060e10d8d230446339c6038d2d0f7233dc00181ab1a0205540a381951a8215443648d3306460abc0cf87930f1e210c429877d0f6613a40c182d3199200e40e78d3b1a860d6c29686fd20aa1442603c1ab1a02088c6738147039a072c6a18cc90a421654018906f03451ee60d58d010436348c1118ce7030e1ee48288ccd0f2301640f181470f2205d427284eb02b6423c41e4791828e1e143c3885310aa1de43c8815b09ce20f23dcc22319ce061c0a38d3303c209443dc8d2d2122214c3bc8c0582b61e7c0ac85211a8e411c6a147b98446339c0a381cd0396350c8418cc88373019c24d417990521ee2001c1ab1a02086c691822319ce051c2c881b91992073c0e58d431a5a14840018cf7030e056c3bc88530f0a1e3c0bc8d33208220f604881e303451ebe0f2854720b919ce314833903fd05e612881788007086c691822319ce06e466481cb1a5a073c6a185210b2213f40d58d01028e19cc0b080030d9234cc19182af0c9e0692364c15504de05fa339c1cb1a5a16441118ce7028e1de4429878f0ce60694155864c8ce713f40aa90308c9b16441118ce7028e0694157864d1a6506e62c881ab1a02088c67381470062023c0dc8d43039a16646968d4503061de4429878f034a068c7df82ab03ca34cc67b864d84de41b20c1c21b1a46088c673814702c2056428d81871a82060c67b43858ed220a43bf41b98446028c0d585ad05f607720d5c21b02aa088c6738147037206f40dd8d2d1a863324290803102c21df43bf88431052207c3b4909520f2334c1c281ab04320074008802301ae09240da860d01d213d42c88d4508c619342e185bf0df2184c3498d490d923502326c3ef07f640f21c2c22319ce) (q (ReplayFast.packedGroup 6 0x21a87dc4590cd211aa87cc68f08e943be1f08456a18b264c04384db133e042409f8303218a218443187bf05360caa862c0870212021c862813f21de264287bc0f521c143d634b830920a543ce3c78328a1e30c2419350ef89b6267c876c30321d71a5c375871aa1d30a6c873c6970d6d1fb623587eb0fda216c401884710ca2174817c6b30e32184c37f42e18aea211a043c08705e20b82666c4a9131f134c666487588b640ba170c087028a0b82439c45906c6119a386c8630f4d0b8617089a10dce136c4cf898f0d3204bc4398fcd0e1a2112439c2e11342136c4cf866901ea2662170c087028a266c26d899f0952021c17c898f10e621d4098812f0086038c07f8295022e1db43b8886310961e9c43087fd05c23f2c1818999027e05040768107012a00924cad05d10891fbe43187ef0909021e4c784db133e264c1478699133612a415480ff132a268426984df10021ff4401884b0f8e213c3b88fcd022e198433480e31332116c23b8a6b04920b341728087064d26564cd898f13260c344c78993132a218c3d380ff09b6267c147869904b2080c4c78993132a218c43084db133e0a3c34c90e720d21b94375899105da0b1a4cac0ff09b6267c254828f0d3221143b687f91f9a1c2c08b8fcb0cc201e40718999215612cc4ca47c98f961f22873c4db133e12a4181871b21cb12f426f90e39002200c3e3832aa1c30bfc09750d990d21f9e41887e6a16b01e408d509f87c210fa825c6991a6f1bac51bc313133b1c6c4c6d07309bd1c3643188610e190b8626d899f0d321c6c37286e70dd626844c882e1218e0c6407c82c704060a5412c44db933628dc26d87251342134c7e187f910c6218437381450e1a41044c744dba096123486c898f0d4a264c85a84db06060c24140820d1321136e82584b7132a01e4042898d13421b9c25a89991f961ff442587710fba1fec42d88590ff2218c43084cf093a43644c7899309b63f8c38d811508fe0e9c232903f1a6e0c744c8498d946e412c25a89991f9620143e587650ff2218c43090d9131e1c8c4ce909f06060c744c8898d0dd6408a825d0d9131e1a9485a84db20961b7a86fc45f099943762a88588a097157c51b904b133a18e42c1863b132a021486dc0791a1d412e8258fc6a1b342cc4c950d79f86435640088030f8e0ca251bca37028a28dc26d90b50db60bc41a881fb0c7a39b22bec5770afa4236376870e946f266c4c984db211a264485c89a1216e263c26d90b50d4a1b74246831d146d423618486eb09b642d436d855f095642cc4c786a50dba12dc84689950ff21ff403c8863109621843ee871b21a711fc1d450b3851a42ca868c0f102cd433e16783288b8f1a9436e457d8afa171c28850cd8902045282fc07902291c3634f905e8b8f171c377870ca197129c26e50c98932431e18c813ea097200440188332096185a862c31d027d417e82f871aa16b0a9c85a47a990961ea2861c11721831ff485fc84b0ee13ee62db8fb8a17b1a8c3508510a16b264c144899b216642d285dc0ed004942e637882ed0e1d42ce18690b2a16f1b9c269906920a341cc7e1483b861a4144834478f8f1e2182337c66f0f6e210c41d50b58546263a859c32b0f7e1f1c431880310c2200483490b1897a3f0a857c303065542b61728132a157116c23a447186da11c2854c7f909c1429e22d8470a14b200c40050a3894a045a850c2ff0e1d427e24684b7132a01e484ec0d3213702dc0a14087860a2642042c085001a021a846c4b5211a266284cc28d065509d62a5852904e9425e03c83a6a12b19ec3448510a1230834162503f8dd20b3c3805017841a0b1a26dc4db202d408e2f8871c89b740fc4c886610d1626648488993028a1a2c4cc899b09ae127c81184daa0830c6c8205023a0461a2c4cc84d70cc2266c24f84590ff6216c3f5906508d5424616784d70f0a216442d87fb211b3f2c4cd476f894a11643b7476b82661dac12047ab8f961eaa841c80110061f1a83cc4b70b061b82669ccd30fd541ce3fc905d90c6218281fd03f20ba05144c9505d93361a2c4cc8fcb0ff2218c430868513421b9c82e9069131e41be352810920d708341518280a0d31a7c186871aa07f1a2c4cc90230cc240fc4cd8fed20cb038c097505f862e263282ec303063a1c6c34f898ea0b30c748205055861e2632811d0230d162662829c71b20a3218443187bf064d412e2f8898c99ef134c3c28cf710b211ec42d90478ff6137a820c109027d40fe267899aa0471984811899aa07b0e341ea5023899e0b3417f82e5204540c642d8858a0530eac3edc7eb10b61f6a811c9a113221ba43808c051f95405e34289a09fdb116424f846b1a8f3fbc7e54cf78dce1e1438d885919a7216c432476f88d6045c3f5885b0edd333638084df180b3fb442c4a37841a0a02343c45b0d0e168428847b98cee1a0428847af80e6034a3c8c8011006213a3c7c8630f7d1e16373870082bb00e40ae477d896611ca3b9c36d08e51c2e14d84b102351936373871c8ab7156c2ac849a88231694303433f82a2156c82f42278a1213f40318180844b213c4018772839714a42f3419f808600920b0c59f012e070c0d9415f84a2151c84c40039a1e088c673819f199200c481e81610006051c0af82ab057a34040ac808f0ef2214c3c781a50b2a165c6a1864d1a89) (ReplayFast.packedGroup 6 0x22b445884b70e621a1417f86df0abe15ec2c0861922b24432371c08700ee296c2558d03208634a404284b70b061b8437186a5146603fc10d811b14b21dc4341884b14c21ff4883c4d309bd410e52d8d03010e01dc255872314c2134c26f87fd100a212c3e587710eca046c07c8483220a3d9e181909c9a5f02dc0694d03810e01dc25582011f8e1ff48938f071a0e31c442584b7076a1dc408d80f901fe126c3528a328afb1a1417f857d0db5297e25a847588b603d423a4a45871e126a511c363074d06ce52d8167036612ac53084d309be0a8c51980ff05121ff44258771023622be03b808691570f6c1fe44758d1611d23b5c0ff0ba312ac3b5811a843712ac2e88fca8367086c0d947a787c2107a3bac1130ed71dc442587fd1f85086e25a8a59010e086c529807d051212ac1518a331f9603fc2e8c7751009086e25b81b3810e0a2415190f9146629647e587f910c61e9c07f869f1445059e52d808714be059c0d98a6109a6086c8b24561932a1ada10dd16f09663d9c52c41b394be296c04381b322e6294a0d9ca5b036643e452c8fcb0ffa212c3b888011006213c154808714be0a7425585d121f229647e588011006213c043829d09561a5c35c86b70abe042433087fd10961dc43fd885b0fc243e452c84cf05fe021c03b811301c6119409980a30ed6086c01d807f0722017c1e6814314d6441a0d9ca5b096629640438a5f053a12ac7e588010ffa200c425884f0ee217442598a591f961ff442587711002200c42787fb10b61f843fc886310c2133c17f86f9010e0a7425588ab115a22bc30886970d721adc2af85610cc2199403b811301c6119409980a30ed645d40068015016a175c38986e509961bbc378871b0e32106c52281b320860f0468182af1a5d45d604380770436458601d807e8ed7113c226916114a9086e1e88a6b0436091a0b3ca5b02ce1dac0438a5314be45ce2b4829d09561a5c8b8c6b91092212c690c7fd09c51dae2598a5914be296c043876b1ece29823b5c76b14bd174652e85650ba11dae7e587fd10961dc44008803109e1fe44318861091a122c043829d095622b434b86b70cc20bfc03b811b022603fc0718465146609243b5813314d608340228d21148a01fc03186eb050a0c0c38d4167810e297c52d816714c245be2698f6714b2116c8bb8087053a12ac26f88010ffa200c425884f0ee245ca7b3c4ab1f9620043fe88031096213c3b8917482cf45bc52d8a5f02ce297c0438a5d0aca133c14e84ab09be20043fe88031096213c3b885d1a2e21ae20b3c69714b6133c043829d0956137c4008803109e1adc35c86650cd6198452d84cf0956137c3fe884b0ee21fe4431886105fe184437c8087115622b445780770236044c07f80e308ca28cc124876b026629ac1068045148a059c37585d10e32410c7b351778cc203d423a5175853a19a48b9c6b722e3120c899516f94b243e622d80f521f145b61c6849aa2d71b9c39887010b06198436f4a23a1fa288a826c31d02120a023b7c29101fe1dba3e7d04d0f9d1f8e40187e2a2d314bc2c44a5789420ea41d5838708fe0e241b1871914ae29542f6844b213d459e0b58ec8a2cb294c8b1cfc310021ff4401884b109e1dc489fc4b1053a01f42b4913ea2c33fa452b515fa17e046a8aec78f0655456e07190aaa2b31bbc3768510a2af212c3ee5155895e046a89fd13f0235454e8898a20a1eb1bac87a51518d7221148a7c86310c21c6a8a6c7910d711c5e38b8616a2971bac189869f0e35452652e8a5308aa129c03d85670752034c30b8387016e17b422351478526451634c86b8a28716b4388446988b211a28a0c4c7093544fe24186b8a27b0a64195513b8fca1d6a416c6191092212c4165111896a444289cc28b065544de0a78242a26b0d8c1d250d184864344122474380161fdc3a1513380ee046a898c19919d944be22c80e308d544b63e58764a257021c042912980ee345a3f2c8630fc90b9e37882e70d0a1c3a80bc6f105ce405a893c087010a449603b8d0687371a5c892411d82a60e6a089c11d08fa044a87ec31721f944962f886170e3e448e82e882aa2431c343df511f889e108a88ed0bf0f85444622d9110a23711f423d825a88e3116c238477388b61dca88cc389075120be418882ea22f1a8c2bb86d8a22b159435c5113861e0caa888c68308e9443e3df832a9fb33ad40cc8fd8a21317bc30b50fd82d6096a862c44d1fbd1e6643488310f3142ee2eb871293431adc13fc27f10b1267e81887c0933712c487e42e185c21ada043c087028a43124c9c0f721752646084814289b7125c24a8280810f136c4cf899b0952264c04382cd05fe268426984df1002200c3e3910f22122642887c2e5010d44362d68712a217200c4008fc6a2130a6c878408789b6267c4cd899309521a5c04389910dd60c2438d905590c2218c4ccc7f909c5021e4cc899b1326415426d899f0d2e12a4043910513421bc480b5101816204ca4ccc30309b6267c4cd84a9010e1a5c88289a122022644375871b10c2218c3fc8fcb1332116c07a868f08ee29ac124910784ba091a882c4d322071b9c4ce5101863a021a3b5c76b048a14e412050ff85420d323f6c4d70fd943f608b82250d6d09fe42d884684fb09f424c827e8fdb1b9c34b8459094619a43f650d3a1a61aca862d0c52082)))) (q (q (ReplayFast.packedGroup 6 0x48269048714a4230a74899520f812e06c2906c70d0ed9482e0319160a41318c436d5207808240ea902c35f0999480e29c8692a40328cc3c88fcaa3ff01ec06951fd900a44b406951fb8e5241e28fcc72505cd47de3348224a3eb19a43fc87fb0ffa417481887e1205d47ce18a9022a3e31ec414f419b853a159403b819aa3df16a404f81b0a3db088416351eb8f2220028f4c7d90fa60d9a817c6e70d2e40ba8f3c14502cd479603b876aa3c742248f0c7d50f05477e2998380a3bb031409e47e38fc621aa8edc48510cd476629b837ca3af0f9421051d5909e474e85284dea3a3467c09951cf871a10fa8e6c85d2397429427051c987b61dda8e3c04706fd471629b8382a387133c24f83631fed47061c18533083d46fe8cb8712a0331bc480c4fdb88963f6a8dec69f1f9946ee33090b8a3730f8422351b78a7640ea8dace651c06062c6f951b38d2e1aca8d8c7e70ffd46be051812aa35b1a1436f51ab871a114a8d4c661214d469e1b083fea0530d8c26a902908d14696170846aa347430c26e51a18bda1c628cfc047070145d68ba8868a33b031c09e510d90ca15d423550cd889a44321d5c3ab07521194866519b847208cc0975149895e198423b8361075645241d351998902046a8cbc4cb0841465635286e0a3270104040518d85da1bc48c651918d0a1b6a8c7c05f0101461e3738697230d4636388870f099a14c42ce85e6a25f1984897518b8dce1c628c4c4830d6d461e2f78718a30b1254370518387c61442108c6a70422197a8c0c4c30e3145fe288917d87ce180421f517b841a1d948bcc2c7058a1bd43f551778b2614542b785bf0feb1fd440851758fce10b28b9c6e722df1a5c38c516b858613328b2c03d0101456e27f86928fb70eac3ed84669a0704146815075815a41d2112d04b044a20028a4c4810d62046a8a2c481074d44ae2d68614a24f1a5c38d511f8cc2456a21ec5a1087a0fb288bc295228944361c68440a1fb12cc87c50ef8be637360608dcca1a70bfc3895093a22e4564387507587ca1072825c0ff052a046a823c697220910ae1c4842a8faf15b43eb8810a08701041bf48278ac6434a085c10b104d40ae07182ff0265406617687129fdf3f2c7f78466a01b43642145003885e436438e4ff788d215d48234ff581ea1a4a7f6c10300493f5e34b8fcd8dce1c6a690c5b70c2934662af86de9a07083c0704ce78a6e0e02668c3db0855298628d8fbc94bb133c3348a5b89ba3fbc2354a598206038252bc3030285295623b839f04910ad615a87768e871d0c3ec4a538006088c12148618a5a0e021d2c7e1074a21841b0866108ed28ce334880090c7046c85f8d2090c3158c35d43a5a2ae1f842b183a508fe1ae242dc3db08512156106827c90a7012c1c0484b8be20c5c38f484988121332421c6a50dbd20f61c683cc8ed70a443b54831807a0104239482980ca126a413c10500491a1e37c916a8cf319e4343457d8e4615f23a7c14b0e9d20760a98fd690331a7c87e480d899e3fb2405c4a9209520260aa8ff682bb149c0ae480782a640aa39fc5150e7d079e0a981e69007054c83a47f7829220f2104c191201905c60a48170829b05341044207829a081a105c14d041508160a6820482eb05240ba4173829205ca0d1c14b034506960a581a486cf0d541b3436986aa0da20adc14702b511ae22c846a88cf11642334159828e0562262c80309891d8e40187628e7b210c39e47d790aa1f5a3bdc8550ef51fd642a881c8ec320c43b04485909612123c6c84b0f191f8642588488f7b216c3f0477790c61dda3a3c7bd0e8d1fce3de88188fab1ef43ea438b8fee0e2a090c7f702411ec641487b08ed320a43b447df90a61f7a39bc8530e6d1fc6429882689e3202c27847df900e13c23ecc80d09e11f5e40484f0898b1fd426247778fe61312242c7f109090f7e3ef83de87171f5c1c547478fb20e2a090c7770241002e3a3800a8e7b1cf400548598a8a05de0a4817688e312cc23848018d323f323bec45b0ef90dae01b836a8307052c0c147eb82a6424a3eec15120311f2e0a990028ee3054c7fa460d82a618321bec35b06f90e0e1ad83828cbf117c32f40e188c203820c2c151030906b60a981ac830305440c0417f82a205fa0bec15102f911de22d847688e7116c23943ed86be0fb21bfc35b06fd0e061ad8380836b054c0da41af82a606ba0d8c15303611d9e0018d188433055410c4765863a26423acc145208105860a981608dc705443ac4475836e1d9a0d9c4b70b061b7a0b3c1b302ce021c03b8a5b09561b8c3b88a5f14b2133c7e587f90ff61ff4402886310b6212c3e587eb10b21f743b2847514a6021440081f9225511d61488a330d4a12dc2c184750dc12006430872314c21b9c043880114ae065445886330c7e344c66b8ce30dfa29ac6848d0d024a119466848b18446339a400c4590dce11ac38080e3059a04cc05180d488eb296c255872314c2134c26f88050f961d943fd885b10b21fac373829114661a9425b858308ea1b7c52c866108b2119c37f8801115b01dc06a48018b5a0d8405183fb223e29523b8c0870dc60a4451986a500ee296c1008fc71002200c41988ad096e1dc43708d1707923cb2456ca5b1f8e20143e587650ffa212c3ee8801100620cc043820100ee0214687914921de11523b8ca5d0d4a) (ReplayFast.packedGroup 6 0x4de612482410cae08620cfc2ff21c203ac0cf8130a6ef0b949bac0f5025d4dce07a90aaa6e317bc30a44c1a0ba1fbc2609126a6df1354234533d820e037401252ef82a24bba97ec15125f948462589210844b12c41125029894240a2964c59f26794aae01e807ea4830654964484b8d3e212a88bc51b25551d1e258924086970a9c1a543df8962445a1acc35907bd0d5e1ab8746a6bb0bcc9ae446f8a6e11ba9b6c6e720d14ac61f492b0a02f026c0d6415d863a405a0a3c14702b941f60a9907c9fef127c2678ff6a6d71bac1849126a50b17bc942871ca4f71114221839524f54da686593678ffe20bc30c443d899a027421e49a18d2e26843c2536580f2034a9b1c35b26c303d4239442b87b610aa929c2cf24a54d7e9af88cf062223b29afc307060a232a6becf591afa0fec7a9535d8e4a4d6e3428714a6b312ac252896ea6af1ca41a85355896a429a9a9c0b308414d463348fb4918722dc2f788c2a69f0bbc1a8534d8dee13329a5c69724dd4d263038446a54f4a9c4bd534780ee17420d7c1af03ad4d161af845d26871bc426653418896488e1ad835f24453ad62ec82fd0e2933c66788d111d16062475a45c786b60d742e3533f896a11ca99ec1bd0bcd4cee91782caa673072438a533792520d8c4964803812e200a99ac29b250d20f6226883c88df11bc1c14a5d89522972824c0470a664122999c9e913c619a44f553318c52182a472c8e511ce1442997c229058d4cb60aa8153059548be04b922ea65716ac28842098292082241fc651107d4ca6195878f0e3d4a9602292a4a64f13d43a55325812e06b2991c52f264301143a552d7845e4b5a98fc55102fd4c76328820a8e931d243c1531b8aa209940bf53198a5e4c5e01f874aa62b13f42f353138c620802214c3db0dce10a2988c0ab00494c3e8479088a61b16540d1530b80c601fa984c783104a16f2983cab10bfa2e32982c2b1034a1cec16b53038aae05fa980c06902f94bfe2c985bea5fb154497752fb80c6060297cc06302f94bde03192f58aa206024d6c5f10bde26b2979c9b30bfa281215ad08b25bd0ace15982b4a5e31afc96552ef8302006c28852ed82f60a0a975c05525b54ba627a81b4a5cf018c972c55703014b8e02a8176a5c315042b752df80b207c496d52dd83ee1caa96dc54702e94b662e78510a5af08d409952d5847e04ca969c1750ade4b463f9878aa59f184430552cd8aae1f72965c03102b14b260cb8d06a58f090c2378240a58b00ac7de52c38b3e06f43f552c18a424af495fd01d0b7d49ce2a0851b24e64af60188fbca5770ef41cf52b98bfa1c7295bc2ed02614ad625a8683214d4ace3018393087d4ac606280a0a5130f0c296804107054a0e2539106a3e7129c2714ebf8dd647ca3f3c0b3026510a62f784790e3211ec23f84dd236210a223cc86910d61f9c852842908f213720d7c1af036a025c0ef4e81808214b41e1838099f31a5c9414ce999f23a4c740818d19d133e675f8187032633e275fcd2503123afa73cc4a91cf2138a75dc82f0ffd39e694487fe9a3714cc29b871499e3346c0cb818b19e1346e73c8ce299e7346c0cb818b19e5346e75d81891a354abe12492ad81be0862955c18b02b54aa625491d4a54f25fc2b1894aa54b14d43a552a3a0364222950c2b11ddd4a7e89688049d0f053c0a98e86a53b095c7614e79832239e294dc4a90aca45368a684dea5331c0c1669297828a04c294ac4a909bd4a4e21684bb09b90d3e0a282f9069d4a4626884dca51f031c0628024a09712ac03c84e32182412a1c5c3570a860e2c40b856ea51b01240268472a51714042838608a23f1f8485f911e8ee712cc23887730cc2038c4cd5289905e18523b4c76901d14a1e2588116a23f12c488f8800a50b130c214511fa23e045a3f1c3db0bde100c3f1871893371a644cd5179a2f20502941c6b7132a1c62940c3331c5549fe2ad81849fa33f440a1927d892e041c220927b87d200922cec59d07d949e60708024a01b010c02384728fb317f41c483db201a1c8225fc6e90e010f7604a80c880af12fc1ed83dd0fde1f6402b838aa4ef0b7c1a752759f7a49ce2b792718fe61e0a937c6eb133949b670c8e1d0562382a935c4cb083549a6246849707a5499e28d8fbd211605d2932c69f2209296e2678a5aa4c7051492e51a3899e127c8d15261a3c20d9a92fc103027d497617c812ea4b7178438852598872114a92bc3db085949562f7871e9fdb041c7f642e18cd20b82929c5b70dd21c0a170c2e108cd494616f812ea49f406c3a9524d83aa1f2c0ef524b8bb2077a924c04b2075491e25e84dea48b263438f454f8a9e153424d5243899e11aa920c4ab17d948662959218a47f112420e523d82b6407e80f82d8a477133c4ce5239a1863f1291bc0ff022d11a61b184688ac31b9c2b0871aa3ab475435b523589621f8485f86b90906045a919cadb062e2c923b8c2c70ee20b12918c00f036148be0e1811ca45b06a4288522b8f5621b28d2c4a30cd2135c8d2499b81fe266a914c801132a452a913c37501e61df2912c5d71fb5488e2eb841aa44319a435b45c7896e160c1e642a5854a171a005c7d50015487e2f8871ea43b17c430b521b8136009290cc5290e29485e2af8618a42b1a7c8828317144d1f363ef87cca4271bac18a871a86971c9c17986850696)) (q (ReplayFast.packedGroup 6 0x50e666f8df703123822a1bc4a90f7e1f1ca10d05d214a5082a1acebb0c2d50ce2b28616a86305540a982c4a85f346c81d542d86024e32a15c389074d50a63978e44a34f0f6c8d34cd39fae334c87d41b980d606e2a13c67f0421509634b92a8a847017c0125221894648825aecb4916ba2d42a10d247224d47068e0841ca64f445c8e3d08b10b120de20a91c68fbf1f7c41b41b1808a025c0df93270361507e8718fcaa83b038c91a541b8a4e4222a0cc2e5025d505e7e083eca82b038c8d2541386ea20c4806928d009d50462549106a1f7135c87d540f85d2502aa06c48f099920b626b903e8e030b3c374882d0e01420e8419106a81702cc09854098bb602cc20f518988fa4622a03c4a309aa119aa02cd771a2e032c6d84a458d522912805c1bf2015331639a8cc4a80714cc1be540185da04ca9ffc68d0cfa14429fec2ff0e211ad62b286b4a003400435b53fb85924fe62d483ec90b7038c09947af816e1eba3c5c47f10b50d5e0ba83570f154fde2d6840096bb0d8c5ae420b84164fd63e1832aa7e702ac08553358bb240623cec699051e1ada105c29b0fc242fc3d483df10024cd4385825904b6194406c820b0f3a08229f8c7e508614fbe2638446a7db13e42808586a77f13cc9df53eb8a02142c355938aa69b142c283835f26994fa627c85010b094f9e2808180a69314041ae850706be4d229f2c4fb0a06161a9f1c4470c4e11029f0c1bd0bd14f7e2b28e6ea36f01348db53dd80f2337a9edc3c90b194abe9578242a7b313d427b86f6a3a311dc43a939923a14f5e1788350a7ab05f40bf806d0ab54f4e07a812aa7a3417442553cf85623ba29e6c09f036910160a7815303a9100620084bb08094f2e82e9126a793122c2468282a78f0ce472248618776218287dc4a321f54f16308872aa78700e429383690fa61e047de53c18b3e178a9dfc4fd0bc54ef62cf81b4a77707dc1a853b98dfa3ec29dbc48b091a0a029dac05f00fd4ece27a85050d254c8629c81c726414ec601d93af8376402a5c4c537008e40ea139d34b171109c6139827109354eae11b8bb8a74f073c2f4539d840609029ccc5310a6611da9a5c4f70a0a178a988c4a3095a2eca913c3db0bfa11e438f502d86062672805c09701693f260d382c8977321d49ce4b898a621a4a4d0c2950d321f843d4880104b219841018244926f01e45734933862a2672332c5cb0a21150e245902c88d301cc2e8405788d22e5c02b84d116e6458c4f343ff85fe4e6202bc469172e12a41ff8aff052a015c07193ac80af03fc14a8699073212a42688933126e137c3fc87fb0ffa4eb43de87e10ba20f7c40085170cc221d45c884592402199423287ef173e150c17f80570266028c7e443ff88d22e5c26884a909be1fec2ba87f920ba0ffc07180f5172243ec5cf815d16722ab449ac69724250ffe2348b97095226845c8845b244e21d43be90fd0cfe0d8468184d1127224d426f87fb0f7a059c17d8133014602ac7f483ff004a2e241ec8391018e13347f887650ded26860848469172e12a426889a1173e0bfc0ae81331672028c26f8805225a2ee40a180b7019e01dc4f34bb989520c0c9a549a188d219a45cb84a909a2137c3fe87e121ce0a744f344699342402c5dc84b124ba038c3ac8b2312f225ec0a282f101ea03c45f584d508d21fa494b905d267a0c648a58b5ea0174c4492e900b01ea4e9a988d25d20164c429d3d04b176949760a291a385e204ba805c7592016038c8e191a31615402e3ac814524ba402c8258759028a497480592011781402e23184a909a24e9c3348b2a93431d648058b2309620a549d58beb01ea051492e8875025e2fe433082cd09b226829d5c759164603fc14a897912f6051417893ab01e24a5c99e831915b22d7c8a588670f52206450953ab8eb22c8c0a2925d17f219a4400884520ba2fe47eb831715b1402e9d5900b2622038c2548295275b03fc91c53118eb203d458f500ba7564c44330875910ea2c7c3308875028a497426886ad23ca402a9d5c2f12756038c07893ad23470a5407f91a2a75b12a42688759028a23ec47e92970d2e4cf4181831924de2bba99ed33d027d4eae98886690eb2051492e8b2b09a2479450d5311a6224eaa99ec141012a4cf29d5c759028a0bc409780e301ea2c7c4cdc29513354c4625484d12622498c071846b0aea1fec94853118eb24c445958801109e42947e25311895213443ac814509be1fec2ba90fb01c64eac083810309a212a426f87fd0fc20bc4095880111f623f451f938f26214eae3fc905d028a04fc1818fd6a3570f4c8d583d0a75314cc92453a7963e3fbc58553a586c63e7a9d1c06301053fbe1b18feea3ab1a5c8ea44438886111c1c68456a74301e48a4539f86c211da52ad0ab096629529cec39f08ed4436886871aa737053c120539981ea1a3c52a53978b5a19843895395861e4e4e8ae8fd6a6531a5c2f8899f861e4ca2416c99f06511ae641686b8a2430cac8908258a7230c248ae936a9eb312c414d86b89e870fec78f427f84fe1bfa773cf591dce0ac47a1538f815e0bec078812aa71b02ac098538b86ba117424d53899ed23dcc1fd8d7ea70f05540a88282a70b3ddc6f184651ed14e0e296903aa703017c01d80828d773bdc7a582b11f0d1ad635a847b0d754dfe34b85ef26fb1c7c9bdd0d924ad) (q (ReplayFast.packedGroup 6 0x13321f6c5a1086a0fb2837c63f03f913a618e906e866f50dc194432f8b12161c3528c06854b0a9418c8a9a854b13a49e38adb054a546488680ff0dd61a7c152832f066e0cc418189b105221c6c43387a902560964990939ca21b1bac34f93c715b60a94330830301c61a2c56884d7094a443208cc29100ee0462a8cc68515b954560719262a78f4f1c4d8829309d30c6c54542a5865e0cdc19c8331054a13a436d8adb145207dc0e489b115b21c542b28add1c7a54549dcd3b91f69545e7bb86fd1ee550e618c831b043113a6152832f066e0ce427481c927bf18c40fd44e99cee394c38a8e730dfa2b72152c32f066e0ce41988243278e28a40fb89b115b24f7c274951715b60a4454582a5096e0214a1c5517853a26c29efc6db27be2b6aa8acf8f0d623e22a89c03923c60d9a9e3c331066e4f1aa88cfc900491f6e1b187daaa1f12c403c80d50ebe1f8485f918902354b8e01592e32a1b422c7de550b807a4ed2a84c521257945d62fe80c122ea1c623c5c7e520ba1e2aa83c4ab22094cf6078933d0261541618c814506995226a44885caa0703c499e50238dce408aa80c5fd07b611e495c535b8bb21c8c9ad50478952411a3efd1d3065119c63ef8670886311fc21854ff859e0c1c19341d983b608ec0ec506b8d4a41aaa7ec06f030153ee1838328a9f30a8c2be54f7895253d64c6936aa9e71c8c17354f18c32519441954ef81fe0a5408b483b851a20eaa76c6970536414a87ac29b21e91c4637882eb0e2153ae34485290db5511618a9444a3934a448e487f8a3d30d548f447898f121fda9ccd39908ee42ac20c84b3233d4cae22e845f098e132499550378a46119483890370ce90cfe246826b067d53a6a738e47055a0aec70854e7855a0ac470954e5811e538e2ca81a4867f0cfc0c2806d0935538680e9088856b0ad47de54df9c4e364c0f88dfaa627073498954dd802a003c03f54db8a4242243bc90390b2a1fda3b4c7690efd1b5e36b83c50b19536629280351f79535e0c38fbc800b05d400281a2a46f0a3491b50b5895e42d2a6ac2f501664a5aa69c7f920ba3afaa68c05f07b9533e07880af026553360c48eb8a99753248d58456a99312dc22b54c787ce111a00ec017003a03223f6c9ff13f627f43f689f6a98b17bc21654c383ae1c4c7ee86ef03694536254914ca9833f14a5fd29f01a152b6a568deaa97b3cd43588f3ca8130f842259408a67b048c99e54bb813606d2997c00f0191468e11d932e875305148d1410f895e120408783a8a82712cca0951a381ea468aa5cc2f926764adaa5bd4b1296b41cc9b554b38906453aa58c4a909c510b63f2905d08591ade258829b0d6d43fe18d90fe83eb05ac0fa54afa0ba1f942fe878b8f161c62a56ce23032a386aa55c6f105da1c429adc2fd26b551667f080b728b1472626891c8a9530c3c90f518186160caa216c42f085a11fc8c0499f8bfa267aa53c8050f920a6c186832aa94b00a428a83fb29470e841b354a1a0a2212aa4fc30d21e64db23f5c59f0fd5480e9018244a8ff134ca34c4a90d2e26723cec79d279b26549b64771815a02cc3b85081a10251fa921c49f24854dbe24f9468a62312a4988506d89424dba2d4c5a92799419e13782bd20ce41b40da511f852a447a1d5c4af07550e9625683a48ee70a543b9527d820649f28fbc4a323ed1f6e25087daa4a71364929549d854e47ea2d5c3e30b55345637e8d14a3430e1c23f91a1088d46162449184a9370a241955459a8b203422e4c3e10de24cb42e45459814651622e4c5d7089618042e487130a6e513aa4cc5db0841525e2ed844f083d0ba617487e6a92b129c24f8ba8a187430c271514fa29e1efaa49c56726d152462bd86e0a91f430408a548d86be0d6c210548b8dce1c0a942c71f08fe4a12a44d0a5220d521e148881897eb134c2678bf4a13f01dc84f4687a0f212dc343476b80fa1daaa42c51f0e85520e63a84cca13f0a4408d46018dea180484f540d8956441a84fc3e10896503484f5421895250829fbc0a327ed501e7b483a11ee14e5ea03939707f952062a986aaa8ff0bfc07a868f23a24062a3dc57f28f5402e022900aa8fb032c69c547b8af21442a3cc29b283951de1f280a0a8eb17840ee520588ba4812901d203048151ce210842307c211523c2c4d30f0951c62eb844f08354e6e0aa939aa8df1784389546d85f61f9aa35c6e909a6441c6028702a8d3133c233546788c2117c10c5465a14a138a7edc44f0c890de61bc84728b930f8422592b31fb6174c2e490dea37317b41c391b890c701e4431541d8952158c27187fd283a0e92a31cf870dfa3eaa840c6f10d1e4202a30c5ed0c29517e24a8070a8bb038c7fb508188b63b2c07a908108ed4a6e14e929aa8b703ac681482780f2209aa2cc3e10892514420f85ed2255515e05985df03be14ec21053a181ea4e82a2ac2af1db1514e03d83a8a8a30f8422491cea89f4acc86f543f8996107c22784cb287e04ca86fc51107ae437a765c0f52159085e17f868f01ea474438a40e1842e0382751cd411d460624765544d8ac64da2a25c393093551262a78586a44f13449135447965e484c55154458dd645428a3c565228d510e299903aa88314840ad543f884211be025846ea8432114a10884ea87b0b5c0bc8820a87718e471551d3a3a61f1a8a8c69722a1) (ReplayFast.packedGroup 6 0x2a2490b8a8e95ab2b548a58a99153e485e7e582a70d0a1ffc417921695ab21a4435882f214a3f2c56a923b854e1a1490b51518dd61a7c24f923aa1831dbc1528add15b63ad639282f32ac51dbe18c831b06061dbc8608eb515162a6c14a86eb22a215944d84eb586320c0c75a8a9921d64a1e8398fc69d6b1a5c18184cf24de3ad2860c4a909462b423b7c69715422b7456b86eb0edd3366006932e8edb01dc03c89a88baf051418c876d0bae2a6c1d48319153e0c6c1818a9919b23ad6267831906362a0493180e301fe0a5494390c12529336654c84cf153e12a4540869f22062a82516c6eb28d1175e178876d0bae158418d8a2d15c62a4440584cf07522b5a516c31b0606266cab28a8e93370c0c823456186360c0c5458adb0ac22b722ebc7270eda175c152835123363ad451445d78dd6498c071831b06060ea42eb8a8f151212ac89384cf13191dbe254923a8baf175c330899b15aa1dbc4da45d78e4e3ad438a85d7145a13442678ac0945b202c516476da7ae1db4a4e82f106324554550476da93a0bc418c831b06061ca4153915506a22a444db81f70d3e03fcaa7807705221db466c8e350e1a537412c81ad0562383aa4ec31b0606559439489a32a0e01dc34a8cdf293a0212849d09306b64ad28aac729054e4552ab5d10708f63f329ebc729054a0a9c9eb456189620a542b0956987522b42849c4b52125559e1819264aacb12ac9325137a26e4342743c14f02aa3a3c0a78e9d05623a1aab1c2a706a15586392868526ba0bcca7590d0a44f0c5c913541f861a447e07f8079095e0a34887d3f5023543fe1869285221d082e14a80ff0d320c3453a939104152ca633e8b2894ff0bcc87f4a7baa4639d253ac29b265128be53d87738ee6059ca0f877302ce29fc14d8a2f14870c3c88e47738ee61d64521477394f61dcc53f8a5f14ea3f2c3fe90bf14e3553c0434a6980e646aa3b9ca7b01fe412c534956114ea1dcc2598a711f8a447c3fe556194f60a5407f88af0435271e34f89c6a83f557c517830f14f6297ca0f8a74aabf0a5c043509786c6425a942d05d0fca17bc942555d896a42aaaadc6e7059e0c2494c55598d3e1c7a94cd0f30e39422e84592c4a30f17c451447e38d2e1b9c2db84d9230e1f8c43280a320624a6267cc5ef19f1417e257905eaaaf14dc90355558d4a126aaa9c3c908ad554607f9486a94742d453251af81c646ba956c317062628823b7c4cf0edd48269568219049200443a551558d0a45522bec3510afa07ea8aad20906a144ee01694a2885f01e41c480c101a644ec2174ed580fa4552758ceb11b4a078c76a554f8956553607f909ea1274ad43418d1b212549de0a29276aa974c040a05549889a473a3edc4d50fb54a4e25580770182034c3ad87610fca1ffc949533ba67642b2aa3c0e3246d5516860923690c31054430527f893609b493f55418a8a5502aa1c5410ade203c80a81e5041155062b792d1202554fe0a5809100a61cdaa9ec2ab043154ee3f9856ea0e300dc838553980c201fa969c18b0a8a0164969531d81b24c72731c4651cc5072e31881caa3bf01048ef5537847e04aaa9ace771cde1ac47225533873202027e0c5e90bce1bbc7e0483f88ca00dc06c883e8e2317643885531896602128b2c29b272104b68b28081007604b2a97c993222154a603c80ceaa1f3fb424d542b871210ba801c5fd20054a7e375871ca3d717f48ba871f097a11e2218c4c3086146ee94f91fea29312a434b84c30976267288dc7a922354476a1b832aa1070b3c84183289ecf128c2b0c6690d2e1582625cc7118de093c6254b2b98e61bf463e4b298dda084210bc68f01ea11dc17f82170e2a10640994b23a3d64a5258fc5e10e212c5688e8112821f45240718113022a1ac40874aff8bda1c72577d4bf09c12a361b1942a938f0c3c91348fd951a1ff43f088fb15fe271c594829b11fa2cac399869727221adc8dd8aee961701e406a4a8d964623f45958fcb23e62c7c87e8b0a938f23ec57f8a5f163e2a3440287c9162a271a546cfcb1645271e47d89c715fd28fe3f09220938f444c54648fd938e23ec57f9529147e0b3447e8aef0df20a5c03b8f67163e297c07a8ecb16520aa417480a314aa1984a878b0b0e6a1df469483bd1edd3d9e47d8aff1646503410d880501f21f248968f6706554fd685f93f4aa532c8c47d8aff281a20143e4952a91fb23ec57f88fd2a5154ae14b832caa5323ec57f82cf1646134c25584df100a1f241938b15852e271a47ec30715191d8e3b187c691f723f447d8b15028a04fca948fed271e28faa94cb1505e205140a08095252d2c5659184ab028a0c0c18c8aef0dd654a458a84d1133a120ca958a3f05ea04baa96c4b722d954ae5918b151f8a1ff485f84ab01c6045403b89c6aa031344a805529a9aa28faa93c3150bfa1bac39051bf8bc246faa92c4b707a9548e21c860aaa4326cc18a89d6a89314bca24551f82aa054413e54a38a32528aa8ec4ed02ed00162a3859703ca0012275d0152072404c27587f69cff547473f81911d4554760ab81971d453bc66a78fb307423e92680cef107423402a8dc2990ad21a5c8a655198a52178aa1fd36709c1505e7c68eed03ca3b229e3c0b3287d485e392935d0db616b490b539d8032007e00f80c8a21b35640658cd6a04f409c0544435a82e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae4471442b8e0610ac416c0f506b61a3c23b442ba2aa10ac416834b27d2143c283850111aa251c4b98563119123568aa842b105a4c4446a84cf29e923561a5842b27d24a9c283850112f6143c464c6050e6617bc7d9482d8696143c4bf898512ea3f2c3fc905d12551da622a91c08e070d2c21593e922aa1cd43818769105a253c4c588c911aa159c45048d5859e0bec7c4482d8a1613e41a5915508561cd4381869327d220b4953898126a225ba416c50b09f20d2c8aa842b0e6a1c0c3b4869327d20d6c416895112ee158c7e58fa11f6a1ff4232829b246920b61a5915508561cd43819311059e134c26e87fb100a40c43e4903f0cd223d23b4c98512f626244b98fcb0cd220b43fd470386961c0c4a6898512f6262494188050f920a6ca7f88de8e070d2c1ad835f0ed225fc4a7898b25061ba416784d30ff640c4929870312c616b422a841a8ed3118c1a593e906b60a6c46a86e9059e03d423b86611bce1da47b84de7999a4a9a46ac29b130250744a8476991aa0d6c7d0850b09f23fd411082371bce3d34753803701b21da484448d586b63e8429185271f6a08dc75348b38cd235422c5c48d11a910ae8aa834b0856253c4a584a926d621ac852929112864304459442b8b164cbc28791550696129c94887f90fca10ac9a993598182238a9a9c4a7296a4a42997c58b22aa0d2c99794b712c54cbe2c5915521820d2ca5b88c89a8303d423b458b8b16257486088c08b170d2c1f7845112fe004c28084f90036162c44c80830ad201ec6a05155869624f4287893129621fe482e9154823f047c3a1523b89664d8a8aac8cf0dd61a5c2fe8718a1830d6c1af80b3293125a606080d291f701e403b888a8bf3006c0108db4869725a41a585f9055612ac27187f90ffe4174417914b11f61d36283850b0e9923ee1798759247623ea4b4c2ab0a0e142c3a6834b0bf2143c1ad801300364ad4342892d1f961fe43fe905d22ae452c47682a322a212dc040892100f243042af82ff0db625a45295137a95e233a88cc75911f53fbe24f8feea19f0d6c009835d003612dc2c1807f07a51f6603c895085e70bcc9ad91e722a90d2e2fc850b004613e449882a70fb226049ae868505e61c94867911912f60d2c9ad9439226d446628785070a0218442f7860508a63eb2867c5e111811f6628582ab0a0e1f62828ce4729ce38c24b6c50f0a0e0084280801b054a03042fe860f019206144b64dbd94be25ba6dac1451b3f03240a0496d9b6a36f41278d9e92d7394c70b82b11c65259e828914a92a7454447c492b861224aa437ca5f12e51f6637c874c8bf30aac283850b0bf21d3637b92048bf30c24375850f0bf221b440292b906b64ad49ac84e311b517e63a6850f06b64ad418486eb12a61f642fc89471f961fe482e92b911a117e61ad92b50a1e4d6418486eb0d5a0d4c27187f90ffa41748ab871d25721c6c4958fe30bf217d434d886f00f20e24860811b074e146414b87d68fb3254c287894b00f2259c24187d911b525a639184548fb30c24375835b06be1f64460895d0bc24d4a4b3d12d0e9a0d6c95a9359022a038c17f813311b6028c060952892a71d343e4835b256a4d6418484b722a2254c84c88f892a70c24375850f12a641548a5892b11f9254e25b835b06ba1c8c2c184e307a61fe4039905d0e363f8c34a811b051241e2495c6eb0bde1c72486c35b06be106a47ad4fb11ad2356064813c912302cca46450f8a1e24ac4b484ab112225b488387f90ffa201482e87e10f924db447a88d512ce25144b584e9121a0c24867494585361a5c91048d58a1e24ac448896d12d212ac88387f920ba4db447a86e7021222dc4b59127061e235245bc4b50d4a4e2a448c50f12564d144868969116e259c26794f712d61bac1848fcb0ff2417438d8695229623d488c84b7128a3f8c3fe90bf216a0a5c44848b78a1e24ac9a2890d06121bac4b4835b256a25aca7694f7059a134445b895301ea1f9a416d031105928de18692648a1f28dc287934512d9419633484d32849143e0a28a3726ee051451b82df20ca143c4b5896714ba25a251bc9690eb223d4486850f12d6202c26783a912cd143e28580230a1e0a9c1788a3712da1c9434282e70eb208649578145252e3ad40e39560946f28dc486896909d223d434f9507062e235251bca5f12ce25a4267849f0dd21d6447a869f146d485e18b9264a2a31a9488cc1092715440e264849aa183129c88c501d8b2614842de901d25892b56a5f84dc8ccb17543324a898d4a1cca46ec517074241c23b7c1b7262d0a960a2831906360c0c3b782a509a60ea417888dd15022a24374849f1f9626743fe8805090642fc89689a300ee03548d7811491bb1a7c152876f0baf0c0ca8342a58ede0a9426b9568854b0c0c3b785d715b20c6c545869f1f9a219c85f886520620c6454d86e90ac22b6c37c8a2905ea535456185b70dfe19841d482a715a2129407f82a526964abc0e9812b1362038c08c42a5854a2a2c4d882911e1515863b786ad0df215843b7831906360c0c25484d311ba2a0434f910291bb1dbc374830328fd1dbe1d485d706320c6c3b78ad911fa2a745698ae115aa2b7c2eb88df11ba15f256ac4cf101515f69ae82a71d6a0bcc3928131039e15f23b7c31906360c0c3b790c115aa2a84548915115ad2b5618c831b15aa) (ReplayFast.packedGroup 6 0xb8248ac03912293e8625894ee9e9b1c8c849483f8a4620fa79bc4d123c93ade18c92769d270b7ca8243ffa1fa0ffa73dc4d11fdd379e29190709b6b4d240114d9f838e4c8a6ccc1d3254933e604f93f899c74d040114ccd89aa4e5a343d1fb0d0d209e2568826934303fc4d042d5aa3e0b522e4d3410b912a362559238898312ac9d644a38d2e1302170c4a305c1296e07a946c947f03d49d549c7a1b250aa4cfd1bb2195246628d803524e924562939261028d242e152831e92133a4c0c88e7a91eb23d47ec8eaf11eb23d468381911e1123d60c7818d1a2123a669481891d2d232604d81408f3b399c1fd8e608e07148496244719c4e38943098e2288573adc79b81f11b5910a62a585a502a618343078411001e0084062862324fa04f21c4c30f204504a647a89808047008c1c48911071204a49a28981085205143ac90c711f2123434c829526c625bca0a8429028a4942214c389268a260409484b112620a6c21588f90d3210a4238896f279a4882238d34513020d6c23b86610f3910a647c869912620a6c4c080e3234a03d44b74389871204a40118471085224243ac904b11d1143e34c80ff0fdd11c62148129004611c428789192476243c3ac920111d1143e28790fd121d143e254951514b511c6011812908e2243c33489192a2a008c4878fcb0ffa42fc09484a929de1d6447444718cc20d6c38143899192008c482850f02520e24254829b08e2137c3fc905d133d11c6254835b06be12f426884cf09a6242c487891908e251c43308cf912290e26482829b121247cc3fe90bf22ae1f841c484a900f2218c1d3811323121194087890e933f1a5c30288cc9193232490286e502524d8c24684a90042006c06484e302861fe418193ca919304a425485070a16140427c9345240a1b9434b88c9133e25dc26789c711c9267e0948697240a1b9425484d3133e235c4e3c30f1339267e90286e5133d2326094850b0d5a13e49a286930e5e24b449f86691192233a4cfc129126719a426986970952137c8238ccd0ffa0c8c51f48c98a1e141c28085fd0c1e3eea302c5fd061e1c7a2b0c561128d04a6302812900462444499850f09d223e434f828d119123be14690fe8c0b04a449881450252008c3028910911710b485445f9832a338a23cc4d107b611e43c587190ff211ec26e42f3900a44b40674129926604a42fc842905e517e6499812905e617e44459345127d222e499812905e64d14499812905e617e428785070a16140427c8965085624044e388e485e717e40118919111623bc179890491df008c48584d11f861fe482e85f91232222c391835b256a243c47788e922a212dc4848451274923be83486e52409222e287802306b60d7422989151e9a267c48487ff096e0f34417855f22111816010801b1b3d17e62fc850f09a613843fc860512521b9c89b46058a1e008c2fc860509a613843fc842b20ba23bc44548f3896e0f4a477c4d309c21fe482e86e7295e4db4465488ba6da23ca302c90b120a267c3fc87fd20ba455c85f8605121e127c9b688e922a212dc484807915191dce18590988c0b0d6c25a9151267e23a425595468bf310a4011875911d21a7ca8383030bf110a6010801b063236d21a5c4d1085104a6499835b0c0a04a407a933e8253379c00d802111160d2c28783891bce04a447791f28253379c3b9812891df12ac86088c3114a1ff485f87f901fe42d4477828d08b224b2477c0ff0d3e1fba461c2df0e520a9ca82488b8956251c7e587fd217e13a447780ff213e222a302c9331bce12dc6cc91510c0a1dce255850f240a051437284e30ff21ff43ff905d217e20bc3b982e9118623f4834893891873e84452477386b60d7c0718123084216b49b888fd246e24e2302cd991bce4ddc094c35f08ba379c9a184f90a0e503c2f2948d0a021814a0c812901c6230c3b988b91ca239c437e880c9b3f0c646cf4de78046379c7a68909133e1ff485f84b722a223a4aa788849f4317bc34f87189e9b0e6422a8023122a143c010801b119a032494590ee9bcf008c86088a8933f0d6ca06899e9b33113c2e3499f9f96246495a890e92db1fe482e936c9267143c9ac802100360324499496b80ee034a499c97f0a1e008c48b93451316134c7e187f920ba24cc2f6842c92674d144c5876511fe24cc0a2936d127924ce6cc85fd11c510ae010801b069703243b2402380460d2c215850f0eb223fc47180ff0d3e549c43387a9290e228247ac66912dd235634b84a90dd624ca401c8030ac615a444e4803929a1594445458b92e619a44c445618cd22542011c561055611749a6842b05f21c9c01081450eb2141c15581b50046142c10c896a8ac310ac0a280210036367c283842b028a1d641a588030a02006c0c2858b27d618142b0813b0662537a401c42b0a020d2c27c85870b16142c0a288030e564d8c3499534900710ac3ac834b0b164fac15580230a1608640a282f910060d2409d88d49007006c01080c9055610ac17c92970a0e200c1ad87590696162c9f584f90a02161c00d801300fe49a422a80230a1608640a2814106721aea46ac1450eb2143c0a083030ac223544b688f891ab1a5c8a491ea8b1710ac0a280210036162a215c42b22ca4552464c99f11b51c0e25990a688570d2c8aa897f0a1e10ac91d89751f961fe482e86eb0612)) (q (ReplayFast.packedGroup 6 0x55c632851b032e05643c187f3067a0e641008c631822032c15a8c2718ce077419d834709da14fc2a287dd189113b62b68c6d0d5a18fc39943478c22184c22a843918d10cf66328bff0056065c0ac87830fe6146c62b800718b6318c19e8c690a8215bc2b886110d5a31b41a18732867b315c0038c5b092618ac19e907702850cf662b862b18ca2ffc0cb81fd000e316c0ab848f090e10e492c8455067a0f4c20981dd067607fa19ec3ef082a245463042b588b60e641d08c610826500a100c45b056907f66318c6d03fa41bc62b41fd98ae001c62d8177868230ca003cc570402001c6348c6d0c5207fa093c61103fd001e2f6812718ba132422f8461040207f462f82c9064605dc10c8c6d0496001c19e834718ca06544d34007800e3124263848f088e10fc371863f18ca146c0ca815b0efe1ec414f86ad0e6507f62f684c7091e07f41008c6d067a0a24248848718c618fc39991ad0e610d1e19e8c650bfa17c40ca8a050c7e318a19ec0071892154431d92fb17fe064c4d692f283fb07f42234201868e30ca0bbcc5f06460a24248849318b20a04156824d15c9049e619812702ee2ffc4cf81111859073637180cb184d05de0038c4900c605dc0ca92f518c905de62b800718924b9c6088151098e116c619833d024a30b40e68c650aa24a24989932b18c21084633852b07f605dc4fb41cd800e312462b92e718d200c422d851b14c215043c187f3039a319c30984ed0ada0a6c4f141cd839a080431a8c6c89db00c453087830fe620942a0851b08b6184c2c9856f0ada16fc1cc86b107de0d8c63591d918c10ad61cc83a118c220dc631417788ca31aa0b4c3a113e5001e003845b02d2149c290851b18c2319c6329049251213b46084169800e07f462b818702d205dc6308039184e0ad463480070ce719cc63647878c4a07fa0bbc17718221e1c3c187f3030e116c6318cab17fe4a241de904318ca47141c184130a8a31ac27984f518ce1ac42b686110c26181c6344cab89ca001a4cfc12518651e1e003804109db2ffc272c0cb184e07f609c8c3282ef1e0c3f9818718c6011c22d8861082a31945c4837f0a8a31ac1cc86b10ae105a60b4818708b607f2003c18708b6001c3c3877b02ee07f6293852118c2319c82492cb182105de00387870ef605a6a6b8035006230b4608814d824630ca003cc5f04a2061c22d80070f361de40a6885902ee319427294d7007200ac630928917fd05360c3845b00020154a6b8a6117fe149c632928918c1001e0038c57133e30ca003ccab18ba317c128818709da05a462c814d20ae001c18a817082d315146328c5f02be31a42488289092605a4142845f08c2086416d82e318ae18940fe499f9956317419e8c5f02be31a412884910512124c0b48285030e117c230817302ee001c7f78c5904320b8c4cf81fc9fdf317c1288315040932ae62f825109220a242498169050a061c264845f08c20b34164821918b20ab41028207000e54721a3c34718d92e8e01d845d08c20254a11499f8c5231b2499cc2f02223002473c487099923960b2824291c717c469048df9f8a47cc5d148db8c7e115a46bc3fb1955172617685c891a713cc27a860691a3116c2664873894221ca467c26704d2440a466c8cd1f3d10ee247843b099923367d583fb1b11232e3f090bf227d22de195878f0e3906ae3038411035521e62a392e28f5f423c0d242558b2e079412a45c78b2e07940478255a5d609540d142c185821332096c8db116e238c09688e70b8e134c3d78023089a234446f88cf2a3621e2096c8db025a233c45b88e3268a52dc466412d8f5e008c2e3844d11a2006c3938145025a4f7245bc0230f5e22dc2e3844d11a2112c469835b256a235c1b187230026006c04080791a7d22de47388b7119e1ebc39480230b8e113446880130036020403c814519bd22de46d87af0046171c22688d1094e112c46992910ff241741ad801300364db4465808100f2042445b88d706c634fc31f8d0c8b8f1ebc46d8fef119e141c285850109f2408c472922311a613442e388e3095213743fc905d26d624ca2e3c7af0a1613e428385012046239491188d306b64ad439185c7133d408e3d788db1fde233c011835d06be10fc2f686e7203e238c2e388d125061fe482e936d0e3a232c1818309021241ac466501f89a612a44c691729fdf1ebc7f788d10b8e238c46d814500460d741af843f0bda39b4a5887270ff2239c82e91729fdf236c0a287af00460d741af843f0bda47cc73687f90e4e1ca482e88e722e6238a4cfc8d7274a2342499d34511991ebe3d788df91b61d644658fc70ffa42fcaa788788f5f267c46687af11c64d1449988e68f5f236c3d788d123e620148968db5016e4d923d7c99f119a236c46f84b714be235c7e584cf100a1ffc896882f11b6008c9a288e70f5e516446947af80460d6c1af835d0b6e3484a1f85ed0abe111c3d783d2933f236c7f788e3133e3f1c25b88cf100a1f248a888cb26be44e443c499f9fde238c46d88cf11a247cc3fd9031203e235c2678db5016e267c43c501f91b60d6c95a84b511ce134c8d4903e9fdf236ca5b88ce9267236c46794b1100a44b46da80b70dce034449980a31d96235a3fad01f21111cfe28a85410e7e1fd42b74fd98c5649627ddc037206d0cfe24c833e90c712bc43142e189ae) (q (ReplayFast.packedGroup 6 0xb6442a81410cae4b2c3bf817904aa0b4c702824d04a21bf46fe822d1c0d195e6f4825111fa268c2f88df52a4637ca16cc33920b2552a12ac3210f6205e414f82d30df240fa008c33905de07dc1908e4700220aac12a81bd036e06ec72c8df11976357a12ac2ab1c8e384c162820d05b2357c12a8cdb25f2380432b93b51b2a078c3a74657807a04aa12ac08f0196365472a93012a46380412a8e5a85b3071c0e78df11cb2148435f815a80230ce415082ef03ee0b6472c8e311abe071c0dd8df10a42056c3bf81790f620ce471b8e47064248f416886f90dfa163c81f8e5d045a195c14f8dd70496044410c8cdb002e004403f4e3186720b6472c82ef1c8e0c840518e3103ba384c04795371cba1bf4821812a9c630c840fb82ef06720b6472c82a11c6e391c0db8df10a42542401887f50efe1be43d890510c1a06d472d8505207e0a7c1258e3124be0862828d4dd013636540658cdaa087396472381dd1c2608a42c782d30e76538a16cc33905420bbc0fb81c9039e06f46f88d5f259600c43bf87810f6205e43aa812b0672384c0478e371c8e0c8416882d90152163c37c83ef01be4d2c10c824b053e40fe356872a9caf4164a904e31849638c41278e01263e201c72b858f0c26275a702ce5904a2381281bc4d32899408e2ad92faa0070c5482c89d49fdf41cc425433b8be20cea4b3c4d112cd3c260628fe69cbf13fc82d4e2f8aae06aa706c9b10bfa280a2c7d05129d2163c1578e0c997f32fc4d18313134929ee47e85f114f639b265fc315062e26e219dd1231a410a86150833106860cec1908e531cbe32fc4d1954b062638ba65fc343066207dc1508cbf0be239d40a08e8baa4639b2717ce0904ae38cc10f821d1bb237dc01a86bf02b132fe47e89b3062e397a65dc6bf2a1132ae10a865e98db1784a394c6b9e12064c7454c698182400a633c4d3239a494a179c2f31f9531961948c638f7e1f1c630d05d214a55aa62fc30b2241268685f89a118bb038c7d047cf8a3e30f43e785c298b747bc2664c59852e309a21ec43d0285067e7f6919d033d0b6e18c82db0699315e2579157217e46641d34c498c264bfa61ec51f00660d9a619c61322ed30b604d80c8984f309c4dd829513d1309e146829b139130460e48a6a980b146c0cb8fbc97ff1d4c80d906094c7165c0f281a2948b13cc98a49ad811e062412a48d78cee197a41fc4b5070520de25a849a84cf099c24d47cb8a5e161a3cec79d1ac11d1e25287468ce715143c4458fa9d238ba272cf7b09ca3d1a292d0bf1f41139615d8eec88bb053c29d87b5148a144219ecc050dfd08f646b8cb284771484a7085be84630aac3e5422f877a410a0fec4cf255107b665c8cbf0d6232420e6c3c90b1d071637e8cba82ef131c22d91b70f6a0eec20f41698a4a42220a6c18d04a9016637e8c02800f315c02c8007187a07b40a64059800e30f40a681c918ce071462e81c7182201645ff84c902d231ac38986fd039a05dc1148c590596276c15684e518bd05de0038c3d02ee05320e6c007187a053462d805917fe071c608818d033231240e68c6482d3001c61e814d038e071496a414d800e30f40a6823f047a4c84099414d80b231ac0a68007187a01246358bff091e12442438a6b046a1d2c6308c5b0a5e319436f83d30d6206640b4414d800e30f40a68c5b03fa3194991822f026507f66168007187a29ac630846500b22ffc22d848f090e157c1d083d314c50536616805902222ffa02cc007187a053c263845b0922121c0fe8c5b00b22e8c6088231185a053498b931914d614d429c8c650dbe31842108c6718d61ac423283fb1799053602c8007187a08c40a78ba3029908c6a85805983fa316c0038c3d09921244243833d047e31ac02c9317263208ec279853518ca1b7c62e871318ce1ac437e8231143901660038c3d067a08fc63581fd007e053c26484c708ba116c23081c7038a07240508c5d0e26319c01286fd00c601646248c671822316c0038c3d098e12442498c6108420fec114828318b2093c58c433d800e30f40bb8c2d03fa316c0038c3d08b612442439317263229ac279853918ca318463586df08ca1ac45078231831e4bec62441fd800e30f411b8c6b046a30b40fe931714d614d4117821d18c2319c62e8c590dfa20fa0fec007187a07b611a8177838e05360e2813280b346dc3da83bd083d001e264800718b605dc19e8c6503da30b4118803d043e3164165814d2a164c2c6138c490316016488b8779202a2164125825718be0cc418f414d83da30b40038c5b046207f40ab814d03a908ce31985e283db30cc0f68035067a319428d8177000e316c62b8341010a0e641198c49031615140ac87830fe6049c2b7423382ee001c62d849325f209940a141ed83da31ac0bb81fd000e316c0ab805f135a30cc3399161046519ce0038c5b02ee017c19e84870682537404280c9107a07fa119c23303a90d1e020944283db00d419e8c650a3642243bc9015068e318441b8c49067a31942a2818b135a309c02c92df02ea31a462b81ed0ce6317a4d6c177133f01049da483782ee010498544ed8a36062c2a2856e868f00d419e8c650a3642243c087d302ee08046f3433d82ee318c15ac3c9010908061cc808482ef318c62b800718b605dc1008c570c7a07fa100cc5717fe00ac0fe800718b6) (ReplayFast.packedGroup 6 0x364e8868d929caf1aa472b4e598de6509a72bc4950d4e45fa261c0c1098518161098a5886f303dc1bc44c38bfa0c3c6f7860525321efc23f84c327e13956106904c9ca31aa4a254e4f8bfa384a2bec35d06be15f2726cf5b1dc207ac6dc4cdb861a336a632c30f18c9392603b8297023538de18387009c6318ac7c34e139c26495a3c7c84b0f1e46026abc30f1aad38be35282a30dbd384e8d884e09c2323f456c816b1425383e5618b1302d627e2703c4410045381614682971389380614b8077162a444a6ffc30f06122a7a3b1c763065535766ae824285030834848827d276e0a040d4855b25dd37f60d481a70a22009435492ec91cb1a344724df98d461a843324df5861e0c345454df18cc21c026f7c30f065118168798604907b160c41e4de9891a126436c4dd7852e444a6cdc583096e20f267bc30f19ed10c618785fd0c0a10c495c4d958be23cea6adcd5b0505235e37886a1042a235a6b1cbcf0846107c1b791829abf157c1d54d5da25e09026adc49b0ab653f268ccd190c31355e1848aa09aab1bac62e8adc99ef0c2454d4cf58a5a162265dc5f1061e325e373929898bb17c41879298980f0bf492d4bcf8bbe4b625e6cdfb1c46064466b440b881613325e5cf3f1d7a095c7a847a5a3ba031c012416f89620a6c18580ff0d32447c1958c5f20021efc3e1870d0fc242fc12d8f59246e55340b785170f4a4c725e4c5fd17911e96a9d87a48ec71d8c0664bc9a6f645ca147c28f2301131626287c6873715941cd4bc585ee4eea5bdc38f0c1d2b2e5bd8bdf0be22b2a5bdc5fd0bde2b4a5a5c69f244d2c4626582c69583132c3874a7faa9a4834aa849c78bfa03044e3467186120b3c3384a6d8d2e4a6a2bec447004510ee20a81de866f2f2421d8b4b0afa2dec19b82cf179e29b456089f717964d6c8b28bcc93ef534c7e3495b89564154834495781460b4a2bec14508762d2c5e4875916221a7c189857d179a43ac43390bf12ae3174931457d88762d2c3ac8b1106261a7c5e4857d12af541c5e7457d92b6255c2be49678e4a29fa21dcbc5179227dc5e6896712b6255c82c8b11180e2f3c21d9046980f0c6416f933d24c527de4fb8bc596f62f244b3905916220c3434f84ab051a541c5e790e101c64fd491b49f7854e259c5e484ab13ee1fe482e84e905b62c443948bcb10962b024fbcbc9220e47e45e7496792ce05145bd496793ee2f240ae84e9179e2f344b3904693ef2b045888317179205145bd895989560a344aad0e519b5237e25e91d288770c5c560433797920cdc588830d21aa0cdc58890b110750cde4aa8b4b02120c743b28bc912b22f1456089f7061e0ca45e783370f8e1bc41768bcd214a10ec64b86a5180e237a4accbc909561d9405b84e30ff232ec216495592b625544ac895706121bac67a8bc510762c445e494b7179a12ac33884e3179e1fe4a7c9285179533d63758bc910762c4418486eb21aa237c0848ac1066e4a645e685ed0be212dc3528bcb22da131caa446718dce53b426984ab19ee441c88287f90ff61a6c34e905d20621c74a45851d0b2619c24fbccf5052e27da67ac30f06561efc3e3905d214a55ac5e44cdba0d20a348ae4cbb8bfa2b0253dc29700ee0ca482987c3090611ec8af4967861e2b02464c18b19e921ce6988e9d032e3e22435cee103c636e242acda303c63aba3d8c69922991d3e32986aa8e931224245855c8d7f1bc4165443f86ba0d7c21f80228ceb084c16346578b4a183a327c2a72321192e918874a8853135443944018c8e152c325433989964acc8ac431b84f609bc32f92fc85df42f436e42d986c61002150c7490ce90a06249849105010936279915a82bf00441a44103810e004617782a100220d3418d815f05de0a84008834d03ee040c47e8a7b0be2366c73a80bd2606382418c81e31c2e06dc0dd84291bee35947378031238e0562081c2a10022057c177834d03ee093434f8e4506320b642f8810285b3275c50989f1242641cc8f9424d80220bbc150834d02be07dc18c824d0bda17f42f88a0513ae284ca28896713f5093617782a100220d340fb8e45020739d472f93031c12093c719943902063a2c09e415f85de0a8400882a50699004617782a1067200440af824d1c6a38443ac8141260237fc12881e113450936177824d014604c212ad1fd1f8d0936008815f06720bbc126825505b202dc0a042d985a6400c4d842d3a97e3f1a12ac339197e050416480b70dca095418b869f0e3221ac88589b084ab03443b089c50ffe3f1a126c15f00220ce417782a10642093415582c5041a552c12a864f1f7d09567078df904a207bc4d1424d84aa00420afc01102be093415582558eb232fa0afc1bb036e004419c82ef054207dc71a8def1aba4b2c3bc901504aa552c0a08dff02be3944a918e4a84ab06ec1778d5d036e37bc9658783104a1dfc3d881bd1c9e14841508e3500220ce40fb83210496395c14f86ad207e1be412a8e511c5e169442a88c9036909562c986130b86393472583fb0b1a0eec724424d837606dc1508321049a37b49788d5a849b06ec0db81bd00220bbc0fb8255049a04aa12ac3391ac63554290815b0efe095412582512a96355a126c1b7037a004419c81f7049a548465f89a51192092c2f8860d04aa39c46fa877f2a1109360db81bd00220ce415081f70642)))) (q (q (ReplayFast.packedGroup 6 0x20c6e280630f123b22029c63d2aa500b6a9c8083076a0f1c93f400b811a34c40fc80451e2e071c6cf8f89064a06440cc932114d61d2c7648f5f1f1e3dfc2798475043a08d41aa802d0fba3bb47a38de51b8a052c04880d911ba014c0054325838e021a0fcc08d03f23c5c7c58e9d0a4234c46538f8704f21c0c19287790f0612b402387f1104a1fcc7c493af1dda0cfc1cc83ad090a3e343158fd908a637142758ec90aae3fc4303433f9f0e339c22b84511f1e184431584251faa3e3426986fb0a8212147e9856d094e07a4357899c84f33a746988ca710e606240c9863d1d923d7c22984570aa21b5c19f838d04f2126a192c325015e021a242c61325c10c967bf8f871a6214840a387830fe6121422b839927861de41aa802b275e3bb47e58805225a028c068953f01ca0c92242c6110c7a18ac7c48f8d07424b8213cc26d27a9023604682791efe198c78b82791efe15ac02684850a6607243a5456b890a3c5c74e8d830ad634c240ec0cb1b89121613c8f7f011a1214331c3bd1f0d16ee0c584ed24e25422242cf8b04f23dfc6c1808d090a46dc07a81328ab706dc04d881c890b3c5c74e8d3107323e1c1dd8f8910e6032c6e28fd91f1a184c93942799e2e09e4242855b1f1614d40e493168ab7121404683991b0638447c383c91f1230f43e988230a3e036c624808b1f1a3f646e242799e2e360c04684850cc63e2c75b8e9d194e3e1c31b83c9078e3e242dd8eed0faa3e344a08ca700be09e40ca818b1ebe3b243ee817d04d6156a13cc597194e051c3bc9015207200140d18ec903d21f749808f7b04f2156a4a0cf8d0a4e360c01988179b8a4c3c0c147d59fb24b9c6e28ec9031613ac3bc81468b7706f42dd93e081b700cc06d46639d3a149c019839923c630f2242cf17194e121433181c90a6a3e1c31b85e7902a179a331c4851a62360c019808d07323e2c1fd8c3d0faa1d5c06580a91b8a023c7c38e531dda3f6409c8475036e3e347bd8ec903de2892242cd311b0602341cc8e9d090a3e2c2b5c56b1f0d16ee8c681e68ad73adc2b58f89180a1de481c80cb1b8a3f649618e531f1a3bb409c85971ef607a40d1456b8c6e14a49648eed0196114c6e284390dc6325a242ce9d1a620fec48a887303120fd676480cb0dc63712046c08d1e2d04862a5916881b7409c1b3408d810a360c849808d1f1618dc7c3408d8c223e1c31e862b1f1a02342128450811b164c7c485410a2a34c40fc8ca50ad63dfc1cf8e9d10e61c0c960901d24e61de43c0878309a20fd494184a7073a1fc43f987f90ffa17fc2b686970dce2354242877701b60234090456b8b26150428a802907f60e84a5289410fa647a441188170b7615bc2b5869709a6066433192a89d6f023c04590b11dd93a4e299919e9c230fec7c38e05877a3dfa64bcf8d135a3b224eecd311d3a21cc0c4852921ba3b22192cde50246394a0fcc9dd064a41f41cc831d0eb23c5c0fc824b055608348488f47037a06dc0dd8f8b1d3a360c0998521006242243bc87810f361f4c1038c3d0ca23dfc4208f8e8bd30e6422843258bd227741928319028a3a4c75b81f722f2087ca0c43258bd20c9457e8aab21e627946e2816b018241f47648b8726064312192c5e913ba430478b81f90e22329c83e8e05096e4f547648df51ef60c943df905d1ca604e46e28e1115162c9c0f88c969c23527c56e816b26da285a2f4c9dd21ca17a43ac8319028a3a4c75b8f7b286204fc92f81410022436408380c526023b2470882a724664e3c2b2802527da3e22858d2c31b8942a621c8ffa8bd3329c8c685e8a0fb0214698905b80ee42a24eecf1721de277482d8cf720f1416e87f905b0eb22cdc18a90799ef604e47294b5380764ed24eed0ef21fe416c3ac8109028627746e28b53010a3e1c698862b01963e346c181eb20f92d4e6e280c106060ca43df905d22122d4c9b586eb24262f8c94c869520f207c485849dd9b8a03045c389dd221311347c350ffa0b61d6454d8aab06121bac555832929da1efc3e18adb20ba455c85f86a50e36120c23d847f21fe41e41449133136143fe55b8079074e297c5618ab706c62b42879cafd15564c048b389e4a1ab169ca5d505ba1aa416a877d0d521cb07fc78b505b863e3dec67b905b155541f683e8eec8bdf17c42f750d988a63e1a86ac1451ca5277604289dd1a61430662c90b585523d7a858c2651d9142a603c89eea13f4b9c7644a6f8b5213322f4c5e914de3e2a849c4571f0d423e28d950ca09f16a48274a6f945e29dc2db8a6ea0af169c37b4acd80f212bc8ab90bf20ad17be2f78acca0e70c5c8de507183d61c724eec07900ee2772837c5f10bde2a9a835d22b2aa13efe1eb8fbea0b70c5418b8aeca0af451482f5051853a0042826cebf1545410e2fe80c126f940fe0fb9356a00708ac35f49958d2e487c4ca91469fb70c3c18689a29b4b34240658da482db176c7ed410182da040412d4fc18a4e3ef27dfd22d05911cfe309873e9eb3176c9e34ee183124b8a1f6c4c707d9239621f927a85fb0bf44724cab85f6533a624c515189131661908c58867f124c19f4c058056301261ec3fb187921863798caa895b011c430410f895a043a745c0ab1f8139fe172933a9ceb50c499e4e718322550a737c6f12971143e258850e9cbb146c9694e5b80e639fa619c5411865) (ReplayFast.packedGroup 6 0x47629d811c844f297c8db42199fda04f20f3cfed0285072e2a9860e82e30b0c32e821882930eec1c14147807e4c2a08ec04d14be0e0a081c4890db1001681c8004805b018c01d802c813315042a38ec6811b148495f870281070e641c0400b9e2e020c046800b0392040a005c0831e2e02340058e9d0132047469892e71d92062c7c4827507923e1a09dc03b2a71047674e85990c4201cc0c4887313ba3b242a586e304d9026674e8f87011a020c78b800b07de329c20984171efe360c04c8eed056a493c0a340998b3218840de81e718b61bc446985e4811b3e1c0418f17029234c49738ec90276002c7c5808d1f1202646c183ef0c5604740b88dc51dda022c0f1930d0f2e1d5481080331c0a02120b8c1b703f505267c3808d1f12002c78b80831f1602646c1881d1e2e0474041413b811a3e240418e9d027621cc0c5909e8277002c78b80831f1602347c480991b0600c41f795090f021d54054808b1b8a04747c3409981323a740e38102823b18aca9141039c6207ea04cc0991a624b9c764818b25ce3b242a2811d1dda16543c48dc500be05241ee409987de30143c087d322763dfc20a8f86811b3e2c0418f17001618942a580991d92040c6c18171039645a40468f17010614bc1138eed011e16542a5862522d20e643e5800b07de329c014818d20423d7c3a987510d8e409481c8c3d0fee4c347bf8dc503c23ff409d8f7a83973c5c04180991d92040c31281cb03ba07ea0e5cf170106152c312841082e3002c78b808301323b240818d830a9618947c581711d3a14bc8b482271dda072c046cd31011a0f0c21141cb80160fbc01481cb0ea64082113c1b70b4a192a0e5c399204a30f47bf83bb1f0d05c60058f170106026476481031b06152c3128f8b07de00c4a8487810eaa0ad40548eed01163fec6e2814988723e1a081c54b0c4a3e2c6cf8e9d023a3bb42ca8103031234c45a98dc50fee1e4c0a48039044d040e6cf8e9d023a3bb4290854b0c4a040c6e284eb0ef21c0c0a38d3102933dfc1e18cf4820704747768d9f1d3a18940818f5f02922d4c6984149a58a1de480a8148820707fc1a081028293015472981391ef607841288170823b16940ba40998106152c78b8625194e4c0c0c0806f00da234c19740839e2e052404181c91f0e18dc0fd40839d3a052400583ef04f23e2428d811d1dda020c764818b0132360c0d1c2b5249e4af2041c149064a34c47c6859703963c5c00583ef010e06547af920b1b063adc15a87512072060c0d18dc503d2020c980432580160fbc60287810eaa1f4c15a913b0649047674e8279039604740a443259efe10646c1411d9d3a3e2400583ef245e04746c1808900622ffc05442799d3a072c0a493df1e2d089e80d941a839705247c68f1700160fbc0e781bd0bb6360c7768eb70b2e0ad43a98751203640e40d18183282e07a46e28f7b0dc63e2428d92bd032a41dc7af41499f1a3e2c2c98f1700160fbc0a48f890a82184c624881b103e40e43f89025044e072c69882791d920c9477694170306298c2ff8dc5011e109402f83dd1b050c963b781b70a7214ec0438f8f1efe063c1b58f5f046a379213cc03f08ea3bb40c193b51b89072e1138f8d00160fbc62488230eaa207c812881b202a3c5c653913b1efe09e4764819104124b7c7c3941703de371420381b703963dea13ccf1700160fbc23a8a6b1dda071c6c1808f005202a2113cf8d00160fbc62488230eaa207c80d881b20723a746028d31044e3bb40c18dc5056a09e46c142b58062408213cc05f07ba51449c0422780160fbc624881f20363a746028d311026206c80a8613044e3b240c584ed25be051c1cc8dc51efe017c8c942279d3a30146988f17044e05d48318d8282eb06ec90741499f163e3478b800b07de05d46cf852f1b060524698876f1dda023c97b8ec914c61e5c3aa80a900663dfc0d6c3c30109052678b8d9f1b063e3400583ef005206b4297859308ea06dc764874b010e29ac0a48547009206347bf8de51ebe0d5428f8237043a3e3c7a3836b0ca21f320d6ceed011e02a43a8903903064c346e286e3282d05d67c581751a620ad47c341759d3a14847c681751b060fd40c492c50ef2405497592df03de41e46e241758a423e340d68eed04f23b24a0b80550312151c845817484f300ac29086e3102d06b678b81bb035a3b240c48086835b025c78b81bb0016021c0d6931f03263d7c132825f0ee102361e4808c84db3f8430441cb8582405a04cc4171f0d0236311812080a701a4616400b811a002c0298d991d39014e7c38f17039e072c01d80b5012a371404c93af1dda329c31b805304da09e49d384531f12346c2218f7f25ce00e47648545211e404a000c51b0a8a13b44078811202a1dec0ba80011f79072e6538f170396011429a8f8704f3073c31b8e8b0169072e7c38e9d1e2e073c31b827908a6291439c8d31274e072c7c481cf064a14c468d8f8f0e1e3dfc2658443012a02d40218de529b2478446e4325839e329c2f341cb839e329c40a81ca810709947bd400b811a002c01d8f170106071ca6e80b481073a740418e9d1f0e09b60298f890316482c76441f984da126a041cf8b1f0e00ec9d78eed0a4216540298f8901060e641de8f7f0faa051c7c687830fe61212041c0531f1200ec9d78eed08ae18ac7c685412702)) (q (ReplayFast.packedGroup 6 0x3ac34b87ed234a05145068893004a08643f180c714013a6e4dc89d52402274a749c235028a0cd41a181412a064ed40a893e519e13a2ea6a83a906423a2c88c8057066e01dc8fb4e8ba9aa05149c7856500ee3a4403b8145066a0d0c92f8141276a3a2a748c1451d220cc40a0813f276a12342498497093235246a5845327da4f94062950e9d233cb479a93db1a2d3a2e6888d0f27da4f9494784529cfb015c5ec4b4d80ae2d3273bc6692451086e19a821a9c272d845768e13153539be9508f489b4f2bb40b5821a900f12a42b29170868b02dc62e433386c6343216ec16b05b9086e10d8eb885bb3acc403930326023b5c78d81eb1b4d086e403930326023b6c79d81eb1b61070e10d81c305ba0cd41999263295608b473742dd8386086c37882dd23d9070e10d86f105ba406485c8335068a0b240e192b699ab354469f846519a933f668b94cd1d1910ee209843a84370a9c3ac83190bf60514863821b0752188c9c784f90a16226447c897f025a04a4349816b2a7201dc67e4895894a11aa414d539105201fa43fc077019d086e14494d5028a431c07c821b0c46259473a88a284370a9c3ac8145218e03e4a6a82890752188c10d887f112a4804450421b80ee39d410d83368c4705149c790c7092e124c24690c905ba0c64a1882e52a1e02ac3114e7589a24d1a731cf371591393e79b8ac684ff1a5c373866904fe4882718d551062e48ac8de4e13aaa20c5c3d488671fad384629792fc85ab50c4a884281845242aa077c20d04fa03bc00d93e681df22ec0d481a7041a39641408241048603dc077869105a90a0645d81a705fe50c40b1816502160a02703cacd0ff907ee342935d054e09240fd8eb49c0b50d426f467585fe19d23efc5fd248917163ef85c5241137f634482489bb317c48c54da5863a50c26d0caa329422bd26b5c607087d35762f8924483eb07d44254cd38606334a6aac07b12d1222e060888a9a3f3e641578ef699eb05540a78242978b1c9c5e2485d90ba2da2677c2ff047e4ce264bc6131e5531860aa84fb029e1434349824298bb01dc12a4c5b80e60952445c5fd11152ffe18e82ff22f52dee79b8b5094fb038c9cf4a638bfa4a4a52ac66101c60922357c29b0d5d00060c580008943128489a4a5385fe4aba522c2ff26f1268617f8a54932b198c7e8498d85fe294a40bc297102d121628a8484917f0bfc963464f8e4a193a45dc2ff2121091e17f8246848b0bfc122424985fe0922121c2ff0485090617f824090f31064749483b85fe4e6a171c1531bf90a06171828088bb0d6c22e431b86364c7a41bc2ff13411f7e17f90d08faf134472747cf85fe3572166c2cd24050b961728e748f9b1344709479987f61f3a3c4c18910f11c0618b899483eb1e640fa45fba60205f40838142875728c41c2cebf143d0bfe17f82cc85f7315c3fe42cd859a1f32178c98d22950b3652282f1106e0bec17286e719ee0b34a7642fb85f629e2178ca450dce0bc441b82fb059a20ea178ca45070a29141788a5f05ca0bec15186a50fbe1e2467b86ad0dce184416688bb117e28a4539929914f60ca426b85fb0bee1f043e187012062455c85f866d0cce1a1c3eb83ab14c929161728837148a0b3417d8c651441217654f921715e1215e42b8c6110b91f7e3ef8a6314fa0b945b14a7d94c61f7c16682f1173635545fc4a638fbe298c17d8a7694c70bc417d87df14c520ee41d8a3c94c71b9c166816718ba28a23efc7cd05e21cc453182e505f62dec3ef8bff149e134ca7b8a7c97ff2ce45ce9047062a2ab23efc2a314be0bc417282fb059a1f7c35286e7172212ac7e5898f0ffa19848ab90bf0dba1b6c25b855f16e60eae03c83aa96f71b9c16682fb05ca0bc45bd84d302ce0c2486b4b7b82ce31745104a63906e291417d82e5216e28c2522c8370612134c16690d6944b0a7488a47df89a6293c51584ab060e1f7a4eec4651c3d25060a9921b028512fe26984be80fb01f42b383aa897f522425f438585f60b945264159870a0562413c0790fc2455c85f810f104d21ae6bb886b1e7123766588cc107f63092439cd3f19960fec6a6486b87f63c9242cc18b19fd17ce6ec8e631ced12be2579096885f17cc21747cb89ae1f2a41bc2f10f11207e26684910dbd207657b829113bd205e14e82911601204e66b8e23032e37aa3f8c29722491fae03b8d1e84cf09a413347d589aa3fa23e6c2fb145d1f2e26c83368f130bec0b3477183d607c4677476b9ad6032c6d0474b838229aa0fdc1c903f51ce622680848df713443b546c783821faa2c4c0ab024649e20fcc26b03f10bbe2c484b705dd1abe14a8afc85df1ee417746779f0234b41d08f7c8cc70d741af8e068c9710dc67c4623828a04aa081c1030ab9171633b908c865f14bc197931e8b8306fc992432f8aa24bd4037832e8adb188c2b644e78b82139c2e246098932517a2ffd2d110b1179e1cc84568adb152c854456b80c220a22a3c4b72a4a40f45bd432f80da0cba275cc4d1916093c64044a780764e8a1c0cec51dd607947c2434186820e047ab81871d35110e8198c4887eb0a8c36d43dd90d63af21c0c381068102d604a80b50086498a1c0c18f03163a421b5c45b106d0d067638e7d032a3af219fc5a1086909369d9824d0c1d0c9604580da84f30fec06d42759b4a35ba136c54b0821) (q (ReplayFast.packedGroup 6 0x7ee8a0844683a7092438a81d3026507d628f827882c313242a7915882bf09bc1214011828a0042076cfef09c5004600881f505ee0584392834d0632259c1a88bc50d0a4d740fd864f19ea33bc2ee85cd14a613fc28582ee802307d4076801105ee4e344bf897d0eb2535409892632a062c945e980af05ea0c0c34f9043033e2f8a008c1f501da05845e2801106425354395401183ea03b417b938d02c22f143ac813124c60b74057834502be12c42f880110eb205844e2889711320a541a482192a463c1a0afc4b1053a057a1a2c8d9025a188a0b5c4b11449057e2b2816b288a2bb2076c1f505ee4e340b08bc529aa04c493182dd015e057c29283452232260c4c28bd716ca1a7c18b821909a22d2c9378be7093e4a3c0768bf0868b07d417b813124c605845e282dd02be14943ac83448a4b04b417a43459f8e27dc3fc93d115e1057e07194d506421a5c0af911900ae2d34562921303371494433415f8eb2057c485834482bf1a5c25494d50336057c1818d5d07520cc2311c90b2a05066e7e387ff105e1ff43c6943318ba07c40cd42dda68a188a0fac75903e9068607382dd03411fae05793f286770cec75f47ab853a462490847a98aea216c87d472b80ae2f42380c31520850d260b0870100223c3217ac2a511c2540a16cc317208507de16c91af20d907d617a816103ee07d40a294d5207e23f41a488f916262a2c7f585f10c2a20ac82e8ebf0c462bb21a4c1f505ea05840fb8145207e23f43958a91069227dc579472b83ea0bd40b081f7028a40fc47e94d509a63f0c3ff882f06921cac47182a506891cae57489f7150d0d2618c834582820d140af42dd81ce039439e41f583ee0bd40b082dd06921a7c0a2903f15ba2fe418b85f103ea2d8c375872110da1eacaa88a1683eb051417a831903ea05021a4c2dd03ee0bd40b0814529aa40fc9c7834904361cac1528e31237a21a44178a1311c627e2395c14505ea058409f815f020e0a4403f87ea86273b0c97c8d28823303fc08c42dd83ee0bd40b082dd028a535481f8a5f06620c4c15291e502bd0c4e34f84ab062e29fc0af83191aba49bc5b341f583ea057a16ec2f50d3e0514a6a83492a0e0c0c189831705b90d260a282f50632188c0af8e31025907d605b81f485bb2a5c79b815e85b710a452a91c282bf05840af42939d8633fc0c98e8483ef0ea40fb8293164a2fec56d8e3114290a4e0fb82f5028a0a4c16d8aed164e2c742eb8f67053a271216dc2f5028a0a4c14a80ff04360b6c56e8b6321d6219c3d48819142d0b6e14a821b1ece2b447188a0a8527058418c87ed05b507de1498bf5028a0d2447f8623151e2bc444589f7163644640fb89c900ee0b721a4c74705262fd41a4898b0c460bc442e43498e8e05841498bf5028a0bd426f87fd217e553c008956706910a4ea6a833105261cac480862315222354579472b828a058417a88930e5607dc4cd83488527535419881450e8e0bd40b084df05261ff41818836912705849a790511c890a4e0b082930fdb4b741a4429382c24d3c722829300210cf62db833d25211f8e82781b48e73092406f82428e4f1c9c24b81428e4f3f9c0f3470f8d4612dca484699810a4ed495594128baf0c4c18a8a8a869f061c67643359d4e3dc40c98d4a82d70a4c0b5884b062e1c0488d886684370c5c1898a9a83eb0c5c2f881f48387063c6fd4161854e086c17a814502c21c9c2ec919b0e29058610d926305ea051409887590386175c11c821f066a1c540e78161069e0a9478b86990686275234ccda706873bfc1588eda866b175c17a8145043604c4057938d24c60cd41a1813f240a3a4c44b8fec8baf0bd40a2821b026202bc93194d50472175c1a18715039e4a041a745d7a4c608e4071814502620a24902870f1d260cd409f950301f22a3444643438436498c11a823905ea05149c683430e0e530a198c4d1099e0cda10dc2a704350b7666b87391c41086ea6a875903860ea416e821b143a276c4e589ff142213544058a1684370b743ac81c3066207dca6a85d70fda1d641d4869704362c8458c8a910962135418a926f164d086e3ac86990626086c56e46998626086c73145d78eb21f8c5b142dd8eb2070c1d4828905ba175c4e489c3197e3d9a2ebc759197e175c34f95071429175e2eb8f671415175e34c950685bb070ca6a875914020ea414482dd0bae2a2c3ac8b250eb20c547b38b1c8baf070c19881f7028a53549c78a01028a0c4c3ac807704360a940a093b51a150b76374875907521f2c0a282890e8e0b742eb8b17151e39d418a84831339175ea0887fd217e484407c84830bae04fa16ec8931c62393a10dc16b04360b72500c75907520a245758a011c252bae74d89d8940328045788f37169d2806449906515d5224e9008f37066d0cc615383308fc72dec57943318fc61d640e183a90e8e0cc45078a15143a27644e484d705e10cc63f194d50eb20cc43f6cb2d17b63cdc5fd43318fc61fb40a28893066238aa449c1450eb2050405b8c5d164a38c456d47ed828a4e3c3f1875903860cd41a18141016e4ed43f6807718ba342c592831115b51fb662e8b608fc71f8c0e187ed0752284450b89db099e23544db47ed8fc653541908e7d028a53549c785650e5601dc74847e3a9aa051417a81c305123a2c94b938d025e1d3405780e30752) (ReplayFast.packedGroup 6 0x24c44968921099e432c03c87fd100a455c85f912d09ba02cc17f813301c620345668775022a01f41b280fb01fe03f414f87ad025a1cdc05c936489bb12dc17c89210026006c04084b506b6532499b8d3a870b004c00d84b7010212d41ad838512e6253403c84dd299240444af44dd896e0e144a684b512e625ec267807900ba02cc17f813301c61dd414b889c87570b3ca7d4385896e12d402e835b06ae0e144a58fcb0ff241741d580b318da25441c4812c8757141c28094c91ad50e1625a84b706ae004c00d808100ba01e41c294c91a921b2c36a898c870b01e41ad80b3291a31b42d6838513020c6405b80d3025a1d6c1d4d05d07110e1603c802306be0d747e582550ffe02dc4179461088d0d5e011835f06ba251c4b780791f8e095440287ff016e44b441784470cc62c2c2f68457014618542d6948c83b70bfc0ed433d860201720edc1db00b90c9e19884e08633008c6da844b0cc507460df81d105890be6008805c83bb077402e42e581c61dd216fd1b717120922087c07923e61ff43f09157217e043c873416785fe4dd2043ce0723e5017602e84ab010e149417f8a5f075203d40b3813301460b7c46288c705ca29443388a2f21fa299c8f98805225a2c2a172c0870a4a0ea40b38a5f00ba2ffc8408a41146e28ba16fc0870a4a0ea40b380f500ba12ac14d87ed05be0b945189081145e441c3fe87e121ce19846a0887506c20bec51a42e58956256ca53924685bf52dc02e42a785fe4f4a152c2ff1ca5066ea0093f71fb902d624f84cf09be20143e4830d2131021e0cd805d093e133c26f88050f921ff485f80b502ce021c14b9113010e0174aa78a1e83372ffc02e849f099e137c40287c9016a059c043819b06120a5c195419b810e059c14b9152816b0c848f380b48257127c267833c816b1d6405a812b145e4d14457412b83360a943fc905d20e602d418c8141016e0b7c02e812d05ca255c09542a59f9601720cdc05d1f96229405a88af00ba1fec2ba819b146a02d416f849f099e28bc17c88fd063247d452082a7054a490c0719250854b0174267849f23ea290425b87ff105e1984152869511261b7c723855f0e2d0a963fc905d05490be63fe87e1016a230c520869724420a7404342a59bb2287a05ac2a503360d5c34f8327149e291c1c28a49089a4ab402e849f099e44149228a2f0bda0be40989451016a3f7a1c2c69f00ba127c2678a21062e1f7a193c32706af0a9402e88fd14623f2c375819b146a118c3fc905d143e484c18a92b90d2e1c7451c8a410bda113439484b70b0620f4a288641068e40f2152c05d093e133c1528a3109ba1fe482e8384854b0a94517869f00ba127c9569104854b0c9c45388a900ba127c26782f909ba1fe482e884b252e498c1529502864f1a7c02e849f099e34da0cdc3270eb20174267819b21961fe482e83ab1096452c5104327863201740a0825b816e01e412a419b833601742679163010d066e1cc819b04b61ca4043808500ee337a12dc05d099e3f0c3fe90bf00ba41045388a408337066c071911900ba127c26780ff00f2523c7e1419b80ba133c24f84dd0ff2417488c9263145e41cc515411985fe04aa02ec05d149a066c51e914b10da1f2408c8167061244e4043419b82320c9c0b34119823229e43ac8a3d033628bc02e8a4d1cee0ea429241198eb228f402e8a4d2296219c85f8a5f24ba149407184a50232021a0cdc75905f2017445e819b0d0a193c1538725243217120cdc19b00ba29320cdca790eb2498c51e80e30336452a0a2c2ff025d017602e8bff1479017607f8899028a1a1c0b38a79051a297c47f852505ce11642528723061a1a7c53b88ef283e0cac3df87c30e1a41743f790bf04b6487caa6805d0a920d5a44cc89902ce0a3445c4899810e23044578899145d23fe17f88c111fe059c8f3831905ca04ba47fca2f10af1b9c66d46878d0e28f447f8a2f10ae14941d48167041628bc42b85250752059c155816f145123fe3438a3d118222bc0b382ab145229d40b748af86320514172926290af22bc8fb4687a0b2479c193c68714f21d640b3955f0eb2059c19384e914991f0622d9343013a54ba343c6870532021a343d39117fe2932193c6a510ae28bc52f82a30a4a135c19082ff145e0b3c7af86e90612414c398832709061f043e19031217e1a1ca514857917a230442b86eb061253e453b9187116d215e53c82ab10ad22e607f830d19b6507c19586e714ca1f0c51790fd217e438429280e3214522667188a289127198437e8d1890bb371409c8f7a885b12ac216899889770c3c44584bd097631a423f91748fdb03d43f686611a8221d41b08bff10ba059a3f6c0f502ce1fb46a0887506c22ffc42ec85d1126291c14d82fb80f20bec8f94893a96e059a42ec16710af459452647ed82ce1a3c5178bff0c46293416790f48c4712a4a0887fd0fc243a2292ca730a4a188c5ff8a3a8c4712ac31181670f1b0a34395c30d12a9188e29288b9028a1d6418c8a3b09560b948709215145d149652584ab0a4a059c3ac8a3b20aa452a292c525060e289a292c4ab0a4a51943e34525aabe0caa27fc0b328e90d4603781f8869b054c91643499a96062476743459e4e325c79442f79cb63a8c84288b085eb0f8c20f428184560a02177c6e7131d0b7626986e710ae1bfa13cc1a70d7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4485e45e5802219922edc01127fd17660088fec8b8b0044a7c458b802251ea2c2c01121bd15f6008944e8ac30044a81410b8022042a2a4c01122b1149600890948a2300443dc450b8022264a283c0110cf10f5e00883d68a0300447f944f980223f3a21fc0110a210096008802483ef1ef42ba81f6880b0a7413f4335866a10140ca81971a5110168988e968143004424d950f026a0282058c0ad016200447f6813e869f071c5354293852623a40c6834e87531a9418f43858bb2017216cc2ed05b10d7e084828686bb18dc0ee4125824a048c180435b8d9a1cba180c40500b9075e0eb805c85b31bc499641d9a71a0172096c69f05b103ee255877311be336a059c0b712d5008600881532435006e67d8ec103263a0a008c01b0042004417c80fb0166259449f93630966260414d8fc512a2218c3fe84830fc2455c85f93a10d6d02ce17c8021025a0764059893083b304b4010830109a600449b184b305f200844909163111103ee17c802103b201f4a4685ad06ba03ec49f8931206e24e207dc12d01f60d6a1aec2f900224d8c09684b3124203ec4a8435b83b200449b184b3004225444c09479131103ee01080b385364e5203ec0b300b9008e17c872e804301f400d898b00224d8c259897f05f20e1449e401b905a0042009c5db00b90046008807d00460d7c17c80210026006c49f893d125a24a43348e7b12420d6c07d954886b7004417c801b127e01f449e892d0cd2004c494850b09f21a4c28385e30e6a3ee449c401b825a0044010835b12ee006c7e588050f920a6c889435b80360084180c4a9220e1fe482e8129861e3f5a07dc5ed203e008200dc013004201f400889751316258c24f801b130a4a441d487f88037008403e8975093e00444c5802306be441c3fc880520ba44b400d857d2a9202dc4a791ff1141006e2f686e7061e1c72009c1d90a0e13e400883010bca16b403e80fb0026006c09489848037142c03e84f900221a4c280858505f21cd44018fb480270044010835b002604a400d93690ac10d6e00884cf09a625da094c02100fa00445fa894f29262282010c02102520c06448805c825301f400882f9060225fc094850b09f21a4c39a80210a0e179407d858d254e3ed2180c02103b3008c07ed40900b9008603e801105f225bc4bf81290a1613e4349895d00421cbc011835b1f4e0d8c7d7844d129500864ae807d12fe0044094898105f2142c27c86930a0e25ec2f187351f71006e00885630ac1004e008807d0b162612008c05d01fa4d1402e8011025a0c042838021036a076405192050dca01f40098501003601fc0c0835d12fe245c4b188a1060e530403b82970ee222da1aed16512222214187943722790c0603e893d120a24c419888d483b301741808011240a4d142838501026204cc0ec835d0bb210fc09686071b6a04e40ff84dd9db63cec0f48f1c887f4d14283802103690d7628380210e2a08fc0da81dc83b3004403e850700421ccc38381b503b218fc314843e86af0bfc099431985fe04c214fc6eb15fd020668983a11e4101f6011801300360be403e90cf01020d5c4a5893100f20a7c2258319121a10fc09686210a490a7e1ab895d053e01f41ab835313010a7e1ab82f9126201f4867894b00f2004c00d808106b61b9c1ae8d3f06c625bc25a829e86bb24c403c84dd00460d7c1ae93e30c7e04b4292c30f19ae04e468544dd887e35243148d0e86af0d5c37c82f909561374096921711da13a43a644dd86ae01f486783858956441c3fc905d100a44b4373812d061e1c742f6857d016e23ec06943578026006c03e90cf0102008c1ad8357244a112c3ec843f132e24321abca5f00fa0d5c1a9896486af0d5c255833109be201489687f920ba004c00d807d219e02042838021070a251c4bb934500f21c8c902890f036a04b468286e5061241c406943858026006c03e90cf01020d6c1c2807906c634ec69f88db1a190e1603e90cf06a625421abc4ab00fa0be41ad893f256a338c096892d12524d149489205120a1fe43fe86e5062a41748ab83570bda1c8423f869f11da454425b909712410d5e2559291100a44b4011835f0afa552405b936512410d4e9ad805c81fb1784448407d81fa21bc07e897b1f9620143e480fd05f224e403e812d0ee6454447e40fd80ba03f4252835309c61ffc41783850b5a0d5c30a80fb0bda15f405b88fb04a90e1602e889106af0d4c07e84a509c6201489684cf06b6004c00d83850bda38142af835701a602dc331807f29950d5e1a980fd094a133c1c285ed1c0a157c1ab84e3100a44b403e805d06b601cc03c91ab2996250c33185b7016e2544068830101460feca2e8132870b0d5c1a980fd094a138c402912d00ba15f405b8c5d01a2028c44785b707f6228c7fb830110b50d5e1a980fd094a138c3ff882f06b6186430a855f0bda10fc2be94cb016e316a1a9c2f9126201f41a9898122a2215c47c435385f224c403e934512221bac14fccdb12a503f66de805d01fa03ec52f835681fb0be403e84ab09c61fe414f80fd14be0cda14fd05d06b64ad44969151240a23dc372906881fb03f452f897681fb12ac27187ff105e2014896807d06b616dc52f86190c2a157c2f6857d016e034c534835681f7008c1ad835f016648fa03ec4b7096a127402e82f90d5a0d4c1c288711272) (ReplayFast.packedGroup 6 0x4ca291c93f0a4631f249fc1c706ad148e1ab893d000e0e6463a82f9185e379c3e988230a460bfc63984c91b321c4c63d86fd0b2a3eec2de86ad0c221cd463f493d8eb2402a49cc0ab004924c63be83fb11b332bc37e8c988efb306437e8c2283eb023c0fa47598eb2113c0a784c708be123c2488493090e0be403e84210bc20bfc33187c1046a08fc11488d907a61b7c0a3877c91b3124424985510af61df61418735102e32523acc4c70836366420e45f9833217e22ebc1230491086e2eb821b15d91c6e648818f18a1129e25393a3007e07721aec35d03a91c2e31e862f03bd10b62fe842c8c0319843d544ef832e311a23ec66110c50c862559545281906fe3d3860109dd05ae67c859d03ad046e58a832a802301cc190829706561efc3e187c720ba42fc852811301c6004423e848301fe1c7c38d8fcd097a1b9426f811b02d613fc17f932d037d13fe5fd84e9164d06fea008b53007653740f387651fca2c942f882e70e4606fa0b5c2ff0dd61b9439b8b6115da0a8c342813304923664389411b8dd601cc14b90bf0226038c3f083210d5a232c0b586b7037e198408d84ff010a21d45f78b1d28022d4c3b244ff968621d45ab411b8cc21b9423282ff02361cdc1c2871282370bfc190811b10c62c9a08dc31d0eca0b1c9da857d00823d82008c073052e044c071870b02363b5423d871f1f9a004425584a5064206fc3ac85ed0efa13fc2fe8ad115ba444456d477da18a017c9da86990082366c5f6475997762ef48888bb2802311ec38d86eb0e3e3f3425584a524aa487c27f84ab094a021400883bd0efa2b42008c0850bda004227fcbdd17ca44445f140119fbe2b6c46c8ad115362b74063801082071a8c08144d799ea1d62202c4d708090cf619e84fe84ff135c13f48ff8cba23fa476c03928350bae0a888ec84f30bac13c471585fe1c522c4c0af0b1119e6a188678921b24340ea492d99f245aa494c29713e52486063879a922f2a4c0608b32902f205c6134911855e3b4a487c2af05623bf2486c63503b9242e03e801308452416279860e9203062c99346538ca63fd247fc2c320ad23a66288c530dfa31320e2c4c9098e23a40e28c9c91f734c46a886fd1a99008602f802091f322a411148f7818e0812477d1e11bcd1e6e07880eb0049174ea2d82a88afb083415444ef87c2174c2be420581d603c40104009a0721e6c1028207001213bc0d248ed812a01a401248e99972133246fcc790999231e25486b126ce4a42462c65d0ded230e2ae85e4918331ac0cb8e88917b00143bc437988b612d41bc86868a0f12d428390aa91731bac66d40f381e6116c285821900d61a1a177c4a905dd0bb637882ed059122be28a8545032215ba454cdab019635c2453c51f20f522963028d03063d228e303836a9143157421f489d847e08ac52c48999a8e4dba058c0b1026122462d6888f85fe1a147ee4889842e297c39946a18d421a8c2a484f90e25221617f800a80af2dfc02b8b9c80bb50b402e41d183a2017213cc27900b91ca6394805c83a7074c02e434d869a0172393c72700b921c6a4b805c90df493402e443b88760172436cfc900b90b5616a805c81df03bc02e45898b12017233cc67900b905b60b6805c90c74cd402e47118e220172171c2e300b9216e603805c8ccb199402e46638cc6017217ec2fd00b9215692d805c907b32ac02e482da81601720d5c1ab00b917962f2805c835f06bc02e48039eb201723f6d1bf00b91fae58f805c8fcf530c02e42e985d201723efca5b00b91f66a2b805c8f831f9c02e47b9a49601723d6d00900b913e627c805c8b9f173c02e45cd8b9a01720e4c1c900b9058e0b1805c85d70bac02e41c7838e01720e7c1cf00b902be057805c8383070402e41b7836e01720dec1bd00b906ee0dd805c835306a402e40ab815601722e5c5cb00b9077e0ef805c8bbf177c02e45dd8bba01722eac5d500b905960b2805c83ab075402e41a7834e01723d2d46f00b917862f0805c8c9f0f6426591430805096617c81bf80ba32ac32782ff172e25e456c830f0f721f9c0df81390f4a096439047a595b22f8430584530bfa3e5a12ccb9715b2516c52c88fd04061a7c14680ff18bd06fe02e82ff0f7204cc05587e7172e32ac4bc87a503ce0964a2d831d004a2d7c1ca87ad037e45945fb41bf972e2b6402e8685054609141248a1303fe09bc0df829710aa3b4a3d6cb9715b20c3c32782ff17f21cc43d682cf10ba17b478b81eb298e05d47764259972e23f418f8cdb04b21b9c5fc47a595b22f8430585fd0f491ee60718ad9172e380450947ad972e556c5fc47a597c2114c6e6464f85fe01744bc938f281604bc9c680eb0bb208643278be10c16114c56c85fd1cd109665cb8ad9061642045f586f105da0aac0b784a5051a03fc5fb87730d0a1efc3e18fdd0e1a42fc34f8259022e080c0718e7e8aab155421f44ff89fe01723b8d04308fe31a23acc6070dbd1d362448497092a356a002d01500091cde37386eb16c5004600887c08e5300443f54161802205821a6c01106991c9e0088d628e4b0044393472180224a3a16ac01105a91c5e00889408b1300442c446878022543a10cc0110431079e00881e68cf300447df46718022395a171c01105c519960088df88cc700445e7464f80221e9219cc0110671067e008819e8c0f)) (q (ReplayFast.packedGroup 6 0x1cf60cb89088e6b0e8477c471b8732214a389c40d2885016601d809500b11ac679a869f9e72184c79d450989f614242f1824e8817443ca59832a85db52ac0de82ec812f025c266840b27f1198e430843e8b7f34cc7c883a11f25166e17f8e4a8b2300c4221445f8956430a216c48f08be2282060c0c10859052e6748195029514e6728843e8a4734949208ce489d733dc5558315166d129e17c89a688eb062469343658066147c1fd903486ab0bfc6c14287955e0c5459d410b82160a1a1a7c8550bc2465a145c59b0ded01be037806d2aaa4f52127c14f02a6075a11ed3fb099908ce39090cc840f2ca427c41fd902a421c21a41f58e0a1bda0f6c415008e4eba0e2c4b72a4a12548c282390db1069674c863f1d39064631e863f0db5063e06a87610ffe3f120bbc69703f905367538e85032233b20a5c18f03323382099c07d084104c607a89a0825f0bfc776412185fe3c5a048c1310ac204ba02cc05f0049002e34f831723b646f2003c2f9038e116c00487b5000e07240ff845b098e108419b800b0c7e2372005c23d1839001e0e48007045224fa003c007038e116c00487b5098e108466088db1965001e263845b00121ed40e384210992016423a800705fe0b2c1ab823f0e2602440478121094e002a090c5951932320c46c9304801708fc17c8475000e002c01983fb0296322c60182331946002c0048669194e04842a8863b22d1048624884870dbe32741d08ba68123116c00487b50241016617f8091127e131c22d80090f6a071c21084c9036e001c165823f0e260164090cc1b183230543be82b116b9016626481b70596001c248849300160a0c263845b00121ed4210871300b2048464c8539191904862488493050600cc1fd814b09d62c6202cc4c9036e0b2c22d80090f6a002c00387130266023c49888e900b200a446c814b024205346454121805206dc00380090742052c0e28c9b194218f40904091927e131c22d80090f6a071c21084c905fe08fc389800b05fe024411f845b00121ed426482f9036e001c165813306ca0d8c0bb814b182a1df41588b5082ef1244249828319163204626824f137e0a5c57b414b811e40843a8875720722094a7188a705621bf46434091847e01cc071849109260a0c22d80090f6a32646418caf189e32340a586fd049e0be42af823320522c3a005c1c725ad002600482ff040e0242004c091009a116c8db814f0922124c24382f9034a0024824874b00160f0c145823f04521b7c0bb8c710506205a0bbc46100c600949da947680170244004874b000e116c8db814f08be198c20981a505fe123c24383d50aa21f04248849304520a0c0fa40098122116c8db807d01220bfc17c80090df2116c8db853b098e1244243817710e20a2c11f86df0e6a0d540f6800a8517024417f828a834b024417c845b236e131c1a781a486ab117c22d8693198907b637e8cc080130bfc004809108b608fc0f6428b88b607b2004c0910012081e22d91b7046a1f02004c0910012116c11481ed8f8246da093c29516050026048812708b646dc26482f90f4a07b46388c7318de31ec0e0800883db116c8db84c90f4a12442438c11038e06dc64f8c8502ee001c16586df03da0ac45b4412785f216b4048845b236e131c09381c7034b21c40ff412785f21324389845b012246dc2638491090e31fc03e817710e21b7c39a409189921d6417f8091046a08fc11482f9024e081c0d28c7118ea31cc6378b2b04660fec60981b10013001c16582b1167a276c16b828b00121eca119cb83052e27fa02cc0591815081e0938091046a31c4264809104520bfc11f8713029e117c27c8235040e1244249828305f208cc2bd881684670be424884870dbe205a103c4c901220bfc11f8713029e117c27c848f090e15441aa41a5824e06942df8006834b024411485230496049c0b2823f05fe1d6463e8c7318de31ec32882b11b32081c60987a1011e1e540d28c7f18ee164411945238d62148c00346b1824e16fe0e08c7a8a47024411a8229024e07d42478487263e0d560a383d283eb0bfc6388c7305f231bc26482ff033a0b2c1588c4b13720a5c572412782ca0be40488229047e08d417f87590732053c26484910926071c0db81c9000e0b2c389812703ea0a0c0998c9f192232146108c510562093c57489b9047a06341e48c0883eb15443c3932a826704cc64c81f5183104ce2488493050604cc1aa86fd0a7207d460a8523181d14e66418c4f0a470ac41278af286ab32bc0fa8c228267305c0fa8c8c824f024411f84c905fe07243898229036e0b2c00381c7046a1d641cc83550266049a1aac48f090e0f4c0488063255504ce24884870dbe04cc0a581f51846305460b8c1f0efa0ac43588b68829712442498283090e1b7c6578c8d1906313c65686fd049e1ac459641338922121c36f8c991946322c64e8c19189a0fec358818f13f9049e0488235192208a46428c51049e12442498283047e121c36f81ed19721c6c4e440918a4608dc0488357264224cc638409185fe02446cc813281230bfc048893d000d02461cc82ff0a4614e4093803f0456053c230814b06ae4c845d18c2f18ea31bc63d8c2901b200dc1aa82b10122538c3c9873d00a224e2093c2f9193231cc64f81c70ede147c60c800707f630f42ca87d31046049c2df493d927a) (q (ReplayFast.packedGroup 6 0x1f241878dd70175142e23e94f30b9111f614d850b08ae057423e872f150911f6254830d284211f4873472f861e1cba285c2ef0ed9114652081090eca0314063832308a2142c1ab80e10c451db622b829b14862af2397c697284211f435b45c98e5e24a42e4472f861e2aea2e4c4570b922f0c631832a8b93115c55d84bb06560a3c3e385c9214a3f145d3445785f21cbc5dd8b710536115c5de9395156d115e17c845716862dc43978bbb09620a6c55b8697061e4ca4800847d04b11cbe17c872f16122dc41468ab7061e115c5a1832b19b61efc373905d177a212ca7982588e5f115c2748b4288af0be45b8845722ca2eea22bc72f08ae2c22397c2f911722dc222bc93905f20a8c5b886eb0612516c4a4807d015e02ac5d2876d0e5e2ef410c83530d0a048c22b8245010a416c001493985f22dc455b835701c638044f748798996434a3b6c2f90dd62dc41678a7b13dd1cbe4a48721156e1dc41474623815e24e2177c2ef0c460c3c55b462385364e4a177d04705f20c8c22886f90d5a1cbc181830f05de198407a93731a820d5c246804710f2050c8c7876d11f50c8e334862285df12a426982ef06464752228c6972a0e0c3c55a428f97560be41478ba9134e2ebc5b68451210252dc59f428f85f22db44d38baf099e3f2c40287c913722c141478ab293730be44d38baf16da11440ae94f7167d269e2288a5f17523f2c3fc905d134e2cfc1a98bad1d7e2aca4d3c2f914be2ea45b684e9016a2c12228c45114be2ec4a4a910705f211445d889a7167e2db43fc905d09d24db45824451975e12a45d891070ffa1f8485f8451175219a43d589ec88a30be45d78bb1134e2cfc4dc86611d9603d43ef939908a21cbc51049b985f2188c5b649a785f22db4a0688050f920eac559412785f2049a4d1c56728a51d36247874c928b38a44ee8dd4916f34544a5403f807600fc0ef487d85f20aa243dc2f902f60aa232ec65d0caa091a3c8c5250db517d617c89a5136e0b3c4d340bf817e272c2fa83530f2226e44e288fd13ee268a3c8c5f5017e272ca7988fd138a268c2f88fc70ffe20bc895888e897b0c3c2f8832b116e1f1c25e91ca8beb0be44dd8c5905f227144e489bb1fb6447205fc9c505f226ec7ed85f5281a1fe482e80bf11fa0be44dd8389134517d617c89c909520aa440b940d0f220be44dd894521ce270c33080f50fbe268205fc9c501770be44dd940d100a1f24a4d86e714be270c24f9107100a44b43e487fd217e455c3fd85750ff241747f191050c9a11fc53280bb137a417c84b80e30f8226fa05dc0b70bda127c882869b0d3a1a54269887b10fa06cc8628661138211ac23382dd017e02ec2fa80e501ce5212532ca5f1386127c882869b0d3a1a54269887b26ca26f40d9866114ca11ac23382dd019a039c2c9851f07f647a2532c2f914be270c26784ab137619842358a5b82220caa4bcc11112a6048c4bc4a5185f24c1a527c123232e468a526cd8d1ba6032c6a646779aea35cc37e894c85ff0bfc33b435d85fe0d72284c2ff0a11292e17f9100849f0bfc1274a4985fe50ba11ec2ff0479069617f81a481230bfc048434f85fe0d3a1a0c2ff06811c2e17f870a91f70bfc47d416b85fe05aa486c2ff1219193e17f864e8f730bfc3dc46a185fe1a82058c2ff0161076617f81d883a70bfc0e947ed85fe1fb20fbc2ff03ed291e17f926c83370bfc0cd4a4185fe3692180c2ff0601217617f885c947b0bfc85d47a985fe1ea2437c2ff10dd10ee17f843a87030bfc1c0486d85fe21b216ac2ff05a928ee17f8ac094730bfc7bc43dd85fe0f7213ac2ff04e928de17f8e4c81330bfc04c467985fe19e251ac2ff162128c617f8bca8d7f0bfc35f41ab85fe06aa272c2ff09c928be17f8e8694570bfc7a6458f85fe163a514c2ff1d61200e17f8802944f0bfc6be47e785fe1f9a0efc2ff03bd289617f8ccc94430bfca3147d985fe1f6250fc2ff2861284e17f932c94030bfc8e8499b85fe3b9a35dc2ff0d75266617f8d1a835f0bfc0d741d585fe07524cbc2ff201d140617f850093270bfc64e498f85fe3d4a4c5c2ff1a55262617f8f10930b0bfc64c498185fe370a4bfc2ff1f1925f617f8f5a92f70bfc74e41dd85fe07720ebc2ff03ad25e617f8ddc92ef0bfc6f2497585fe3cfa4b9c2ff180525be17f8ca492cf0bfc65342c985fe0b22163c2ff058d259617f8f8092c70bfc7ae495f85fe36024aec2ff1d31256e17f8d2c92ab0bfc75e495385fe38724a8c2ff1ea9253e17f8e34929b0bfc6b7494b85fe3422165c2ff05950b1617f82c4928f0bfc6dc494385fe3c024a0c2ff1ea124fe17f8f86927b0bfc7c4493385fe3b22498c2ff1ebd242617f8d3091d30bfc6e248db85fe3dea46cc491050a519a464c2ff200642e2460cd011de9229e2f7825891430f94266441785fe075420b81d690e30554123406d872e126c036855c8b5716ac21f478f851a1e3a416c2ff1059218628d818b20fd1f0617f87c08f4b0bfc3d2485585fe3b12429c2ff1f091ece17f85212a124b1466347a5a9a2017c61681dc8f430bfc40b90b48f2700c4530477d85fe3c5417f87930ef907fe17c81fe8f270be47ff8f8a8f0f0e64237477d85fe3e0a3acc0f5236d1d2e17f8f12885b1244216473d8dfa3ab20a5c14b0e79148e46085228e7b33a439e88c919c9) (ReplayFast.packedGroup 6 0x50a240ec2f91039273617c906e8d5f0be435749cb85f22a224e4c2f92665271617c89e4910f0be4443493b85f224ea497c2f9125d270e17c8b0291d70be447549c185f2277a4dfc2f916f126f617c8b8093770be457b49b985f22dfa493c2f9124d248e17c892293530be45be492585f224924d3c2f91715252617c8b8492730be4553493785f22782495c2f9166524a617c8af8923f0be45c3491d85f22cd248dc2f915f5241e17c8b8e92070be45c948b985f22e32448c2f9173d216e17c8b9a907f0be45ca477785f22e823b6c2f917051cce17c89e68e630be44f1472f85f227a2396c2f913d51cae17c8b3a8e4f0be44e6472385f22b9238fc2f916611c3e17c8b368d6f0be4481468385f21cb2336c2f90e6119ae17c87328ccf0be4558465385f22a4a324c2f9154917ee17c8aa88bc70be455545c985f22ab22e2c2f91505170617c8b008b730be45ce45b185f22e622c5c2f91721151e17c8b3c8a1f0be459c43bf85f22bf2154c02500d223920e2c3bf0a1e0db400987c100fa077420f85a9038a0be40099045063e205c15487a12a2e151a0e2c5830389151e17c8013208a0c7c0ee871504860af410a85fb0e4e162c387814b0e8e205c4f58a170e5602fa287c7c1009603d41c1446f94423eba1dfc3bf08de1f021dfc0130a1e16c41b683710f8203f403e841f098e0f941df86410a8e09321dfc3bf0b060ebc32986868b63216c19e81bb2089143e009807d03bd143610a82c48a1712dc41f44f188b600243da44bd87a2011223ec4fb029e1434349887088af1914384864888a3132c9fe442b8e3e1c7423d9246863f0c7410682c685e7473c02242f192b634cc156876685df14bc21f42dd85f22aba147c1db03aa14d42f1419b86ae028c05580af05a6047e05b81e681f74a1c49540bb85f20c7a022c19b008a13a408f4045808a02ec22b84ab0f1a2a1205dc11f033601142748457017603ec47e8fc70be21fe43ff905d105e0e2430a8891161d047e147811f05ba066c1a98a5f08ae12ac02283090dd627dc5da8fcb0ff21ff482e90bf1fc639244f842dd808a047c18486eb08ae12ac0228fc70ff21ff482e90bf1fc639244d4411f952a0a3c0228457061e03ec57382dd168a047c7e385f10ff21ffc82e882f0e3a185437285ad21a50b7648385c503350a3e0228457051e0b74184832922161f1a16ec28f008a115c5a48c6515290a3e22b828f1692503440287c9152a01146eb89ce851f011422b819b0dd60c2416784ab14be2edc7e587f90ffa417485f8fe31c9227d20cdc0450336115c1778b47051e2efc4fb8aba851f0114177845703362d1c18484ab157612ec14780fd174e134494887fd24de42fc2418e4913e5066e022845705de172455d8bbf125212f208fc11f08ae01142558fc70ffa201485f87c9225a0b74178819b01c60d5c05180d502220cac3958309126d0bc622b8fc7100a44b43e480450cc20bc440680e306ae028c16980d5016e0444857899085e30b7408f845705e227dc3428aba85e32d1c3418b4085bb057408f84571f8e201489687fd217e12ac0cd80e306ae028c06a8111008a1cac3428b0c833712ac0228661101a48dc5868683160d047e177804585f201145bb811f16de222417c891d023e2dbc0228b7708ae28ac5ba86971f8e1fe482e9081288d047e17c804516ee047c5ba868505f2047c5ba8457099e01145bb819b165e42e43918b731b420be40228b7703360574597419b85f2047c5ba84571f961fe482e849f099e0bc457a82f9008a2ddc48e85c5209a2dca08fc2f908ae3f2c3fe90bf099e01145bb811f1f422bd40ae82dc823f0be422b8fcb0ffa42fc3f087f9093e133c22c804516ee24740718357023e2dac0568a4b03362cbc0ae860515ea009440083df0a1e553c55180510cd603b4445838a83370be422b84cf0335047e17c8457099e047c16ecb2f03372354551411f85f201145bb80e308ae3f2c3fe87e10ff61ef40ae8af510021984232819a822f16e433682dc808b0be422b84ab08fa0be42858b6f08ae12ac88387fd217e1fe482e86e7123e246c57a804501c629744068b750cce19b455184e9165e0c54909871d09061a742fb8117022a13c403b91f0808b0be4a2d850b16de115c25591070ff2417437384d3123a0d5c08f86610cd22dd427482a3165e09141248045154617044458451062a0a3c5b9871d0e4217b44c888e504de064451486fd1b3210aa08fc2f90146516c2858b6f08b2115c25591070ff640c42ba87f920ba1b9c269891f1236247423584670dfe039c072851f05e613a4597807d0c462dac0288aa30b620fc490987770d3a1a6c08f42f385f2115c26984ab220e1fec2858b6f0aea11ac3fe87e116ea411c87383030222264405b82f28a170be422b84ab09a6297c07a8b7506ae411c05183030a162bd44c880b715a9142e17c8457095611f690b8aa288a30be44258ebf165e13a457a42ef85f211f4356845705de1844399845114ea2a52228c50b14ea1d9405b86971f8e1fe43fe94c50fc20a3c35b84510cc242e455e450b853629d4542830d223911f6a5b845685df1ab417784570536290c54a42ef85f211f4399850b05de2f02285c47d08ae12a485c86610536439ca10830f157102ee27484570a16297c05d90b7016a2eda05dc4570a162c3c542940d100a)))) (q (q (ReplayFast.packedGroup 6 0x216246dc057059e0c2446d48ab8212096425580570eca050c1819083114b096454e80c116a9224612c8057281a1ff485f87f920ba0c8447e810909560f84390876502861b9c18188911fee0d8420e84491fc6417a448c05704b2420c5ac47eb84b219b402b8bf3101a3f2c7fb86610ffa20141b09157217e1f2457080c1061e2fa419583e105120a6c20e8bfd08921b6c03c8d5e8e6720b40b3866d00ae096419887330956137c3fe90bf028a038c07880eb246e23f4084813d0e4225c42c6898714ba260a3d4c8a50c451cce2298e6c8d4f015c56283ab17b1172614680ff00ee443a2c5c04527060f3a287c2690d4e1aa467a82fd0761015e02b850f0b1626e412c84ab1f8a1fe43fe880520ba42fc89685c90e66484c03b848301aa04542dcc0a313dd162e03e87c10fbe038c2c582591f9620347fb87f90ffa19841b0905d217e1fb44488a5d0b72038c02b850f0f5223f435282a30b9219b490986dd0906417c25b47a980ae452c287405784b223cc45585b900ae1fac44894110ff61f7c2c5807d0f5122ae27488aa91e722ac274866a915722ac33588fd14be162c25285c914fe1cca455c8fd11e6257c3f58a5f04b222442c5849f1155257e4dc88fd04b23cdc39948f380ae16e447e87eb1122096425494110ffa1f8447990e71466412c330858b06da3502455d2170b911e961c68440823b004c08e41bf889606fa154c15105510d0e1a181208ab7001c2ad4655862e1e920fac65503e921c626888aa90a7011c42940ad815a51da2c6c6a513c911560a7887087330e6422a44b9873212e21bec39906f90e0e1cc838286ff0e641bf43d587321632022c3d500890f361e68044879f0f3c022437586ea0112224c44900891136226804487770eec02243bd877a01121b6c36d00890dc61b88044876b0ed402243af875e01121d6c3ad0089160e2c180448af315e4022437386e601121b7c36f00890dde1bb80448aff15fc022457b8af601121dbc3b700890f2e1e580448b03160402243c5878a01121d9c3b300890f0e1e1804487930f2402243b9877201121e3c3c700890f061e08044896712cc0224391872201121c7c38f008912de25b80448d33017c34c495d80ee046a42cca191bae2b7a42ac8551a9105360a683498692065c42c48cf9c5618e44094105899633e416440e1820a038223ac48f27dd006e00d847519d6063474a4475830e11d2037c06f03011e962fe95588e13361ca3e8dc889f3371c6c280cb1a65117e24c848d0dbe1c24370421b88be086a1d8c54909f2434a119c73f1c81021604283b1078225741298e81008243f481d8a490d1a434c26482330f4a21f436288288f4b0104740825312ba0f041d890fd20762924119868d21a613ec46794dd276a079a119c68d0486434c26484f72032294c1388e2f0e72132c27d866b04661e944c8495d868e43f48ef48f391fa0a3414a85b888373c947878f3d1bc252f47dd43d1898e13c420d439f87a201141cf8d0e90c7104ca2148559f520e847cf4853882a40ea407cfb11a9a0e847d147b5874253c23d9c3d110c512862b384a08cc7134456a45f9829e14bc2bb85238a4a181c331417f8a4617e46358d1082bf05fc132815e8b7f16fc25e4703821237a443e45d791e601122a1cf3107423c8a22ec5e10cd902060408f2e889f333c6e583a11ba1110e045844287a71e6c1ab43a3a80e34a21cfcf1f07423c9a1cec4f104224f2422e438187a60112140c9791285094e1cf90fd236d09464b989850742264a104c44f00890266378866c80eb46dc02ac0f506ad002e539800b127e18d43be862905fe0a2430880550732214c4b280990a2a01d4023807d038e166c67385d680eb21544ad82890b36257c0658981027228e41288ee1017e25742a1827d05021ed202ac95b10aa2594457880f102240543bd82090e060e040db895c801729cc31f86370c5624f4499897f0efa14542a2890900aa25bc30887b3074601d41ce8a77034a40745328ee104a6002a53bc1b7038e04bc2e383548f6714544848611090a39c4408812f0ef606ec0db87b3034929ce31d863d127d29c625385fd126d29ae0ef853113e529a6303802294cf18cc3364a658a8a062c9334a4b8e0e19b2515c01922c128a635e802285ff0f4417f8044944318440ff416b83ae05ac38384cc90c70e8402241d9a172218c335419f907a07640cf49f5a1fa0112079c0f3027927ce0ef93c103a927c6167946a93df038c1ab49ed8392108a4f5c07d03b527a6230868693cf19b444244b5947e091a079c4b5028a0c6404a80f293cb0a8c9c3487590ea01124f1d0e31f8d0e361c68044914f54b402245bd9fc201121bcc51d0dfa50f42de41b38e1e3fdc48e416d914e3fdc565411d80fa077c0ed809b02da160c08e87c1063204cc09c84c7149e1f8a0b6c07d03be076c07e882d02721f040d9816d023a04cc8cb91a30b5106ce0ef823f0272076c04d80c900d60034180860d0b4a183c0e584f306f208d452781b307051da600985e10d05002622d84c700121da24f0c2690d8a21f24efc213048d277615581ae8b13188c10985888f4308a416242f985f21e82275c2f909d50a1e17c828686b70be41ad491785f2245a40bc2f9102d174e17c85d28afb0be42be48a585f22292444c2f91111015e17c805687530be41d449cf85f2) (ReplayFast.packedGroup 6 0x1c7c25592910ffa1c9c02782950e460a8c0d98323100a44b48ab80770d4a0424329896912561a9c190849b096e179c73d83630cc206446864321800e300216dc72700ee03f438f829909564a443fe804f052a1c8c15181b30ff615d416d84b70646201489691570d4a04243298969031e24ac051844d071a0c840d5854b07010c8e07e871f053212ac94887fb0aea13443938077052a1c8c02783230006088c52f82a30f9e2472191c04f040212dc07e871f053212ac9488805225a1c9c03b82950e461a9412d892b12d2194a12dc25b007a00ec1ab425b84020e349da807f0882131c2b540fd853212ac3938077064608048f987fd100a1ffc8ab912d105e096c3298d55125603f402b81ff1a1e18442b389a3073246e430b43238e4e317405b85bd122d0a5630082991f8e1ff485f954f0e4d06ce0278a5f123a0d848db81b314aa2262087c0a3015e02ac08f8aee8167004c822404f809e02cc395854709621a5c14c810f00ae0e1432980c1125603f438f84d11f8a1ff485f83230e4602ecaa7904b052a0c5c3d8844d248a1cfc7ca4323853202cc0878057009e151c32980c1125603f438f8fc50ff615d43de87f920ba1344395869709621adc0848323123a516c41e872102860c0c9229149224e17b437288e5144a0d8c226432382120a64059810f00ae013c2a38653018224ac07e871f1f8a1ff439586b70646232c393432388b612cc226838d093602142bf8670821f18443358299009e02cc2a3872b1f8e1fe482e86530be239e48b785ad0dca4ff2059c0b3053102161e68085008902ce059810f16b62a7c7e588050f921fc2094c111031d043e02780b316d237fc3ef89e305120ffa059c29b14861a5c0598807134902ce14d8a430956013c55080b31532043c4fa40b38536290c3008a810212015c550838509563f2c3fc87fd100a41743f0912d21ce198486986e5224e0c0c4d280b30285013e02782990c0220cca0687fd217e04a407c8109242202fa094c29b281a20143e4832b060644b43fe87e10ff241742558143016e4d9419181291062439a419c04f0532503440287c9153e1fc66eb89d8809f1cac34b84b10532134ca83910706061fec3fe88050f7a1f8489688330e460424a2d8143016e013c48e8a5d24420444069404f816e03d41ab80a32a5203d41ab80a30d6e12cc02784730fe21c841b0871f1fd224aa419c4b1220e1ff43f084d31466412c591891d0cc220aa418c661153220ae25993728fe30db423947eb87c21e9207bc38f0935013e80680f710624a341ba804e8cab271c32a442ba43a17c4415883320ba429421547db8c7607fa3ebc63f03fd1f0e07e80568f7f46dc6fe903a8f6b015c2c185c88e6f297c4e947339f961ffc417849f02223fdc40688930dfa1ed425b43a187420e02387c01300ad1a9e1c38a23071914f60b2836f0a79180685982988b7301f4041447b8f861f1485f8761022616e406a429993aa1c3c14b82990e6e01dc275840b88160cac23d914e8b9311341c683cc8943157c3ed85828643015c06980b708ea126c1c384a107190a6614c870f13aa13ac3008aed0b92297c190460189d60a641a9870f13aa01dc14b8011054610c60ff8d0685331c3c4ea8b61053212c421889d50e1e2d8414c8b63272a2a6a218c4eb0d2e400419586610f7e417489386e521a642841c2866a86ab0e3c1e64321894a2d5a12cc38d0889015e19088fd04b212ac3c6805686430c840ae8354872b12dc1c6804486ab042412c83210956015c444945b06aa1f041ab83310146137c40287c9225a10c4300889b1366548431188d50656286406a81110729180603b8297019a0cac05b8a568863015c54e8dd713ad0d5602b80e30fd6038c0ff8355002a0e543358c7f1c561f8c09181d504520d0a1cac019002a0c8441e888903fe015c12c86a5054610c44d98a0d2a4203043758fcb140a1fe43fe80c7072a417485f929f1fc617b482f8475096e1a1a218c077052e250c638811b0fc624421aac0e328b60c8441e888903fe015c03f83550f36188c218868505461fc4190825913662834a9080c10dd63f2c7fb8a050ff21ff41b080c507d241748ab87ed23424a7c4fd84af0bda0e34784443180ae19ac894916514310d560848151024a163444d93e517990c8619087c104b212ac1aa8bd925221ff485f843111fa553c50d443184b212ac94887fd217e1fe482e84d100ae10c45b386eb06123f8c7248a1a88630c8412c84ab0eca0d5c05b80a315a90d561908259281a1ff43f090bf06aa23f421886a7153a0c7410684e906ae07441238adf0c0226ca353c6e700ae0b3c1848a7b136510c61aa88fd04b2015ca0688050f920eac1878dd72a0e0cac34a82891caa275a1aac259216e015a190c05701c60c845708e0114350c8607880eb0862096439984ab01c6015c07a83210662137c3fe90bf246e23f4091835511221d9405b872110b22f7c56987d7066d0d5612c80570662137c40287c90cda0b3c4f886a707560d5456983fb1fed224602b87eb953a38044eb443181ea1ccc09180e304b212ac02b814f02a625c44c381dd0b5a21644f88912864303d407580f10e66048c071866d04b2015c3f58321281a23f43fc87e520ba224445580b70272236c452885917be10c4569485980ae096419088fd09d2503440287c914ba)) (q (ReplayFast.packedGroup 6 0x265c18389e285c7050c47b828581ea04fc091814306460b8c10f822d04520c8410282db00d2121c2488c95050a1b7440b432183aa07741ae94430c624ed419042e381ea0c8c09f812302860b8c1a282c5009e1aec162804f09ca17a431e835d046a46dc11f93b50db60d4440b84db276e0e021a8cf65055e3ba21a2c2e3028604fc19183450c22048c1028021036e4b0c028806906a217a4315863d029a0d641d983791ad2362c6c781ef00010ece0a68ea71d1e3aa47428ced115e095c2ff4379a5961de480a83791f663edc2dd8ed086f349cc76781ef25b50d666c38e9f1f3a49cc7cd43519f323eac7a58d491d9a3a9429082570f123b847d6853f0cad0b8e0a1813f06460d1407a8123024a0d4416382c50de60814010806900d63c7417181df2886179479685e90c5e187c3a4838085c73bfc0b28235047e07041a682e3080217a42bc88f50db602fc40b929c86a3013c1a884e506ab3c741568efe86a3013c04d87e31e3a3bfc1568966868b00740a1433d8c163eb2191c45303fe3cb2190c2a709790b6e04d892d0fc50a9e2f48854854314bc38542998d8a090a0e6c9e9004903de1f0839907c6131c2d48a35026e19ac0e686bd01ee1442135c20903fd097e31384390731073625b81c3841219aa0d5c1bb038e0cf2049c0152a650236049835880f701ec04641998bce114c25b838d0d0d064e1c78044831b00b47058dfb0b8e35620c3c6b10c86015a0a3c453000904662468497079900aea2d8816800b38840ff8e21038639b401581930332184431a818d0c5239a49058e65033237cc0158e610072051c70a8e03236a00143bc8a60805706640a3802b0232061c0d1c1d70832075208cc02b028e066408c81d7030f1f6c7364119805604643188e20823300ac7408cdd028e06646f98e151c42073c6b080cb1b2e1b8c70189ad1cd2152c0d5402b9c4206640a3818703ba14cc01582a724920462015c199028e00ac19e866d1cd9061e0158147033239b40c3833d0cd906561c8856b0089061e01581cf1cce015c73286131cd239b44698047030e40ec25993310cda0e340424187833237cc28d859b0ace158c0c38047039e399c03e808306fe14dc2318e6b0dfa0a843cf4187828e06646f98e1503ba3584299818707de068a0c3c083008201e466e402b828e0664015890d1cd900ae0a381990c22399470a8047039e399c2ca802b030e54cc02f80631b2e380c8da8672830f18440cc81cf1cce00ac7328df3186e0f040c381cd236a06540be902304d638ea0e6c1991be639b43148e69090a20443bd9440830f06646f98e650a36051c70a805f00c6365c70191b52a8100ae0a38e150b2a06646f98e650b3633740158197011a061c1f78e6b108205120e1c63b1cd9066671081c70631064e7328cdd0f6639820a3c1470631063673380571ac237cc018859b0c5239a42c981871cd608ec1f7879d108204620c3c5210dfa4c240b4414783763882017c6f1004500b60168187005e08d40a38189a832013a0a3c147005e00b40c3821d148d00be016802f1bf6063470d402d99ae080401683c91c41051e0a38cd7005e37ec0c68e1b028e00b40c481b11b2638842b68e271ab2070471285931c561b4c31c83d50776387c3cc86f90d05062666b8187830e06246f54187805e37ea0a3c25f005a38ac0a386d3039a38820a3ce1b005e37ec0c38dea81b315aca99402f805a00bc7108c3528760cba017c02d0aa237ac0178e1b03264bec66b402f986a00b42a8931f25f606047108351119e1b5a016c1471c4600b45e68dfb031637ac11b8e2904be382c0cc8d991ab208d410e808f1baa386452380d9005e4c743d187550e8a02a407483ef08c60d1c4a24199831637ac12f8e0b046e38a428b89531c4a165437e821d1c32291c328837905ae1594337402d986a051c0cc81c304ca03f412f881300c64b94016922f063100b60ef802d0529097e0d88318838706644a9814725f24c0c98088131b26389c6cc81b1046e38942388a471c52164c1bc4199828e097c10e92f91025051e0e18e231c3606640a38cd68387388c0e18e1a828f051ca564295868a045e322805681fb163c073c2c5009d03962c18056817315ec1aa404f81ca015c14c804f052a02e403b80bf0d4a01e425b80fd0546039c34286df134a157c187842a81cf0a6405c8077009e1cdc14a80bf0546039408486a500f2276c02b84b70cda279c37087331ede32541d9849a81cb0a64255804f052a02e403b80bf00f212dc07e83530b06276c88388050e6e38bc3e48661134a20341878a5a81730a6425580fd05b6013c190805706a6276c88387fd217e1fe482e86e7017227443e080e301c902e616d804f0642015c1a989db0dce0a6425580fd220e1ff485f87f920ba02e4072c115134a0c3c7f140b985b6013c14c832100ae03f41a989db0e6e039407384ab220e201489687f920ba220c44089a5061e034c05e95070c9a045c05c869b0d3a17dc3a14321853212ac16d80fd1f8e1fe43fe880520ba42fc89680d501462694a5483890906276c815811485b70a6407e81b389560a5c7e389e30ffa201418190bf225a39244b580f9213503f607e871f05321c9c190891d009e06cc10084b7052a1c8c19183c91c5e198440680e300ee0b6c1ab432194be013a16dc0a3031d06ce16d829901fa) (q (ReplayFast.packedGroup 6 0x1e6c45081710159006e00d88850012006c19080b1026a158407380ad00d63bfc78e82ad0133069c027406b8012006c19080b1026a158404c80e7015a124c45081a7037a013c035919707320ef438482ad1b6e35ec0658d1c81cf0c8424985d9009600f4a028885023a007600e80e6823b1f8c0de9197058d02660048321016204d42b0810701321e6c00791d720ea18dc104953328090266004848d064202c409a8561020e126424b84930096004c343806b114202b410488032a6650140db863d00a71c0c121401b8012126424b8493091a006c0a0812300a6049404c804b0d0e0f94450811d01661f6410480f50705047622e8009091a126400d81410246014c04c8493092e04940258687114202b42d381df00d614ec1cc83bb047e08d426b866a8133006c0a081230012124c04c88a123ae41d43838a668133006c0a08053024a048c00485d90092077c009845c80a7006c0a0812300a607fa035c0090932125c249848d0846411402588a1058e1a1c3f1814f03b9014e0048499092e124c246863f0c6a02cc21188a1058e012c3f18687029e243200dc009026a02c40a980fc8013050ca85801b01ea04fc091814301e203ac00480530c7e18a431a863b0132054c2ad82050e4201a4035811d06b208b4106821f029602fc0df81490089094631d86df004506fe10680bf042a121c3a482db069a14f40a4c14900f2447c5388d3482930c3418b84a6823b050c09f812301ea006c0048053013208142ad811d058e00bc264814903721b2c36a824282931af414c411d8012014c0a1813f024603d400d809901e2081403580690ab6026c0a9863b0c6a18fc02787e3297616a4243849109ea107c022810b249209442df82ad197e33cc62040998c7618d431f80f1121a02640a78229047e013c04e91b70a7602cc51e841f07ca0e0c1e9806b008a12dc011409d897a16fc17f82af055a340476e4053828604fc004801b01ea048c0928053023a24340ed8099045208d411f86330c5a0e143a581490bd6008c3cd809d200a207a0a4c04f070a09f447a80bf0bea004c18891b70b7d047602980f1028603ac09f81250e42002400d812301360814034811d0c3a18b42ea80130b3e4ef4216823c823b077c11a823f2346434c3f184870922008c36f863918ed014e0788143027e0494004801b01ea048c02985a721aa081401786f300d201ac08e814903be08d411f81650bf246dc26b83d70c0e12dc2ae825f073d052630e862d0cca230a029c1db013218cc316804f0e9602cca2184bd0b7e0abc4604009803604fc0918143001207fc0298a4b03b5014e264809b00a500260ff800882071a14335400981d603c400d813f0246050c09287210012040c0a481d501364ef463b845d047905263a5822923460704027890f1db1040e0ef823f21a619b2004c0eb028603c409f81250e42006c09184530206076c0ef809b234600243f1410388ba114a06fc6d30daa0e7c2f3838081331e8448640878b0611341ca405381321f8a028c8550979008601087e309c9008602787e3003b0c8c737401b81e204fc09182850692014c00e801b0f4e0cf200dc01d00a60d240a1813f024603d4142834501d60b8c027801b06421c8438b8021073201a4a9183bb06de3e740a48fb71a9e3b447d98103036e14542a28f4f1d56095c770401b81360fbc8cb8421058e0f8406f822901920e6401080692a46087c755801b122a3e9200ec0530692050c09f8123064203d414282e3009e0d1404d81bf003a0324010805100d2021c10482a1149e077c385862b1de10a861048407070605943ec852d0c563ecc6618f9d1d563b44480916b04ae3d3a043c1a90642108c20f9045146a468c18f821f038a13cc2968791102e3dba029c349028604fc09180f5050a0b8c027834503520c8407185ed029206dc02984230f4e0d8400e802102da190429681c480a704fc09180f5050a050c171804f069217b40a4834506f2014c15081fe80a7050c09f812301ea0a141a2832105c6013c1a4837909ee13cc0d4805301be0b0c38b831f045a087c29e87910d5612e40dc88171929014e0a1813f024603d4142834506420b8c027834906f217b40a481b70136038c163919706c20dbc1d1844b00a64ed40a680871c190e8e071892102d90de6171804f0bda0524071837902060b1c8cb836107061124104816c82070b8c02781a90642037c161871700420c7c10a822d043e01a41a68103085a07fc40b84cd0412101c1d14379836e1c2c0ff414983be061c114852f058e41140a491968693050c19080f5068a026c0de83491e3a3cb41bc81ef1d7217ac3cd4379837a070474688631e4a23b407582050ef20084034901519fa345c9758eb886930a140a183450642004c0de809b1242182c79d4345850a050c09f812305c6013c1a282c485c70aac171896706920d1427242e385560b8c1bc8eef05620d147a4437999520d2604d87e285c70aac1a4809b06b20b8c3f143598136037c38b821f00d223643f14349855a0abc76f8345845207540ee801303fd0c860aa8153143e013c272832106470abc1568ede864305540a98a1f009e39bc27242e399120ab4654428585c6050c14280c5018e04fc09193b507a604fc0918151029e049450f81dd03fe013c31b8a2f064218c41a44321943e013c44b888710ee) (ReplayFast.packedGroup 6 0x12b495d80a9028601c4514827b2902061a054c1c7036204e417581d104fa23d40278817017e28c42fa80a906223b8a047c31d01dd007e026853b003e142c059804f09e220b452f83830f8208d411f801b026e0ea436f83af0935007e03e80b3009e02c407e81c9036e0d5c29d804d09e2053c11a823f045203d41c1811d208a107c450831907c60f4c1c8801f026e04e4038831b008a122c32f843f02f6205c06e895113361dac04782b11af1047629d804d01ea0e0c13540fd80fa02c4026853b06321f7c3e08383001204e4a0281c311f102c63e08201077a013403f806109e20f042b5801507860db498580b3009e14ec0a78235047e08a40589045083e434c1f18a69073a0be440b80fd279e3d12058c1c9016103f6306876f052902ce08e80fd016613c403e82e90632468c2668407027223e208ec0b3023903f605980fd023b06dc165822905d103f610083bd009a01fc02f87eb09e20f041e1819501fa02cc278840d0c160a5207ec0130c8a154c32b89ea816703f408e807d0165047607e86f10cda01f482281c91e5903f607e86f1082a08241de866d05d20c640048139020b07fca0240fd809a14ec3ef8382818722dc68940a9833a03f2047c19d01ba023c05480c301fb0b1402782b1055e3d02061c0cb027e047471681391b6502a604780dd015205440a440a992ea067416289410576013a047c5ad033a028c0ee808f01ba00a406194e50f2e1d5405483ef020a03f45134105811e037401480c329ca1e5c3aa80a90f2a05e40ce85ad0146076c16b85b70dfa015c7bb863f1ed9030e06e810501860abc37e8140818704142d6819d0146076c04780dd126204943a89039261a052c4a08151146e030c1ee41518272253a0a5c0cb128e07840f48955259a25f2092c029015225442db80f8820b16b40ce80a303ba023c06e80290b2a0d940928963131e14740a581050151052e2d6819d0146076c3ab882514423f520a4c0cb128d049615780dd024a05067b1813f819636fc09c8e42824b023c157859506ca16b40ce80a303ba037428e81250b860fbc07e80dd1ec238e409c80cb1b7504961578595011e0d9406581251b763d8409c8e38824b023c01488230eaa02a41f785ad033a028c07e81dc823b1bf415882d70e765392082c3ef01fb46dc1148bb881f318fc02b40e7a686013a06ecd291a0e10c431f8d22813b164c11d40758a3a1bf43a08fd480c70e7c0a884f10a76018c6cc807d052a46dc2ab80f5177219fc2d0843e80c714ec02688f900c64b3403a850b0fbe12e406e406380c6076c29a88f9013a01341ab80f50706064c3ee409d80c623e418c8357045204e4162809d009d037614a84bd096e46dc058c0130bc21a0c7964063816223e403192e525ee070414a40b1a59a1b1c37182948143196482b40098036013c00f81530012126424b8493091a03c40584099932a18ac392406b803e002408382048037007c0048107040a0aac035801f02a6158406e801b03be08a404c401b8012124c24b81070036007c0a98561055603740ff81530142501407e862b01f1037600d8009092e124c7f8806b003e054c2b08499091a037407e863f01cd03f62d4844081f33f9c3f140e78012123424984970932006c00f81530ac201ac7f881ff01bb054c0ef80490d0e265439290070c4e07d4335826d046a1b7a035c01f02a6158400d8009020e125c2cf94bb037a01ac05094050c3a18cc22240a1807a54cc226899480d7002400f81530ac201aa04cc355024101ae2cf94bb0212037424c84970926123453781bd02e201ac336809880d71c1c04c401f80d603c400e801b00124ac42ec814f060224340ff401d8036002408383210ac24ac43cd401b8012041c0848499092e014c00f80e701fa028448681dd06421884318817d0aba179400d850d009d006e02980e701fa02840ee890d003e0e1431880090926205400d8107092e1234155801d118a03d4078871300fe0472050c0f9028203f4073801f00a6006c0048499092e124c246814f00920284082804f0452007431a8499091a08fc11a887904a1007600e84e481f3039c07c800881fb07fc00f40e780a601ae091856102aa03f200fc009020e01ac0918561003e0502035c0530036002408381d5009201ac22980e701f304d418c40e781ce0752035c05303aa076c0248009020e0c6409a822900d618cc073c07f11f101ae00e812080a700240838c2d02a6158400d8cf90012041c08480dd0932125c24980f9091a13340b8806b0132039c9558709036e06f40be80530e160494466813f052602fc18b89aa827f054c071828907a6069c10d4125809603d49c14053892e123408e884100a50476153838081cf054c229893f1f3236247a58dcf055a032c0278d49007a02c60d386868133054c09094051dfe3c7401e82ad01321a1a056c5e90c720e02035c009020e4aac056806b0012006c0a98561092e123405885e90c6618e41c0875903bd02c60a985610012041c45483d3034e0bc402740ad80d6002400d81530ac2041c22988a92556343a035c1ff0012041c00d81530ac2124c67c84cd036e0374084817101f2038c31d863f0c5201ac121828901e20f4c03f81a7043613e2035c0090932125c084810702fa15742d3815303ea1494017401b8012041c08480dd0926006c0aa80b1026a))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc51e80791a0e05c413a800107de0a5c1488029138505c605f828d126e19542534167801204e4100940481033bcc39a8d048053020406186fd0cee00a42a18daf08863cca0afc9c511321cc20adc8bb009d053e00980988293007c4f6413f8352013a085c4c7083903be36987688133026421140c98026191a05cc6070a9a161a058c4b70171026600f81de812b01f42e782f481071bac20540198af2015a005d059009d000600c8083075a0ee4000845b06e60dd487c937314be19fc02a800b0442022443e82670042093c3eb8320804302ac22d810b01de1aa433c8021009d002e000808307720ef41d6809906ea0db402a93730cfe297c07a90f906e6116c00c83bb003e22fc0b3883b0156028c34385d901621a5409f945b041a09c40778277009e032404a8143030e114c05b800b01a217d43ad905d242504fe41d80ab27aa205c06486050c4601c4063813908a619e430880230a7e3a5c7b889191bc503263f181d703fe18fc4988f751d863ba40f285f4812b113434183210e42079a035c6110cd9000600c809901060eec1d683bd0772007c04a86110412113406484f309ea13ec289853706ee0004035813f035e18ac31f8148827f091c12186110c1e04fc0a4cea7127a4ee47d88d4b203a3eca09fc0090c7e27840eb81df034e048c61c868680d701ac308815b0efe05e409f893d27723ec46a582d7203a0aac7d9862b035d04fe31f81d7035e33e416188de80d73a9c621863f03ae077c0d782c308690006041809501920ddc29b851309ea13cc308801901320eec1d683bd003e00040a481df06ba18ac31f94bb0fba01ac15e8009049215f4356857310221dec0ad8ea9034a1cf409f406b8c22091c03581391bee359473985bb1c11052600f8083077a0eb404c8019012a032429b83770002113405180b704120d84068875d0ec21ef43ff8327140627e43ea8a0a800313ec27980010156176410c81e702460524123414b83ae0af40d741498d9201c43d4400189e618440ef862b0c7e049452680010302057c2f54001829235a46c78d5303e200020a4c5bb24e63b42064c083089a0824308801901320eec1de801f10a640ec0ef800d001e009c315863f019205040928a610f061fcc27681490a3615bc2a08fb6829314542b784850a7e06047684095803e02540a58452812b006400f809510a607fc0ef413f9d4e3aa439f8eaa824b367467680cb1acd025646980830776006404a81ff030d047613182690012296204ac083089200641d6801f012a14dc08e866d03fe1f9a08ec8d31e110256924885306ad01b656b830b1641006600c8413275241241ab40478b32531a00cc0830032113420985330772011a033cedb1e6a345c7468eb91e7622f4602404788b643e441c40198826020c1de84530c6e18cc023886308b6020c1de841308a618dc319804710c6187c1dd83ad0772007c036801910de0c6409c81708033007c04183b9077a0eb41dd85330826114c31b861f0c66011c431806d0b96025406484350032019c0dc88a30cb2179435480fd90fa205c787406da80a38ac07e8123003207f432e85e500da156430440fda80a02aca028e2b024628047159405024607f432e80fd0d0e20ec52f887d04ce0c8207ec1230b960e1424c8a5f0dee16242818a1f107609a43a74047801a003c02380c92809026604183bb077a007c07e808307760eb41de83b9003e026400f8083077a0eec0bf83ad0772022463c8c3f032e300207eccf10fae053204cc1ff0c7e0cd40448cbd09de3032044c1f927a9020e00f814f011217a404c80fd01060474023812509f6175429b81d701ea42ac12389df091a0af43908142823b007c0ef90ad0a661c6a07ec01f01fa0df42ea81de810702640a7801f0106049427a85d5035d020e04c8089029e007c0ef835d0a66172c3198083008252eca0240998112053c31b817d023a04fc04c411d803e03f408e81dc813305f40a7863f02920c843158637011217a400f845b013207740ca8083001e1f8a0cac4f506f652ec3924099829e18fc0a48321011217a400f804701ea0924aae85d3013105f60a7863f02920c8404485e9003e05f402380fd024a14dc9bb812313be0266390809882fb05240b8c009215905260a7863f0c6e02242f4801f02e2131c21b843307d205243f181dd008e03f4092820109e613ec29b815f043217640918071049255742e98622829302240a4814f011218fc0b884cb03da03f409282cb0a6e03d452f857d134105c600f814901fa0494468853713324f6415f80f5048d05261ab804b01ea0dfa044c14f003e01f4209840708761c2c315863f02e201f418c8139040201f400f81dd07de05240a082c10fc6022403c817b999633b46a685911a9d05c603e815180120d5a0a7c01f0bce052e0ff843a8293309460680cb185505066c58dd10196352a09fc7870a6e0d5c092c0470b7104761bf837d001e4ba207ec04700fa0dfa077c6a5004502ce02b866d0c161ac2050c49b099a0b0405040a9889a015a00fc01f044e013600f91b70a76013404184b326e619fc12984f1029e227402a8d99038e188c055810707221a1c05480b10046061c3239448816316842a9843e8153007c8db853b009a020c25984f1029e4dcc44e80550c460e440558687020e071c6cc80f5028a19fc1158a3f04a6) (ReplayFast.packedGroup 6 0x1040e640ef800e134c268876c819300fc98540b980e6021a04ec0b703f102664c483fb129902563fd87bd0ff21f943e68cd10bda0e1c08b83cd0b5a0d84438407d896e1ed202bc54927f9012e100807f07220f32003c07d000e06ac3878057084605240ee81530096065c2d280950f8624141b64095800e01f40d5870f08460dc41b780570292077402585a5032e054c3e1841f038a131c0e580b8809706ac387807d000e015c0a481dd02a6108c04c814f02ae02543e0841f0096131c109809d06de29a405c8023096e064c1a7409d8356080403c870f00fa001c1f788b1199235146a18031013902e610083c11051026606480b9000e01f45108098819302e4003807d012a0c740db805703ba14b40da8153035a071205cc70f019203bc2948a2100fa02e40d6817d280902e603e8301000e025483a83570216068ca02820107960edc01e80b90d0d06de03e92d7019104fe14b807701b9032609f8a210191068e03e817d800e00140b8c16706ad04fe09f80071e5904fe064814f00d503260648171000e04cc09f807d03ba084c20f4171800e01f402b40c983561f0c064413f800e367c0a440f7849e090c39c814b0e422652064c1ab000e03dc064883b19ea08843c3870f24d5032607b81ab02fa07940db80c9000e0c72064c14f000e007c02b80c90346103c09f826302e2008a0dbc1b5036e0db600f8007012a08040e241b78266001c0db41e5800e14a429681b780fa108a0bec54b000e025430740f7835605f40d5835501ca00640a780f703a207b441d8ff519e903de0d5835501ca00640a780070442008c1ba813306ee141407b81b70376108c1b69289038903de0d58355003203dc0f2437785ce16aa1bac007019105f600c8007030605f432b860f03ae0f442d041ab9442053c003806b1e59059e09c8008829f1784003814f0356107c43c868507c60f940a481dd0df20fbc1ba816706ae08e40ae881712a20b5c3dd882509ce3daa1bac0070bc2053c0d5841f10f21a140408450829f001c2f0807d0131001e03e800680af053c02b40c98192015a05cc6110171023e3089258809f023c02743738942015a0ccc61103310d9630885e6815b02b402b40df8c22037a043c08700ad0d763088452828f18440a3416d8c2205b21acce55009d00be017804e86ab15fc02b43538b92015a1a7c523009d0d363088a6a83b3076402742ab85564ef21a4c61113e50a3e308828e838b071402b434588ae015a19ec2ab0be90c7e18f804e86730aac3f143359192013a197c2ab09d50bb6176804e864f1844284423d847a013a143c2ab050d06460c88056858f0b1c027432585562312191c4ff009d0386070804e863b242c02b431b8afa013a188c61111110c2e027871100ad0bfe3dc805685f3223c02742f5870a015a175c605009d0ba6520804e85b30b64027427984f2013a173c34d009d0b8e33a804e85ab21b402742cb85aa013a164ce59009d0b16308832e85870aac82b42c18556355a15fc8d7009d0af651a804e8577184456542b58d7e013a156c33900ad0a9e30888d28543184472f4299855652ea149c61110710a2e2f28056850b18444e5427d9cfe013a13dc2ab148909de308951884eb13a4027427386a6015a136c2e7009d09ae80c804e84d352ac02742638b0a013a12fd17d00ad095e50f804e84a34f8c02b423b8c224efa110ca13009d086e856804e842b50040274213855616a2106c611269508263088272840b18449d341ffa566015a0aec15d009d07e63b2804e83eb184420841ed87ae013a0f2c501009d0786155860c83ab1bd402741d18de6013a0e1c6f1009d06fe2e58056837318f402b41b58c76015a0d7c63900ad06a631b8056834f18d402b41a58c66015a0cec62b00ad065e3148056832b189c02b41838c4a015a0c0c62100ad05fe30e805682fb186c02b417b8c06015a0b8c57700ad059e15581b482af190402b41418baa015a099c63100ad04963178056820b0b2402741038596013a07bc215009d02ee15e804e81670afc02740a1841a013a040c6110cd501ee15580ba80a7084c0274029863a013a009c015001e54ca003c31900021f0404080a1002608243368029000e31fa014c013041200a402980810f82002409b813901660f1c1da8001014219b424d807b03b6177c2e78849046a181c32c8f0f05160c7440b40b38412041400080a1041219b2040c0530101028611f87ec80a71f040148013089208240008319001204dc09c80a1026616a415e8053036e02cc3f680f7069d02ce33680b307925012029c0530026082400083ef020619b47508d671b3a3aa428f83248143178420481bd0141040e00982090002040a029c0130412000402981038fda040c1a74053824a1f040098449041220b40298137027207fc0ab81df081202865339405078e0ed463f80a0824b055c040c41700f7004c1354029802608240ff830080270804416800100260e641f084210bc2299c3e0800902720004009839907c210841f79405039206f409280791996341469f8033056a149c9518752802700041f7861100261f0418c80290c5618fc31e820100123bc440781390b2605042278c49103640e40c18081036e049403d817b0116332a014c44b0002004c3e09197063204cc0ed85a902ce189c31c81df001204e418e8201046a)) (q (ReplayFast.packedGroup 6 0x924330802d05360a5c50a89fd025200ba016c02100260bd40eb82ff02460924346867d005a0b9c0558c71067100b617f8123049202ac17a81d7049e20f4139802d0c4601fc230945b05d6205c0f080dd00f200640c383450e0a02a404b402d800e13f441e82f5049e0bfc05585d904820ffc16f81d704e6005c1cb89dd0616057405d814316a61c8416d8487102e02b46474021802609cc17a86f921ee00840c481d90632038c330822d233608fc15a81bb005a254c16b87b7203600bc14d8e3f288237b2017c01304e6283c4068a1480430134010802f0026017417a804f047208d43f3404fa1c2004a026c021009a013c05980790402335a059c02d002609cc17a86f9000a02a40ca81af01660a6c50384bb136902ce71f82331c79013e009802d04e6459450a404d804200be07c80048043004c17a8715054a0c640a2822d1c6638ac15881bb1c2d004e00980550172008405780ab009a297c43e804f059e008c22d8339058200bc03b8d051a720ac412e8d1c809f116c34c8201145601fc03281e70966099a026c04d0026015405c80210156297c01180b308b620ec120804f28b6188c19c802f052e04fc1a8820100ca12cc138402f8172008416782c10026297c50e829b005d013e0098055004202bc52f80230166118c40b827b1bc63a5c00b80d7006a01fc074813f02b1013600380210026297c01180550166071c5dc81b104560d0a010c01314be02cc010804f025e060c181804d02e254c49b041838026297c01180b30042090405088171bc63a5c01a818905d60154055812f060604e44048dc11dd205c4039831329b63c3c0e78f7282e3004c52f8817027e00bc0adc857017d04be003801301660154055802110760bac41e845b03ce2d4c390813f047a02fc3728cda8043001c1758055107a297c51f887d063604240ad802905920ba412387170bd61a4401040b982e2001c05980b912ee004c0c18a3f12f600d402a80771212048434c920b2762073c4748933025e536c3be417183060a240b88193142e290c4db4193865a1f1c852940d272a26c20b8c01314be05c20c1c0130172297c498829b052e05c64da8a1d18ca285205cc01314be008a059c0f5002500be4f18a168027001c0b884ab0662137c40287c9002600bc4ff8dd7159100be0b88013036628440b881b3002600bc50e800702e206cc00980b30d4a12ac19884df0ffa455c13a830924de11fc25789b7096e030450480a904b6021a059c171017202ca0b8c013142e004c05c802f15ba0c3c14b807708161bac19140b9802605c40c18bef094a2b74003830d17aa03fc146812d17ca507c05c910e8307001c00980ff09560cc426f87fd217e392405a8a1082e3001c009802f17f61d1c19884df100a1f243b98ae2813312dc36c401390ae004c05f8077052e06cc6fa86e70815004e04c82cf005e004c13a8a1515b60a5c03b86e7061e102a009c099059e09d4003940d100a1f2404c82cf005e04146eb89fd113e1b9c1879501063e05bc0098a06820b06cc4da4099805e0264082940d100a1f24a958def1369041650a8adb0dce0c3c53d4099820a0264a0688050f9254ac00384a50546503440287c90ffa455c3528359097e0eac18486611356541c23f84af096e039436f4099800e0a8c35287cb01320a5c09f8931128608040da84b706b21b7c1978df08133001c3e582a30d4a516c44b8099136205c407c81970986280c1ac8e370cc21eb439088e482e3001c4d889f9112e0a8c352945b054a0d64374832f1c6e21743b892990cc202dc50185ed0f5a0644472409982420a8c0b88099015e001c4d889530502130c091894b14061efc0bac20100f90266003877d13f2077c113809882e306943a5410585461a941ac8105281a20140d987c929f626ba082c2a30d4a0d64374830914f6282a017d165005d02ce0d980be80db001c1988774805f02cc42790a5108a4174036940d1fae0c0c12b8df50d5a00ba036c0b310a21f2414d832b0166213c85286ad0606095c036802f863e05bc009802e80db01b47e58df4816702cc0b786ad10fa04120b7c171001504160b780b305361ab44e78171020a001c787817500e60c4c7b781b3000206a49c48e0e82e305c40fc4175827e34a403c8f6f1e1e00040dc81a9033a4e247b88f7318663dd20b7c6ad0045041605f816f135e28cc4db40b385361ab40c1802f004602cc0038cf9063e133443e8c948167001c18f8105004602cc091813910fa24c464a82df1dd237040fe833f086a3dcc7ba93b303d63ddc9c286fd15ad02ce43e8e44805f1ab414d802f0326068c09182eb107a07440ea80ab0c461764059922f11fe05d40d882470d260934295818681671ab40e886e502b621f416680b30286017c09f8cdb017d056e014815a834700bc722800b10f9060e35681830026064e63082e910f9004e01781d10026048c41e82eb0e4207e40c980b310fa0b320c9c0ab03cd060e110831f05361ab4011801302460bac41e8721032602a44728f2d038e06ec0c1930310fa3ba47b88ec31b823a5c0f18e5c83271ab403c831f0536080443e80dc8027001405493dd002600ec10c80c72a6505f62478c0d19620e8465e415781561a1c230862282a7262c0d286fd1a7905360a680f905ed053e07284bc82930024087835682170e3425b808700fa) (q (ReplayFast.packedGroup 6 0x58c0b48ea480c324fc14c8d1e807f001c22a838d04be031c0628013004605fc043810b00fa141c01f86c5236e03da026c4ab0022004c07784df100a44b43fc905d00c224e47968023096e039449b80770056013406981f30e310186008801301de222c23c85ed00c2008c79640618956004400980ef09be1fec3de866707b61ff485f9031096e039414a80950b5a06fc0a086ff10e2100c26b836101960a249aa811308ca17ea00bc011002603bc00b81810352069c179805f1f5a29440d381a9030200447d68133002603bc25580611272485c0318929005207e47cc92c303d23bda030c1a7035232dc49f84ab09be201489680111116472425381bd00ee479477b80d30b8a0adc04e40178956004400980ef09be1fe400b80a900be0184032ca510f1622e2030c011002603bc054805f015206e407c84ab0022004c07784df100a44b40308939242e24a403181f9016e034c03b893680c712ac008801301de137c3fc905d2426235434a8099134d018607c84ab0022004c07784df100a44b444584a7000201dc8f280d301aa23ec2e280b701460ed41e3810911ba126c0a186952059017e0038011137e222c3244017802e017c3d280b70956004400980ef09be2014896846f01a601dc396405f800e004c008846f0eda294423c88b8802f12ac008801301de137c402912d0046065c0da84b705e6005c181800908aa043c02f807301a602dc0a195390082046202fc4bd008a007c24b839103ba30b40a140178022004c01184b7036a12ac07784df0ff2417400b804d802212ac00980ef133a00ae008801301de1a5424186df05124d1a00bc01114e21934396401385ea09cc13590d30e2a21e437280130056018402f819700c60024181806505e6020c026801680cb03d4031401780c6038c17a90d30dca21e4135827300da0a2467a883d01d6005a031c2f504d6434c009802b00c2017c1ab81c7048d00be0038011005d017e00386ef0dda0bd412789dd04a60194031807500f6017c00cc355003210fa02fc119097a00fc03f805f028501d63a6807480c73844064806280eb4f241e6810906aa0582032c2f50dde277412786ed0dca09cc43e85d325ae0594311843f055a21ec354806500ea020e00380110105018617a90d30dde1bb438a826b04e603e40d78195049e2774030887d0ba64b5c0b28623087e21ec354809680c30bd486986ef04d61c5407c802b015206540d7800100261bb43728879048a018403d800880c3001c3a682f5049e09cc008883d28b60ffc17e843f0d52025c9858381276e0c0c030807700ea2712030c27300c20372015c00705ea434c37786ed0dca132443c871504d609cc03c8201015a03e42f4824f13ba02cc06e804f107a0ffc01580168167001c139887d147e4b5c3948165097214e2056c20100f2004400982f521a61bbc38a826b0df2350c4ad822311620bc412189dd0a4201ec13281b5029a48f204bc007022e15741c783930bd1020e2f189a90ee2247a03acfc70ff24174875801480cb0c0c1af4015802201d416e401385ea434c372887904d6004c032801480eb03044d34065800e0a240aa8273107a083c1ff804d00c3005c027c011138a0a742d84017800e1d1c19884df0ffa455c3fc905d0022005c14e8903137a0b741438a630e3a269c2f687210d4e111a00bc0170e5d0136003801100ee00be39789c50662005a00ac00705ea09ac1398011002a01dc39789c51382134400bc8d5094d005600b80dd05ea434c264826b005e0d5c114803d03ba01fc00a8338805f005c06e82010026055417a90d30992004405780ab0e522d4c03f8065004209240a181b104e20f1c7b68f6b1dca01d44a840218246086200bc2f50e2a087c1ab80ab002e08743f380f90005005e10f83570026098412e814302aa516c02c401385ea434c376826b2a7a20f4003801704e600442e9807f102e0ffc06e80770e5e1cc44e289c1017e13544054011802609cc008887d02ba0c240088289009a02dc010801302ce0d5c051804f04e621f40ae832b0f8a1d84066807913ea00ba027c0770ec501360098273002221f4084815d0512050c12e804d005e01dc041404d800e03d434784b48023001c009883d04e60ffc3a3801105360a5c40b889f141e28544fe89b5012e0574a2d84d51f960c5439087f90ffa49bc82e915708fe4a7c25785ed005b02a412c4011907a00b403f80610022017c52b4011800e00b4039801304e60ffc3a3910f01fe0044017815d017d00b6003802d00260ffc41e8273027e037403c802f03b20c2c34680f9036a40ec25e402f802609cc184832b0f8e42948b28a0f1f962852016c013004220f417a802d005e048c0b38009045208fc09b871510f201343a6850f05060944985813f012e0a6c027409784e628544da80c1140d013e06e8d6d0196368a026c01305ea00b4017823f04d6002418180e304e6205c4ae800700260ffc13980bf009a283c05a8a14809b0c1441b886726d500be003801307fe00b40108357036200bc12982f50df2250c7858f051da6147c2ca8fd51036208481c817905ae0abc1588f031df604e403d826f1b461fdc757402f800e004c1ab80a304e61d1c14d8297102e283c50a89fd02ba3f2c08283150ff24174331818f253e04440f58dda805b001c00983ff004209cc17f80a30246) (ReplayFast.packedGroup 6 0x4c49786e700c2516c02c85e301060c540fc4061800e004448f80411351013e00380111352013c0ae80418082178a02fc225077d013e0038011135209cc2d886970e02178a020c12d077d007e02a89068027000c009868b000e00444d480030cc2241c00989c500ee0dcc344892f107a40ec0208c0d1a7e007c1b185a10bae0e3c2924041800e20f400889a90006198400989c500ee0dcc33d868904e624bc1ad80dd05220efca2d80410bae013c247838f0722133421f83eb0049010603b8363008234ea027c2730bae053c1c7839101f206940f686230586076a00fc007002226a400989c500ee34fc6a78363010e247c2fe85e28027004400f8013077e000c33080110b622004422905d10b641cc2f140138026004400f885b0b6212c400186611fae219c3f0803f809e439a013d45b0e41004e00380110212007c42d8013120e16c449789a90606002402a8143015e02dc19780e10e42247c5e485e2803f004400989070d1e000a009c0110b62000c3308013077e1abc07f8801108a1c342f188191389004e00380110b6226a434b8013107a118c001868d207612c4330815d065e1bac893808310ca219c2ba87e108521acc054855f0979004e0278012802f038c66980088027001c008885b002604242d889a90d2e12c4001866121ce3d9c13f82e1109a0c0c1fd8761028602dc43f89c4802700442d883bf0d5e3d9c18b85e28007001c00f8109000600444e28017120e26a4009885b007e080401385b1009e008c33484050d2e3d9c170830307f6050c5a98d90807f000c00889c500ee005c483801310b600fc2d88023116500fe003801f000600444e28077002e241c4d482a3004e0d8c01f898d0002010607c8d0c807f001c0088003002e241c4d48363138a01dc009885b11f605041be8d3e803f000c00883bf138a004c42d8e310bc5005e00f801700f220aa00fc007051204c200bc0f508ee42ac1b084b306ae028c62b875f01a9000e009801101de005c03c8003003e1dd453e82fa803f000c00f828901ea0922001c01f0026005c0018011095603bc26f87fd007e0a2412480e300bd00fe00380790022010200fc0070026005c0018079002203bc00f8d41007e01062e882fb01fe01044dd403f800e12ac008801301de137c3fe80170006007c6a0805f01c600fc03c82230ff615d41448817103a064403086fb0e5a1cc41b18cd502a610a2030c0070022207403c83331235017e0038079217e12ac0088acd022a044c07f881d00830d8c48d403f8402005a001c017040200fc00b80790022004c0778003131a088c123828905c900fe0208017007e01e407c8001034a350419980130022030c41f40418026005c01f8079002208046a480011a7e0d8c6a08041107e049447d404180f208046a58d51002600446a083f5139215a4481403f800e0044009801700f212ac07784df100a44b43fe90bf0ff24174324936501aa02dc05181f92426120c4f7905e805712ac00880ef09be1ff485f954f0fc21cb43978a330e61007639081f8802f005c008801301de007401586ad004600fc823830300821714900800910ea17ea020d047060612ac26f87f920ba45cc2f684cb0022485c06088d503de24a417180a907d220f41548ecc807f1a5c255801101de137c3fe87e10ff21c3433389c3024e030407f9551062e2c8c1ef81010946145c1c5402b803a005c2558011002603bc26f87f90e1a00ac33389c32aa21cb2015c007002200ac02686488057001c1ec84c70956004400980ef09be1fec2ba87bd242e030447589bb12521704054838d07d2021c25b80e500fa297c1b08041236e0d1c81d891b07fa119c343846f09e61bf4362806f068202fa00ec01709960044009945b0422009c011801d0eee24ec00a80a908de20f4390828b02f6096200ec0170996004400980ef003a199c46a831e803b004c8238017060600ac0138023002e004400980ef208e0c0c109801d06ae0c84087402b81420af2013c4b701ca38ba00bc013002e00ac01387a5007e008c00281390dca004437386eb0cce3e6418b831f138500fe043899f00f9009e00b8013004d00ae00b80130152009e00886e70cce030445c4017802e009c054802b007e004c011801101de12ac26f87f920ba005434b871914a2017c49c921711aa07e4494405f8022004c077888b000235042fd86691e7900fe008801301de02a402f84ab09be1fe425b80e500ca12ac008801301de137c3fc905d00c224e490b892903f200fc90940618022004c077888b1c5e01362e28f37094d00ae0548061000e013434a849501ca02a466c8011002603bc255802b133a0c0c004955d049246dc9da85d680c34e74008801301de12ac26f87f920ba005489383030291013625b80e50dbe00ae14480e5096e02a405b8011002603bc02f804d0056294407280a9016e12ac26f87f920ba1f940308cd100020e1c24084690bad018625580111272485c9098275125100ae2558011002603bc26f87f90fca11fc0158cd1126d01362558011002603bc26f87f920ba1f9492b8719007f00ac49b4027800e12ac008801301de137c3fc905d004e24943b6805f0f4a0bcc06280c70bda407c38c89bd0d2a042a013c0170022001402687a503fe0e3417981670272097c22a803f1f5e24fc03082d105d61edc390901b004e)))) (q (q (ReplayFast.packedGroup 6 0x3069298002817b212c00140bba43a000a05ccebf000502d6817800281670e9400140ad83ea000a054d2cf000502862b28002813b17c400140998b6a000a04bc5b3000502562db8002810f16bc0014083800e168c0014081800e270203fc007066d01f600389bc80eb001c4dd406f800e2c4a036c007135101ae003892480cb185400140638c2e000a030c06b0005017e040800280b718640014057800e2a1a02ac0071355012e0038ac2805f001c3244015809600bc0038003002a001c14d911d03660c0c4468040805f001c0018bd312c201040178ac68097001c4788b13162e0a6c88e8303008300240cd402d8006001c0168041162e29d454340418006001c0408f2d0082012c5618007296e00a41768ac88097001c5634041800e000c040830f14ea3e645e9802f93ee00a2016c007005a1224246849d096e01e40178b1917aa00fc564402f800e00bc0158a86805f000c00380790b1a00bc020842f007e2f1a020c00700062b0c55f825501f60272017c007005e2b0c27182550ff202dc82e81f9088a0c2414f402f800617c40ae945b107a1a1475f872110d21104417802e807f000c4fb809d04a900be8958878805b007c0168007158606cc4d5402d800617c401586a5021216345108c771e56126c15382a10b421552015c007000617c458984ab09c627dc3ff882f0c2a16b417c401f800e2f540d989fe8033001c243848d0879005e45a8002802b29d4561401380064dcc52f868f2789004625984728007001c00984ab0022005413980ef09be1fec81880030cc2005c00c801f017e1e144e08a5f04ea057c398836106c60cf403e888b126d007e00980110032005c2559217094d006600b80130956004400a827301de137c3fe90bf0006553c00c801f0d16246a00fc007002612ac008801504e603bc26f87fd217e553c00c89bb0006198403b8805225a226473d836100fa24a44b485c4803301dc00c80070022004c255801504e603bc26f8649124e248c402912d0ffa42fc3fc905d01aa034c05b808b017a07e4909848314be04540d083368033004c00a80770956004413980ef09be20148968d2f0026006400f8109002a01dc255801104e603bc26f8805225a1ff48ab87fb20621fe482e80030cc207e40a186e906061bfc52f83fb0bf6267494f896908fe17b44a483a70059007e03b80130956004400a827301de007c26f40198026005403b84ab002209cc07784df100a44b43fd90310006198444c82750dd21bfc1fd80d4802f001c00984ab0022005413980ef09be201489687fd217e1fe482e876d0e5a01dc8f289c30cce063c06980a3016e07e4909848313de045200ac01300061984008803f1f961ff43f090bf002a005c00980030cc200fc2318fcb0ff6006401586e9099e226481886ff07f6201489688ad005d00ae009803f1f961ff43f090bf002a118c01580410006198440680e308fa133c01481488083000c3308011017e1eac2e04019802600fc7e587fd217e1f840204015807e006401f8463002a12e400980030cc22034071835701463f2c402912d0022012c456872e8097004c0018661101a038c1ab80ab014620f400980030cc23f2c3fe90bf0fc21eac402912d0ff2226440684cf08b212ac0bb86970222043435980cf0fde146405b805b03ce0e2c18184272489005600980030cc200fc7e587fd217e1f8400c80151cf6010200cc0130006198440680e3002224ec41d828902ed005600380130006198401f889906c219f440680e306ae02ac346883d05ea006400a804b00be123c1c7839100aa015c3118cf901f222740b5405f807e004c001866111320d8433e8019002a0e0400980030cc200fc40680e306ae028c7e58805225a01cc06a4055891e0e3c2a484cc8097004c001866111320d8402584bc802b004c01f8fcb0ffa157c00a87e1002612ac00186612365010600380030cc2004402089bc803302a41c6835304be0062027c0e10c4500fe008803f009e25240088013018217ea027c01300223f1c402912d0006015407a868f014603bc06a8007002600447e387fb0f7a01e403b84b3138224dc8d38472807f001c00984ab00061984008803f137a0cdc34780ef09be1ff43f090bf00831eac4e0403f8026000c330801109a23f143fe87e1007e01544818801123605bc46a85fa807f001c0018011007e01cc03c807701520e3412f8041171211b433f8045110e0062020c011079e12cc398403f8146063c009401f900a44b406a40178eee1eac3964013800619840088013120e1a2c07a868f0b62013c42d86e9065e449c43387e1217e1eac4e24013803e001c00b800308c62e2402081750025007e00380111352135425280030cc216c400f889501c6178c01f884520ba24d4027c017015e01040098073002224bc001866105d61c840fc805e807f00442d880030cc200fa00fc017015e02ac008892f0bb2010400186610fd215d482e884710020efca2d8721028643b40fc40178022007c009820100220104497800301520e3412f8061002e216c18c85db06ae05ec075816711c9005e008804f0b62005c1ab406181e20d5a02cc0072aad013e00380410026000c027868900b2481c03e40598402004a027c68b000501060038011123e26a40208011123e0164027885b0dce05bc197808280b3004448f804f10b6) (q (ReplayFast.packedGroup 6 0xb3c092405580220b3c26981b321ae0c1c02a40378df201840978e2a8063134c008896d09c10046041808100da01f452f807f1f96201489687fd217e134c01b80112a9e317403b85ad00ea03540a782a30d4a022c01840838df2018203ec06d09a601f494a87fd0fc21fec81887f920ba12a4041807f0cd202d2041c7e100fa053425993730cc202d201bc08100da3f2c402912d0512134c0af8c5d00ee050403e80d50d4a022c0188201032a3522018cfcb0ffe20bc3fd8575093e134c25b86dd0dc219842af846700b6025c06d401180da004403e8a5f00fe3f2c3fe90bf00620a8c03a954f010100c6036801100fa297c03f8fcb0ff615d43fc849f08b2134c4988f731ede025c04386fd03260654233846b1eee109401b951306ce3a5c3e89025045605e40408f4505a20acc0468c5c802301b426986f9252a1ff4041807f01ea02cc2599373006200447b7408389a64a543fe87e10cd205640404069808e53ac0414033806a01a404c80c11d2e00cc7b480011edd00ce04c809b1afe324c49883f900660fcc47685270fea3c3c3bf81bd02f2027c77440c19262070419a8ee905623d14115822903a5026e0e78f0e8133085c64989311ee609a49fe883d01323c3c37281771ed24e241fb83f1038e06ec74b8ee900720abc15b809b0fe901a601a80691e1e3dcc04c8c9312623dbc0008f6927120fdc1f881c703763a5c774803911da1fd43bf8179013f0b5c157809e80d300d40348e97192624c47b78001032a3da401c88ed0a4e1fd43bf878102f21f4c78782d706d2033c0de835109aa35fc774830307e6027e15c82b701371314195406983923c3a01ac6f9013600d40118100806b027c01a806903322b6a04fc29b006b01a42d886f90046026c060809f0069030604a8f73013f0a744e240358df2008c7b78001006a16c437c8023120e035c3348f76806b00d40284069818201a426c92950ff640c43fc905d09521ff43f080b480d31364060809f01361be401180950cc219a40348661252a20143e481711e1e0cac7b981c906060024124406980d217ea060c09f01363f143fc87fb20ba40c406480c105b9032626c809505ba2384373811326da1bfc5678a8f0cc2516c0fc87ad0e41027e7e287ff105e054a04dc6f90136066402c409b8062025401180690512026c2d8827f120d026e0188095004601a47e287ff105e019404d809d0bf5026e04d86e70255026e334809d05b901a607a801101ba3eaa02cc059059e030442f87c9051243c202cc0950512016403482a315b626c434b84b101420322034c05910ae2a2a02cc28909b2138440287c9065606cc1818257021e05bc0ad4051a14e06542594011832a000400840358a62035c22d810c806308dc01a887d0ba6008c097817b0312188c7968c7f03260654063838d1fe207e401889dc807704bc79640358d1608dc36686cf006a04bc0c480e900a100d601a86c10da208dc01d812f031100ee01d8828806b1a2c11b82a30d9a1b3c11c86d10d5a311c65e8c31006a01a402c8cb101363f041ab878324161fcc62a820110c1026e65e8c4703164be462a406982fa03a41ab405180a2013e0ca804e806314c4041400f837a3cb40008f2503823a3428d8f3b0a8248bc6bb8031024231fc00780691d72062c3c987790efe1e043c1901502f21f4c3f992df1b6204cc11880e703123cf416b819506d219a42b8400f837a3cb463f922f02e6003c04d809f280a064c2238489092a03641c64173837a3cb41558173026607e20b9c1bd1e760aac125854103823a349178d77006231fc07381891e7a05a43bc9015030a3ae40c5817303de00a478e4185837a48bc1558c7f01ce03ac0c292fb28090616917823102dd01a60de8f2d18fe066c09980690462061407380ea833706f491792f92809066604e81988187448c06141998186448c085411f852e01dc2054101825e3c3a047c12f1a1d013e0c98001071a175a016c38d0325006e00d8357014602bc055811f01a100ae00f818102022b6a00fc00709a22564181830504ae002400f4007805642cc003402b800e0604025401f821e085200ac1f90016059c063804f0429001e0168015003e065400384b705461a1467a88430af616042a4820721a5001e01580568007001c0478002832f000c0038198832b001c1b2800281bf001c06f80028327000c003835c828f000c003814682db05b40014085800e02120c8c0070b15062600180070699061e00180070691060e003828f000506063c7800282ff1a7c001417b8006001c1934177800e29220bac007047905c6463800282d7001c2ce4165a9e2000a0b1c311000504ae095800282c30cec00140ed81da000a0afca6d0005056635a800282ab201c001415391c6000a0a7d493000505364138002829336540014141800e207209fc007045d04ce003864a82630b14001412f9442000a096c5ef000504a6003843c824f273400141259976000a08cc2bb0005045e4fb8002822b319c00141138696000a086c003000e0a4a085c3890005041614280028203082c00140ffa50a000a07dca75000503e60038277000503de1cd800281e3001c1f640ef800e510a075c003000e08ea074c00717110396003820d000503760038a0081af001c1048002819f001c1028002819b4dfc00140c98d72000a061cd210005) (ReplayFast.packedGroup 6 0x11450a800d001500860108894805704bc058820700550006017800080171bac0054035807223bc0b44001825e0002015c1930069000600081930095000603080008017047c0054017802e00ac005401f802e007c0054007831e001a024c1b30015011e4f1800a808b459400540438236002a01ec64f000d00ce66d800a804f0ca4005402581f6002a011d1c3000d008626a8006803b13440034019852e002a009c29b00150046146800a801f0ff4003400d8612002a001c32b0015000600380050002000c006812f10d63cd4075800f030600442cc8f3a801f02b40074011800e002c00b809d15ba3f14255878d100a2a443e4801306560a2414d801115c5004e1818150802312dc8ca4003825e006401180af02f603f40138017071a00140978019004631fc0068003003a38ac7f880ab02f602bc2ec814302460004014833906860c9412e826f0836239c47a822b01e2019a001c005025e00640118c7f015605ec05785d901460e3403983c70022000c0a182670025000e055812f02f602bc002802318fe0e343438011001a3cd4001872102fe047407280eb0d550066055812f02f602bc051800d000a013c039806118fe065c3528013800e005c005818f15ba06045934011801a0e3400e8073000e008c051818f003100360978011001a01846bb400d815605ec00283c9071a00940068107018e079c0388021263600f40098032807b0e3400283c9018e041c038813100c231fa019c17b03ce075c8338240804b02bc0bd8005071a157c1e28011006602dc01080250bb2079c0ab846114b2153c7f8865b01f20bbc0a5402180860082019c007002e0344a60912d15ba20d405d4011800a0f141dd83c90abe0e34051812f0022000c06380c5006616b401e8ebb00b500ce003830110d600cc0ef403d800e005c051830101f214a42cf81870066345c63f8f3b0262063409c8fc509ba2b72019c0230d860d5c02481cc8023001c0978011000a0eec1c68da907f6004c6d640198016005c0038bfb053600ca008c007014600141dd83c9071a02dc06580110fb621cc009c04701f100460309404800b04bc7968061000e00440028139025e3c6463b80b7009a028ca6080af018e004c26583e700320b8c16540198022001409c812f1e321d2c14c945480270cbc0734011809a02bc01d80110f4a132c2638259009a0e3401e81290032004c09d8190807b00443d28045028a131c1c6803c808b0114026c03b00220e3402687a5098e0d5c18c8009007b04dc02f803d00c101361ab8167063101160918004807b12dc45386c3010900d60228d70802f020c003800b002e17b401a803b032600b401e804d088e04bc7158c7f026a04e40188f1d0d4a37d2026c007006a00ec0c98195096e00b42638437025e002c0038035012a1be479c8db100d2016404481f11d71005e00380950df204bc79c8f3b01d6166400b403d8016001c26c80950df2018427087ff022a20bc02d8065007a3cb47d581bd039e072477b8d891d4a165c05280a70f5e418201ec0070016025426c84e10ffe20bc03285ed00b6157c402912d0f92045437c8061006a00b40ca8193009e12dc784807301a6063c05b80a308ea111ca6384cb06ae0884004803d06061a1c19586a305121e42025c0611e5901160038f431e5100b60ca802c806f177434090d28063065445381928017002c017c195002301e4100808e801700bc01b8031001601dc4438011094d00c6003804d000e12ac94887ff105e1fe482e809d017a045c05d8065017e02842d682f9006100de2f189c5006e0efc83580bc806f04bc2f1809d007e271403b892f005e005401b831501ee16c201fc19301523caa01bc0070d4a12dc084809d071a0054453910306d602e42638c0118ee04fc43494830ec220bc06a83fb00c900be003812f00c2012c796802f10b6178c02a8161029210e40fc402f800e00dc017806109a212ac94887fb0ffe40c4417803f012a1b9c0a986ff02ca129c330855f1e6e0fd42e2403f800e1cb43338f3700ee00fc4e14037800e1ab434b80350e5a216c14e81548063017c025893b05ba02f408b80150b81007602280010701002e003800b0212134425592910ff2201482e912d007e42741818139005203fc875929f24de24e416e85ed0d2a0e3425b81fa8017001c00e8061006e00bc018809500a2042400586a50b1a058402580f30bc617ec25592910ff630ec0fb88a680a3001c01886e709b2025400e806100aa12ac94887fb0ffe0014818882f00021bfc0a986610b8a014493285fb060600242f94055800e0efc2f19073013a030a025c193024e02a47d64031803a216c2558030806f001c00e86ad096200d442d80318062270c07686668063007400581170ccd00be00380350eed0076003801d00ba00bc49785b1063202440578303043202dc0cf80cd123d00be003801d02c61d1c02f84d125221fe43fd905d0f7a0c64051864f1876039c05c814500120c0c51682dc803b05140718685003a067c0a3401d800e33d44978289054613044754007800e01b4255801d00ea03b4017401d800e01b4035802f0023045c0148040800f001c00e80110062215c03740318022007426984e10ff24174018810b00ad007602580370df20154057812301c20184097817b1e5a00740c9405582de012e02a804b0022))) (q (ReplayFast.packedGroup 4 0x30bc1008034801f002c3ed857b0402065486d40058002002c17c85cd05b2070c01b86850d4220f422f84d7090e12dc473803100f200143b3809302d5002e003800b001e011437580331649003e000801f000e012405f400b8002017c003826905b216b400b800b1f8e01043ff8303105e011c0328013013a2a3a005c007151600945924007802a002c7e387f920ba04240148303253e001c1ab800b021200a40178fc7100a1f241818027009200543fd85750f7a1fe400e85ed0046001423a802d032a3f9c2238339007e000426583d901c628ec9fe8661045a16b40108343001e4f0c0e48c4505663a3a011c001000e0d5c071819302c604640b683610046017c01d40238002002c003835701c6008c0c981090b1a00aa003c109001600a4017813d1f8e20143e48303000644b405181231616001c08880390bda00f40c9812f1bbd00f6000800b1f8e1fec3de801d02120e3423a8447007a00fe02f8105114d00e60058fc7021200a418180150ff2417494f402f816e04e416980a3063100a60a18009016e255c1ab401582ba0002005c0010016070c01482d505b200540ba8193015204b465a400b8002042400586a5005e003401c929f10d220bc03186850abe04bc717803f090e00c40024039813a26c2017c01900ee11ec19780028017) (q (ReplayFast.packedGroup 2 0x1152002c0010016070c01b82d90d0a058c17c826d057e20f41d880ef000a040c13c82c704fa06f40e0830301c61e6c12183970512037c0398042800b000416c800b04da0afc0e180370d0a0ec417c800f107a058c07786a10406014c002821f043a1b5410d812f0156188c2ec839709363fe406f8c3f18fa) (ReplayFast.packedGroup 1 0x70002004400c80be800300040038005001a01ec00580030f8a1d8400d80090d0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35867 : (runProg 6 (evenMask 217) (s35867,get4 s35867 0) p35867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h63 h64 h78 h79 h84 h87 h90 h110 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s35867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5397 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z1966 u40 40),(R Z5982 u24 24),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2816,(R Z7312 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4269 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1409,(R Z5521 u87 87),Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z6498,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2983,Z7406,Z2983,Z2983⟩⟩,⟨⟨(R u43 Z532 43),Z4508,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u78 Z1565 78),Z5669,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2513 113),(R Z6812 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),(R Z7643 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4704 u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1780,Z5765,Z1780,Z1780⟩,⟨Z2668,(R Z7003 u40 40),Z2668,Z2668⟩,⟨Z3495,(R Z7782 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3814,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R (R Z5420 u22 22) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z1994 u110 110),Z6086,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2870,(R (R (R Z7337 u16 16) u24 24) u40 40),Z2870,Z2870⟩⟩,⟨⟨(R Z244 u77 77),(R Z4304 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1440 90),(R Z5540 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),Z6590,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3028 107),(R Z7473 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z4556,(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1625,Z5696,Z1625,Z1625⟩,⟨(R u49 Z2529 49),Z6841,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7669 u24 24),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z1064 u22 22),(R (R Z5325 u22 22) u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1853,Z5786,Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R Z7101 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3559,(R Z7826 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1354 90),(R Z5451 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2044 u111 111),Z6306,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2887,(R Z7359 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4352 u22 22) u112 112),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1507,(R Z5560 u87 87),Z1507,Z1507⟩,⟨(R u45 Z2307 45),(R Z6698 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3082,Z7528,Z3082,Z3082⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z4589,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1668,Z5719,Z1668,Z1668⟩,⟨(R u49 Z2576 49),(R Z6869 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3324,Z7689,Z3324,Z3324⟩⟩,⟨⟨Z1128,(R Z5356 u84 84),Z1128,Z1128⟩,⟨Z1878,Z5812,Z1878,Z1878⟩,⟨(R Z2758 u22 22),(R Z7136 u64 64),(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1389,(R Z5471 u22 22),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6422,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R (R Z7377 u16 16) u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z455 u77 77),(R Z4410 u87 87),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1549,(R Z5582 u87 87),Z1549,Z1549⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6779,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3103,Z7588,Z3103,Z3103⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4638,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1731,(R Z5744 u112 112),Z1731,Z1731⟩,⟨Z2643,(R (R Z6926 u16 16) u40 40),Z2643,Z2643⟩,⟨Z3395,Z7741,Z3395,Z3395⟩⟩,⟨⟨Z1159,(R Z5375 u84 84),Z1159,Z1159⟩,⟨(R u109 Z1918 109),(R Z5843 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2780,(R (R Z7237 u24 24) u64 64),Z2780,Z2780⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1278 u26 26),(R Z5401 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨(R Z2836 u87 87),(R (R Z7319 u16 16) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z194,(R Z4276 u84 84),Z194,Z194⟩,⟨Z1413,(R Z5526 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2228 107),(R Z6530 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2987 90),(R Z7424 u24 24),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4520,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u63 Z1576 63),(R Z5675 u112 112),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2517 113),(R Z6820 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,(R Z7647 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z992,Z4716,Z992,Z992⟩,⟨(R u43 Z1789 43),Z5770,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2677 u84 84),(R (R Z7026 u40 40) u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3501,(R Z7790 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1341 90),(R (R (R Z5426 u22 22) u87 87) u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z6122 u24 24),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2875,(R (R Z7341 u16 16) u24 24),Z2875,Z2875⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4328 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5545 u87 87),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2248 43),(R Z6626 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R Z7485 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z714 78),Z4560,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5702,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3308,(R (R Z7674 u24 24) u40 40),Z3308,Z3308⟩⟩,⟨⟨Z1077,(R (R Z5331 u84 84) u87 87),Z1077,Z1077⟩,⟨(R Z1862 u40 40),Z5796,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2726 113),(R Z7111 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3575,(R (R Z7836 u40 40) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1359 90),(R Z5457 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2076,Z6350,Z2076,Z2076⟩,⟨Z2891,(R Z7363 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4360 u22 22),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1516 u77 77),(R Z5564 u87 87),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2323 109),(R Z6725 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3089,(R Z7538 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4602 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1672,Z5723,Z1672,Z1672⟩,⟨(R u49 Z2591 49),(R (R Z6873 u40 40) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,(R Z7711 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1134,(R Z5360 u84 84),Z1134,Z1134⟩,⟨Z1882,(R Z5823 u112 112),Z1882,Z1882⟩,⟨Z2763,(R Z7151 u64 64),Z2763,Z2763⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,(R Z5479 u22 22),Z1393,Z1393⟩,⟨Z2177,Z6438,Z2177,Z2177⟩,⟨Z2958,(R (R Z7385 u16 16) u40 40),Z2958,Z2958⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4472,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u78 Z1553 78),Z5655,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2492 49),Z6788,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3115 45),(R Z7596 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z936,(R Z4656 u112 112),Z936,Z936⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨Z2648,(R Z6958 u64 64),Z2648,Z2648⟩,⟨Z3417,(R Z7753 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1163,(R Z5379 u84 84),Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z5848,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2784,(R Z7293 u16 16),Z2784,Z2784⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1284 90),(R Z5406 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1979,Z6050,Z1979,Z1979⟩,⟨Z2840,(R Z7323 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),(R Z4288 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u12 Z1421 12),(R Z5530 u87 87),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2233 107),Z6554,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2992 90),Z7444,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4536 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1583,Z5681,Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R Z6824 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u110 110),(R Z7653 u24 24),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z999,(R (R Z5316 u22 22) u84 84),Z999,Z999⟩,⟨(R u107 Z1819 107),Z5775,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z7036 u64 64),Z2681,Z2681⟩,⟨Z3519,(R Z7797 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1345 90),(R Z5443 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z2022 u47 47),(R Z6230 u64 64),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2879,(R Z7345 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z291 78),(R Z4332 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1471,(R Z5549 u87 87),Z1471,Z1471⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6650 u64 64),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3067,(R Z7503 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u110 110),(R Z4572 u112 112),(R (R u78 (R Z721 u77 77) 78) u110 110),(R (R u78 (R Z721 u77 77) 78) u110 110)⟩,⟨Z1656,Z5709,Z1656,Z1656⟩,⟨(R u113 Z2553 113),(R Z6855 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3314 u112 112) u127 127),(R Z7679 u24 24),(R (R Z3314 u112 112) u127 127),(R (R Z3314 u112 112) u127 127)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1867,Z5800,Z1867,Z1867⟩,⟨Z2742,(R (R Z7117 u24 24) u64 64),Z2742,Z2742⟩,⟨Z3585,(R Z7845 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1365,(R Z5461 u22 22),Z1365,Z1365⟩,⟨(R (R Z2097 u72 72) u112 112),Z6386,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u49 Z2902 49),(R Z7367 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z4388 u87 87),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5572 u87 87) u112 112),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),(R Z6752 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3094,(R Z7565 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1677,Z5730,Z1677,Z1677⟩,⟨(R u113 Z2605 113),(R Z6883 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3372,Z7733,Z3372,Z3372⟩⟩,⟨⟨Z1138,(R Z5365 u84 84),Z1138,Z1138⟩,⟨Z1886,(R Z5828 u112 112),Z1886,Z1886⟩,⟨Z2771,(R Z7166 u64 64),Z2771,Z2771⟩,Z3637⟩⟩,⟨⟨⟨Z139,Z3934,Z139,Z139⟩,⟨Z1398,(R Z5486 u22 22),Z1398,Z1398⟩,⟨(R Z2202 u110 110),(R Z6454 u24 24),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2970 u26 26),(R Z7392 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4482,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5660,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u49 Z2505 49),(R Z6794 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3141 109),(R Z7612 u40 40),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z957,Z4678,Z957,Z957⟩,⟨Z1770,(R Z5756 u112 112),Z1770,Z1770⟩,⟨Z2652,(R (R Z6976 u24 24) u40 40),Z2652,Z2652⟩,⟨Z3434,(R Z7762 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1167,(R Z5386 u84 84),Z1167,Z1167⟩,⟨Z1949,Z5857,Z1949,Z1949⟩,⟨(R u63 Z2796 63),(R Z7299 u16 16),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1306,(R Z5412 u84 84),Z1306,Z1306⟩,⟨Z1988,Z6066,Z1988,Z1988⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7332 u16 16) u24 24),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4296 u84 84) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1431,(R Z5536 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z6574,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),(R Z7455 u40 40),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u12 Z589 12),Z4548,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u79 Z1601 79),Z5685,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2525 49),(R Z6833 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7661 u24 24) u40 40),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1009,(R (R Z5321 u22 22) u84 84),Z1009,Z1009⟩,⟨Z1837,(R Z5780 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7065 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3540,(R (R Z7807 u40 40) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1349 90),(R Z5447 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2032,(R Z6274 u16 16),Z2032,Z2032⟩,⟨Z2883,(R Z7355 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u8 Z303 8),(R Z4348 u22 22),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1475,(R Z5555 u87 87),Z1475,Z1475⟩,⟨(R (R Z2294 u76 76) u112 112),Z6674,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3077 u64 64),(R (R Z7511 u24 24) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z758 79),Z4576,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1660,Z5713,Z1660,Z1660⟩,⟨(R u113 Z2557 113),(R Z6862 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3318,(R (R Z7684 u24 24) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1123,(R Z5352 u84 84),Z1123,Z1123⟩,⟨Z1874,(R Z5807 u112 112),Z1874,Z1874⟩,⟨Z2751,Z7128,Z2751,Z2751⟩,⟨Z3602,(R Z7851 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,(R Z5467 u22 22),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2930 113),(R Z7373 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4402 u87 87) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5577 u87 87) u112 112),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2337 45),(R Z6769 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3099,(R (R Z7572 u24 24) u40 40),Z3099,Z3099⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4627,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5739,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,Z7737,Z3382,Z3382⟩⟩,⟨⟨Z1144,(R Z5370 u84 84),Z1144,Z1144⟩,⟨Z1890,Z5833,Z1890,Z1890⟩,⟨Z2775,(R (R Z7187 u16 16) u64 64),Z2775,Z2775⟩,Z3651⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4260 u84 84) u87 87),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1403,(R (R Z5500 u22 22) u112 112),Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z6474 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,(R Z7399 u24 24),Z2975,Z2975⟩⟩,⟨⟨Z512,(R Z4496 u112 112),Z512,Z512⟩,⟨(R u78 Z1561 78),Z5665,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,(R Z7626 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z962,(R Z4694 u112 112),Z962,Z962⟩,⟨Z1775,Z5761,Z1775,Z1775⟩,⟨Z2660,Z6982,Z2660,Z2660⟩,⟨Z3488,(R Z7770 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5392 u84 84) u112 112),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1961,(R Z5864 u112 112),Z1961,Z1961⟩,⟨(R u63 Z2804 63),(R Z7307 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1254,(R (R Z5398 u84 84) u112 112),Z1254,Z1254⟩,⟨(R Z1967 u40 40),Z5994,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2819,(R (R Z7314 u16 16) u40 40),Z2819,Z2819⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4271 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1410,(R Z5522 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2984,Z7408,Z2984,Z2984⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4514,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1572,Z5670,Z1572,Z1572⟩,⟨(R u113 Z2514 113),Z6814,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),(R Z7644 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4710,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1781,Z5766,Z1781,Z1781⟩,⟨Z2671,(R Z7008 u64 64),Z2671,Z2671⟩,⟨Z3496,(R Z7783 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1338 90),(R (R Z5421 u22 22) u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z1995 u110 110),Z6094,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2872,(R (R Z7338 u16 16) u24 24),Z2872,Z2872⟩⟩,⟨⟨Z247,(R Z4308 u84 84),Z247,Z247⟩,⟨(R u90 Z1443 90),(R Z5542 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2245 43),Z6594,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),(R Z7474 u40 40),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4557,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1626,(R Z5698 u112 112),Z1626,Z1626⟩,⟨(R u49 Z2530 49),(R Z6842 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3301,(R Z7670 u24 24),Z3301,Z3301⟩⟩,⟨⟨(R Z1065 u22 22),(R (R Z5328 u84 84) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1857,Z5790,Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z7108 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3560,(R Z7829 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1355 90),(R Z5452 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2046 u111 111),Z6330,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2888,(R Z7360 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R Z326 u15 15),(R Z4356 u22 22),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1510,(R (R Z5561 u87 87) u112 112),Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z6706 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3083,(R Z7530 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4592,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1669,(R Z5720 u112 112),Z1669,Z1669⟩,⟨(R u49 Z2578 49),(R Z6870 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3325,Z7693,Z3325,Z3325⟩⟩,⟨⟨Z1131,(R Z5357 u84 84),Z1131,Z1131⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,⟨(R Z2759 u22 22),(R Z7139 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,(R Z5475 u22 22),Z1390,Z1390⟩,⟨Z2155,(R Z6426 u40 40),Z2155,Z2155⟩,⟨Z2947,(R (R Z7382 u16 16) u64 64),Z2947,Z2947⟩⟩,⟨⟨Z459,(R Z4412 u87 87),Z459,Z459⟩,⟨(R u90 Z1550 90),(R Z5584 u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6781 u24 24),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3104,Z7589,Z3104,Z3104⟩⟩,⟨⟨(R u90 Z926 90),Z4640,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1742,(R Z5745 u112 112),Z1742,Z1742⟩,⟨Z2645,(R Z6928 u16 16),Z2645,Z2645⟩,⟨Z3397,Z7746,Z3397,Z3397⟩⟩,⟨⟨Z1160,(R Z5376 u84 84),Z1160,Z1160⟩,⟨(R u109 Z1924 109),(R Z5844 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2781,(R Z7256 u64 64),Z2781,Z2781⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1279 u26 26),(R (R Z5403 u84 84) u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7320 u16 16) u24 24),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4280 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1418,(R (R Z5527 u87 87) u112 112),Z1418,Z1418⟩,⟨(R u107 Z2229 107),Z6534,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2988 90),(R Z7429 u24 24),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z558 107),Z4524,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1577,Z5676,Z1577,Z1577⟩,⟨(R u113 Z2518 113),(R Z6821 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3199,(R Z7648 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z993,Z4724,Z993,Z993⟩,⟨Z1807,Z5771,Z1807,Z1807⟩,⟨(R Z2678 u84 84),(R Z7030 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3506,(R Z7793 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1342 90),(R (R Z5427 u22 22) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z6166 u64 64),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2876,(R (R (R Z7342 u16 16) u24 24) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z281 78),(R Z4329 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1466,(R (R Z5546 u87 87) u112 112),Z1466,Z1466⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6630 u40 40),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3047 u127 127),(R Z7487 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z4564,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5703,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3311 u112 112) u127 127),(R (R Z7675 u24 24) u40 40),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨Z1078,(R (R Z5332 u84 84) u87 87),Z1078,Z1078⟩,⟨(R Z1863 u40 40),(R Z5797 u112 112),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2731,(R (R Z7112 u24 24) u40 40),Z2731,Z2731⟩,⟨Z3579,(R (R Z7839 u40 40) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R Z5458 u22 22),Z1360,Z1360⟩,⟨Z2078,(R Z6354 u24 24),Z2078,Z2078⟩,⟨Z2892,(R (R Z7364 u16 16) u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u8 Z354 8),(R Z4376 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1517 u77 77),(R Z5566 u87 87),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u109 Z2325 109),(R Z6730 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3090,(R Z7552 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1673,Z5726,Z1673,Z1673⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,(R (R Z7722 u40 40) u64 64),Z3333,Z3333⟩⟩,⟨⟨Z1135,(R Z5361 u84 84),Z1135,Z1135⟩,⟨Z1883,Z5824,Z1883,Z1883⟩,⟨Z2764,(R Z7157 u64 64),Z2764,Z2764⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z5481 u22 22),Z1394,Z1394⟩,⟨Z2178,Z6442,Z2178,Z2178⟩,⟨Z2960,(R (R Z7386 u16 16) u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4474,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1554,Z5657,Z1554,Z1554⟩,⟨(R u49 Z2495 49),Z6790,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7599 u40 40),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z941,Z4664,Z941,Z941⟩,⟨Z1756,Z5753,Z1756,Z1756⟩,⟨Z2649,(R Z6965 u40 40),Z2649,Z2649⟩,⟨Z3418,(R Z7755 u40 40),Z3418,Z3418⟩⟩,⟨⟨Z1164,(R Z5380 u84 84),Z1164,Z1164⟩,⟨(R u109 Z1936 109),(R Z5853 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2786,(R (R Z7295 u16 16) u24 24),Z2786,Z2786⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1286 90),(R (R Z5408 u84 84) u112 112),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1981,(R Z6054 u24 24),Z1981,Z1981⟩,⟨Z2841,(R Z7324 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z207 1),(R Z4290 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1422,(R Z5532 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2234 107),(R Z6565 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2993,Z7448,Z2993,Z2993⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4538,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u63 Z1585 63),(R Z5682 u112 112),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2522,(R Z6825 u24 24),Z2522,Z2522⟩,⟨(R Z3209 u110 110),(R (R Z7654 u24 24) u40 40),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1003,(R (R Z5317 u22 22) u84 84),Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z5776,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7056 u16 16) u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3521,(R Z7803 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1346 90),(R Z5444 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2023,(R Z6242 u16 16),Z2023,Z2023⟩,⟨Z2880,(R (R Z7352 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z293 78),(R Z4336 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1472,(R Z5552 u87 87),Z1472,Z1472⟩,⟨(R u107 Z2270 107),(R Z6658 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z7504 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4573,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1657,Z5710,Z1657,Z1657⟩,⟨(R u113 Z2554 113),(R Z6857 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7680 u24 24),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z1093,(R (R Z5336 u84 84) u87 87),Z1093,Z1093⟩,⟨Z1869,(R Z5802 u112 112),Z1869,Z1869⟩,⟨Z2745,Z7118,Z2745,Z2745⟩,⟨Z3598,(R Z7847 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1368,(R Z5464 u22 22),Z1368,Z1368⟩,⟨(R (R Z2099 u72 72) u112 112),Z6394,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u113 Z2921 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4392 u87 87),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5573 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2332 45),(R Z6758 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3096,(R Z7568 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4624,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R Z5733 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2612 113),(R Z6900 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3375,Z7734,Z3375,Z3375⟩⟩,⟨⟨Z1140,(R Z5367 u84 84),Z1140,Z1140⟩,⟨Z1887,(R Z5829 u112 112),Z1887,Z1887⟩,⟨Z2772,(R Z7169 u64 64),Z2772,Z2772⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4254 u22 22) u84 84),Z141,Z141⟩,⟨Z1399,(R (R Z5494 u22 22) u112 112),Z1399,Z1399⟩,⟨(R Z2203 u110 110),(R Z6458 u24 24),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2971 u26 26),(R (R Z7394 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z503 78),Z4484,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1558 90),Z5661,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2506 113),Z6795,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3150 109),(R Z7617 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z958,Z4680,Z958,Z958⟩,⟨Z1771,Z5757,Z1771,Z1771⟩,⟨Z2653,(R Z6978 u24 24),Z2653,Z2653⟩,⟨Z3437,(R Z7765 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z1168,(R Z5387 u84 84),Z1168,Z1168⟩,⟨Z1950,Z5858,Z1950,Z1950⟩,⟨Z2797,(R (R Z7301 u16 16) u40 40),Z2797,Z2797⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1334 90),(R Z5413 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z1990 u110 110),Z6074,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2867,(R (R Z7333 u16 16) u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z232 65),(R Z4298 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1432 12),(R (R Z5537 u87 87) u112 112),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6578 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7456,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4553,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u79 Z1604 79),Z5690,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2526 49),Z6834,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7664 u24 24),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5322 u22 22) u84 84) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1840,(R Z5781 u112 112),Z1840,Z1840⟩,⟨(R u113 Z2712 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3553,(R Z7811 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3845,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1350 90),(R Z5448 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2035,(R (R Z6290 u16 16) u64 64),Z2035,Z2035⟩,⟨Z2884,(R (R Z7356 u16 16) u40 40),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4349 u22 22) u112 112),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1477,(R Z5556 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z6682,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3078 u64 64),Z7517,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4578,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1662,Z5714,Z1662,Z1662⟩,⟨(R u113 Z2558 113),(R Z6863 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,(R (R Z7686 u24 24) u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1124,(R Z5353 u84 84),Z1124,Z1124⟩,⟨Z1875,(R Z5808 u112 112),Z1875,Z1875⟩,⟨Z2755,Z7130,Z2755,Z2755⟩,⟨Z3604,(R Z7852 u64 64),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1385,(R (R Z5468 u22 22) u112 112),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6410,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7374 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4404 u87 87) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u90 Z1546 90),(R (R Z5578 u87 87) u112 112),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6771 u16 16),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3100,(R (R Z7577 u24 24) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4628,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5740,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6922 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3392,Z7738,Z3392,Z3392⟩⟩,⟨⟨Z1145,(R Z5371 u84 84),Z1145,Z1145⟩,⟨(R u45 Z1892 45),Z5835,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2776,(R Z7215 u24 24),Z2776,Z2776⟩,Z3653⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4265 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1404,(R (R Z5501 u22 22) u112 112),Z1404,Z1404⟩,⟨(R u43 Z2213 43),(R Z6478 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2976 90),Z7401,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4498,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5666,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3163,(R Z7633 u24 24),Z3163,Z3163⟩⟩,⟨⟨Z982,(R Z4696 u112 112),Z982,Z982⟩,⟨Z1777,Z5762,Z1777,Z1777⟩,⟨Z2662,(R Z6991 u64 64),Z2662,Z2662⟩,⟨Z3489,(R Z7775 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5393 u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1962,(R Z5866 u112 112),Z1962,Z1962⟩,⟨(R u63 Z2805 63),(R (R Z7308 u16 16) u24 24),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1275 u26 26),(R Z5399 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1969 u40 40),(R Z6005 u40 40),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2834 u127 127),(R Z7316 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4272 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1411,(R Z5523 u87 87),Z1411,Z1411⟩,⟨(R (R u43 Z2225 43) u47 47),Z6518,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2985 90),(R Z7410 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4516,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z5673,Z1573,Z1573⟩,⟨(R u113 Z2515 113),(R Z6817 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3185,(R Z7645 u24 24),Z3185,Z3185⟩⟩,⟨⟨(R Z988 u87 87),Z4712,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1782,Z5768,Z1782,Z1782⟩,⟨Z2675,(R Z7010 u40 40),Z2675,Z2675⟩,⟨Z3498,(R Z7784 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1339 90),(R (R Z5423 u22 22) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z1996,(R Z6098 u64 64),Z1996,Z1996⟩,⟨Z2873,(R (R Z7339 u16 16) u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z251 8),(R Z4324 u22 22),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1446,(R Z5543 u87 87),Z1446,Z1446⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6597 u64 64),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3035 107),(R (R Z7478 u40 40) u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z709 78),Z4558,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5699 u112 112),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3303,(R (R Z7672 u24 24) u64 64),Z3303,Z3303⟩⟩,⟨⟨(R Z1067 u22 22),(R (R Z5329 u84 84) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1858 u40 40),(R Z5791 u112 112),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7109 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3561,(R Z7831 u64 64),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1356 90),(R Z5454 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2047 u111 111),(R Z6345 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2889,(R (R Z7361 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u79 Z341 79),(R Z4357 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1513 u77 77),(R Z5562 u87 87),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6710 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3085,(R Z7533 u40 40),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4596,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1670,Z5721,Z1670,Z1670⟩,⟨(R u49 Z2579 49),(R Z6871 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3326,(R Z7696 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1132,(R (R Z5358 u84 84) u112 112),Z1132,Z1132⟩,⟨Z1880,Z5817,Z1880,Z1880⟩,⟨(R Z2760 u22 22),(R Z7144 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1391,(R (R Z5476 u22 22) u112 112),Z1391,Z1391⟩,⟨Z2175,Z6430,Z2175,Z2175⟩,⟨Z2949,(R (R Z7383 u16 16) u40 40),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z463 12),(R Z4414 u87 87),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5653,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2490 49),Z6783,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3105,(R Z7591 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u90 Z927 90),Z4644,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1746,Z5747,Z1746,Z1746⟩,⟨Z2646,(R (R Z6931 u16 16) u64 64),Z2646,Z2646⟩,⟨Z3399,(R Z7747 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1161,(R (R Z5377 u84 84) u112 112),Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R Z5845 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2782,(R Z7264 u64 64),Z2782,Z2782⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1281 90),(R Z5404 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1975,(R Z6026 u64 64),Z1975,Z1975⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7321 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4282 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u12 Z1419 12),(R Z5528 u87 87),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2230 107),Z6542,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2990 90),(R (R Z7433 u24 24) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u12 Z568 12),Z4528,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u63 Z1579 63),Z5677,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2519 113),(R Z6822 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u110 110),(R Z7649 u24 24),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z997,(R (R (R Z5313 u22 22) u84 84) u87 87),Z997,Z997⟩,⟨(R u107 Z1815 107),Z5772,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2679 u84 84),(R Z7033 u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3510,(R Z7795 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1343 90),(R (R Z5428 u22 22) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R Z2020 u40 40) u47 47),Z6182,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2877,(R Z7343 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z282 78),(R Z4330 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1467,(R Z5547 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z6634,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R Z7488 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4568,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5705,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6850 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3312 u127 127),(R (R (R Z7677 u24 24) u40 40) u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z5333 u84 84) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1864,Z5798,Z1864,Z1864⟩,⟨Z2734,(R Z7114 u24 24),Z2734,Z2734⟩,⟨Z3581,(R (R Z7841 u40 40) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,(R (R Z5459 u22 22) u112 112),Z1361,Z1361⟩,⟨Z2081,Z6366,Z2081,Z2081⟩,⟨Z2893,(R Z7365 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4380 u87 87),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1519,(R (R Z5567 u87 87) u112 112),Z1519,Z1519⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z6742 u40 40),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨Z3091,(R (R Z7556 u40 40) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1674,Z5728,Z1674,Z1674⟩,⟨(R u113 Z2603 113),(R Z6880 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,(R Z7726 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1136,(R Z5363 u84 84),Z1136,Z1136⟩,⟨Z1884,Z5825,Z1884,Z1884⟩,⟨Z2769,(R Z7160 u40 40),Z2769,Z2769⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R Z5482 u22 22),Z1395,Z1395⟩,⟨Z2195,(R Z6446 u64 64),Z2195,Z2195⟩,⟨Z2963,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z492 78),Z4476,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1555 78),(R Z5658 u112 112),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u49 Z2496 49),(R Z6792 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3137 109),(R Z7604 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z953,Z4668,Z953,Z953⟩,⟨Z1768,Z5754,Z1768,Z1768⟩,⟨Z2650,(R Z6972 u24 24),Z2650,Z2650⟩,⟨Z3432,(R Z7757 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z1165,(R Z5383 u84 84),Z1165,Z1165⟩,⟨Z1939,(R Z5854 u112 112),Z1939,Z1939⟩,⟨Z2787,(R Z7297 u16 16),Z2787,Z2787⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1287 90),(R (R Z5409 u84 84) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1982,Z6058,Z1982,Z1982⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7326 u16 16) u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4292 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u12 Z1423 12),(R Z5533 u87 87),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2238 107),(R Z6566 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z7450,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4540,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u63 Z1587 63),Z5683,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2523 49),(R Z6827 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3210 u110 110),(R Z7656 u24 24),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z1004,(R (R Z5318 u22 22) u84 84),Z1004,Z1004⟩,⟨(R u107 Z1828 107),Z5777,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R Z7060 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3522,(R Z7804 u40 40),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1347 90),(R Z5445 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2025,(R (R Z6246 u16 16) u24 24),Z2025,Z2025⟩,⟨Z2881,(R Z7353 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R Z296 u72 72),(R Z4338 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1473,(R Z5553 u87 87),Z1473,Z1473⟩,⟨(R u107 Z2271 107),(R Z6662 u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z7507 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),Z4574,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1658,Z5711,Z1658,Z1658⟩,⟨(R u113 Z2555 113),Z6860,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3316 u112 112),(R (R Z7681 u24 24) u64 64),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z5337 u84 84) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1870,Z5803,Z1870,Z1870⟩,⟨Z2746,Z7125,Z2746,Z2746⟩,⟨Z3599,(R Z7848 u64 64),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,(R Z5465 u22 22),Z1369,Z1369⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6398 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u113 Z2924 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4396 u87 87),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5574 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2334 45),(R Z6763 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3097,(R Z7569 u24 24),Z3097,Z3097⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4625,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5734,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6917 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3378,(R Z7735 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z1142,(R (R Z5368 u84 84) u112 112),Z1142,Z1142⟩,⟨Z1888,(R Z5830 u112 112),Z1888,Z1888⟩,⟨Z2773,(R (R Z7176 u16 16) u24 24),Z2773,Z2773⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4256 u22 22) u84 84),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1400,(R Z5497 u22 22),Z1400,Z1400⟩,⟨(R Z2204 u110 110),(R Z6466 u24 24),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2972 u26 26),(R (R Z7396 u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4488,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u78 Z1559 78),Z5663,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2507 113),Z6796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3151 109),(R Z7618 u40 40),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z959,Z4684,Z959,Z959⟩,⟨Z1772,Z5758,Z1772,Z1772⟩,⟨Z2654,(R Z6980 u24 24),Z2654,Z2654⟩,⟨Z3439,(R Z7767 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R Z1173 u24 24),(R Z5388 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,Z5860,Z1953,Z1953⟩,⟨(R u63 Z2801 63),(R Z7304 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1335 90),(R Z5415 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z1991 u110 110),(R Z6078 u40 40),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2868,(R (R Z7334 u16 16) u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z233 65),(R Z4300 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1433 12),(R Z5538 u87 87),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2242,Z6582,Z2242,Z2242⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7460 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4554,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u79 Z1610 79),(R Z5693 u112 112),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2527 49),(R Z6838 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7666 u24 24) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1042,(R (R Z5323 u22 22) u84 84),Z1042,Z1042⟩,⟨Z1847,Z5783,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7081 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3555,(R Z7816 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1351 90),(R (R Z5449 u22 22) u112 112),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨Z2885,(R Z7357 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4350 u22 22) u112 112),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1503,(R Z5557 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z6686 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3079,Z7522,Z3079,Z3079⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z4580,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1665,Z5715,Z1665,Z1665⟩,⟨Z2574,Z6865,Z2574,Z2574⟩,⟨Z3321,(R (R Z7687 u24 24) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1125,(R Z5354 u84 84),Z1125,Z1125⟩,⟨Z1876,(R Z5809 u112 112),Z1876,Z1876⟩,⟨(R Z2756 u22 22),Z7134,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1387,(R Z5469 u22 22),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6414,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7375 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4406 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1547,(R (R Z5579 u87 87) u112 112),Z1547,Z1547⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6773 u16 16) u40 40),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3101,Z7583,Z3101,Z3101⟩⟩,⟨⟨(R Z906 u22 22),(R Z4632 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5741,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R Z6923 u16 16),Z2626,Z2626⟩,⟨Z3393,Z7739,Z3393,Z3393⟩⟩,⟨⟨Z1146,(R Z5373 u84 84),Z1146,Z1146⟩,⟨(R u45 Z1898 45),(R Z5838 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2778,(R Z7229 u24 24),Z2778,Z2778⟩,Z3654⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4267 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1407,(R Z5503 u22 22),Z1407,Z1407⟩,⟨(R u43 Z2214 43),(R Z6486 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2979 90),Z7402,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4500,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u90 Z1563 90),(R Z5667 u112 112),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2511 113),Z6804,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3176,(R Z7635 u24 24),Z3176,Z3176⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4698 u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1778,(R Z5763 u112 112),Z1778,Z1778⟩,⟨Z2665,Z6992,Z2665,Z2665⟩,⟨Z3491,(R Z7776 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z5394 u84 84),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z1964 u40 40),Z5869,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u63 Z2807 63),(R Z7309 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1276 u26 26),(R Z5400 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1970,(R Z6006 u40 40),Z1970,Z1970⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7318 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4274 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1412,(R Z5524 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z6526,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R Z7422 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4518,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1574,Z5674,Z1574,Z1574⟩,⟨(R u113 Z2516 113),(R Z6819 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3186,(R (R Z7646 u24 24) u40 40),Z3186,Z3186⟩⟩,⟨⟨Z991,Z4714,Z991,Z991⟩,⟨Z1784,(R Z5769 u112 112),Z1784,Z1784⟩,⟨(R Z2676 u84 84),(R Z7015 u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3500,(R (R Z7786 u40 40) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R u90 Z1340 90),(R (R Z5425 u22 22) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2015,Z6118,Z2015,Z2015⟩,⟨Z2874,(R (R Z7340 u16 16) u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z260 8),(R Z4326 u22 22),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1452 90),(R Z5544 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2247 43),(R Z6598 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R Z7482 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z711 78),Z4559,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5700 u112 112),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6845,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3305,(R (R Z7673 u24 24) u40 40),Z3305,Z3305⟩⟩,⟨⟨Z1076,(R (R Z5330 u84 84) u87 87),Z1076,Z1076⟩,⟨(R Z1859 u40 40),Z5793,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2725 113),(R Z7110 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3572,(R Z7832 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1358 90),(R Z5455 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2048 u111 111),(R Z6346 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2890,(R Z7362 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u79 Z344 79),(R Z4359 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1515 u77 77),(R Z5563 u87 87),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u109 Z2322 109),Z6722,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,Z7534,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1671,Z5722,Z1671,Z1671⟩,⟨(R u49 Z2588 49),(R Z6872 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3327,(R Z7704 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1133,(R Z5359 u84 84),Z1133,Z1133⟩,⟨Z1881,(R Z5818 u112 112),Z1881,Z1881⟩,⟨Z2762,(R Z7146 u40 40),Z2762,Z2762⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1392,(R Z5478 u22 22),Z1392,Z1392⟩,⟨Z2176,Z6434,Z2176,Z2176⟩,⟨Z2952,(R (R Z7384 u16 16) u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z474 12),(R Z4416 u87 87),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u90 Z1552 90),Z5654,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u49 Z2491 49),(R Z6787 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7593,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z932 u84 84),Z4652,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z5748,Z1754,Z1754⟩,⟨Z2647,(R Z6945 u64 64),Z2647,Z2647⟩,⟨Z3412,Z7750,Z3412,Z3412⟩⟩,⟨⟨Z1162,(R Z5378 u84 84),Z1162,Z1162⟩,⟨(R u109 Z1930 109),Z5847,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2783,(R Z7286 u64 64),Z2783,Z2783⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1283 90),(R Z5405 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7322 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4284 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1420,(R Z5529 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2232 107),(R Z6546 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2991 90),(R Z7443 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u12 Z573 12),Z4532,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u63 Z1581 63),Z5678,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2520 113),(R (R Z6823 u24 24) u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3207 u110 110),(R (R Z7651 u24 24) u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z998,(R (R Z5315 u22 22) u84 84),Z998,Z998⟩,⟨(R u107 Z1818 107),(R Z5774 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2680 u84 84),(R Z7035 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3517,(R Z7796 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1344 90),(R (R Z5429 u22 22) u87 87),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z6186 u24 24),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2878,(R Z7344 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z290 78),(R Z4331 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1468,(R Z5548 u87 87),Z1468,Z1468⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6646,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3054,(R Z7502 u24 24),Z3054,Z3054⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u110 110),(R Z4570 u112 112),(R (R u78 (R Z720 u77 77) 78) u110 110),(R (R u78 (R Z720 u77 77) 78) u110 110)⟩,⟨Z1653,Z5708,Z1653,Z1653⟩,⟨(R u113 Z2552 113),Z6852,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3313 u112 112) u127 127),(R Z7678 u24 24),(R (R Z3313 u112 112) u127 127),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z5334 u84 84) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1866,Z5799,Z1866,Z1866⟩,⟨Z2736,(R Z7116 u24 24),Z2736,Z2736⟩,⟨Z3582,(R (R Z7842 u40 40) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨Z1362,(R Z5460 u22 22),Z1362,Z1362⟩,⟨Z2087,Z6374,Z2087,Z2087⟩,⟨(R u49 Z2898 49),(R Z7366 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4384 u87 87),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1523,(R Z5569 u87 87),Z1523,Z1523⟩,⟨(R u45 Z2330 45),(R Z6747 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R Z7560 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1675,Z5729,Z1675,Z1675⟩,⟨(R u113 Z2604 113),(R Z6882 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z1137,(R Z5364 u84 84),Z1137,Z1137⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨Z2770,(R (R Z7162 u40 40) u64 64),Z2770,Z2770⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3918 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1397,(R (R Z5483 u22 22) u112 112),Z1397,Z1397⟩,⟨Z2201,(R Z6450 u24 24),Z2201,Z2201⟩,⟨(R Z2968 u26 26),(R (R Z7391 u16 16) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z4480,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1556 90),Z5659,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3139 109),(R Z7611 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z954,(R Z4676 u112 112),Z954,Z954⟩,⟨Z1769,Z5755,Z1769,Z1769⟩,⟨Z2651,(R Z6973 u24 24),Z2651,Z2651⟩,⟨Z3433,(R (R Z7758 u40 40) u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1166,(R (R Z5385 u84 84) u112 112),Z1166,Z1166⟩,⟨Z1943,(R Z5855 u112 112),Z1943,Z1943⟩,⟨(R u63 Z2795 63),(R Z7298 u16 16),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,(R (R Z5410 u84 84) u112 112),Z1292,Z1292⟩,⟨Z1985,Z6062,Z1985,Z1985⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7331 u16 16) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4294 u84 84) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1430 12),(R Z5534 u87 87),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2239 107),Z6570,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7452 u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4544,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u63 Z1590 63),Z5684,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2524 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3229 63),(R (R Z7659 u24 24) u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z1005,(R (R Z5319 u22 22) u84 84),Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R Z5779 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),(R (R Z7062 u16 16) u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3524,(R Z7805 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1348 90),(R Z5446 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2026,(R (R Z6270 u16 16) u40 40),Z2026,Z2026⟩,⟨Z2882,(R Z7354 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z300,(R Z4344 u22 22),Z300,Z300⟩,⟨Z1474,(R (R Z5554 u87 87) u112 112),Z1474,Z1474⟩,⟨(R u107 Z2276 107),(R (R Z6669 u40 40) u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3075 u64 64),(R Z7508 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),Z4575,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1659,(R Z5712 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z6861,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,(R Z7682 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z1122,(R (R Z5338 u84 84) u87 87),Z1122,Z1122⟩,⟨Z1873,Z5805,Z1873,Z1873⟩,⟨Z2748,(R Z7127 u64 64),Z2748,Z2748⟩,⟨Z3601,(R Z7850 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,(R Z5466 u22 22),Z1371,Z1371⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6402 u24 24),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u113 Z2928 113),(R Z7372 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4400 u87 87),Z406,Z406⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5575 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),(R (R Z6767 u16 16) u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3098,(R Z7570 u24 24),Z3098,Z3098⟩⟩,⟨⟨Z883,Z4626,Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5738 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6918 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3380,Z7736,Z3380,Z3380⟩⟩,⟨⟨Z1143,(R Z5369 u84 84),Z1143,Z1143⟩,⟨Z1889,Z5832,Z1889,Z1889⟩,⟨Z2774,(R Z7180 u16 16),Z2774,Z2774⟩,Z3649⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4258 u84 84) u87 87),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1401,(R (R Z5499 u22 22) u112 112),Z1401,Z1401⟩,⟨(R Z2206 u110 110),(R (R Z6470 u24 24) u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2973,(R (R Z7397 u16 16) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u90 Z505 90),Z4492,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1560,Z5664,Z1560,Z1560⟩,⟨(R u113 Z2508 113),(R Z6800 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3153 u127 127),(R (R Z7622 u40 40) u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z960,Z4688,Z960,Z960⟩,⟨Z1773,Z5759,Z1773,Z1773⟩,⟨Z2659,(R (R Z6981 u24 24) u64 64),Z2659,Z2659⟩,⟨Z3447,(R Z7768 u64 64),Z3447,Z3447⟩⟩,⟨⟨Z1242,(R Z5391 u84 84),Z1242,Z1242⟩,⟨Z1960,(R Z5863 u112 112),Z1960,Z1960⟩,⟨(R u63 Z2802 63),(R (R Z7306 u16 16) u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1336 90),(R (R Z5419 u22 22) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z1993 u110 110),Z6082,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2869,(R (R Z7336 u16 16) u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1435 u26 26),(R Z5539 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2243 43),Z6586,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7467 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u45 Z638 45),Z4555,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5694,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7667 u24 24) u40 40),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z5324 u22 22) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1851,Z5784,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7092,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3557,(R (R Z7822 u40 40) u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1353 90),(R Z5450 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2043 u111 111),(R Z6302 u24 24),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2886,(R Z7358 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4351 u22 22) u112 112),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1505,(R Z5559 u87 87),Z1505,Z1505⟩,⟨(R u45 Z2306 45),Z6694,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z7526,Z3080,Z3080⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z4584,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1666,Z5718,Z1666,Z1666⟩,⟨Z2575,(R Z6868 u64 64),Z2575,Z2575⟩,⟨Z3322,Z7688,Z3322,Z3322⟩⟩,⟨⟨Z1127,(R Z5355 u84 84),Z1127,Z1127⟩,⟨Z1877,Z5811,Z1877,Z1877⟩,⟨(R Z2757 u22 22),Z7135,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,(R Z5470 u22 22),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6418,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R (R Z7376 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4408 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1548 78),(R Z5581 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6778 u16 16) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3102,(R Z7587 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R Z907 u26 26),Z4636,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z6924 u16 16),Z2628,Z2628⟩,⟨Z3394,(R Z7740 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z1147,(R Z5374 u84 84),Z1147,Z1147⟩,⟨Z1913,Z5839,Z1913,Z1913⟩,⟨Z2779,(R (R Z7232 u24 24) u40 40),Z2779,Z2779⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4268 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1408,(R Z5506 u22 22),Z1408,Z1408⟩,⟨(R u43 Z2222 43),(R (R Z6490 u24 24) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2982 90),(R Z7405 u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4504,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5668,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2512 113),(R Z6805 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),(R (R Z7642 u24 24) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4700 u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1779,Z5764,Z1779,Z1779⟩,⟨Z2666,(R Z7000 u64 64),Z2666,Z2666⟩,⟨Z3493,(R Z7781 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5395 u84 84),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R Z1965 u40 40),Z5978,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2810,(R Z7311 u16 16),Z2810,Z2810⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35867 ok35867)
