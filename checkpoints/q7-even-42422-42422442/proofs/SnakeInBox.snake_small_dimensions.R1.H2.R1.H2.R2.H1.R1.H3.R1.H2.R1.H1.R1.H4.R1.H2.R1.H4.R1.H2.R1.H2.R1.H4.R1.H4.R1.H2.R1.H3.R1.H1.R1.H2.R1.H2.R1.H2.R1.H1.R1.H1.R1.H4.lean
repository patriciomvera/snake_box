import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s23056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536971112478) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 7600959380553625829434) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 846754799298052110) (lf 15772278987) (lf 15772278987)) (lf 16846250155)) (node (node (lf 6198790635083801870468) (lf 900803498022076440) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8855301943827363070096) (lf 116008409137172) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085573265) (lf 9003083046053221351444) (lf 123709085573265) (lf 123709085573265)) (lf 16175145169)) (node (node (lf 10671562903) (lf 9150296712871999160344) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648939) (lf 936823494652559368) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711950553) (lf 7010609516003201613862) (lf 16711950553) (lf 16711950553)) (lf 17114734785)) (node (node (lf 352291) (lf 113260301500446) (lf 352291) (lf 352291)) (node (lf 12953559217) (lf 792714901499052044) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 8707718990081450033212) (lf 1925283) (lf 1925283)) (lf 3490127))) (node (node (node (lf 1597587) (lf 131954482479150) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 116561118134336) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 7010609502809062080526) (lf 130306960629957) (lf 130306960629957)) (lf 1067481769849749676)) (node (node (lf 1206988890263601156) (lf 927833891879370792) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3422855189) (lf 134154579509284) (lf 3422855189) (lf 3422855189)) (node (lf 1728659) (lf 1044928579017981988) (lf 1728659) (lf 1728659)) (lf 136355885498596)) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 1062924286098178056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 9002803834970951778346) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 1035927981061849222) (lf 100066832859176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 134148203511820) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 8707800055974254477374) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 107762072748165) (lf 1008913531800387648) (lf 107762072748165) (lf 107762072748165)) (node (lf 34637770743847) (lf 123159530176596) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967755) (lf 792714901499183124) (lf 131405666967755) (lf 131405666967755)) (lf 1080995317913796814)) (node (node (lf 927820697673220230) (lf 12483428410) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841239) (lf 1004410480854859824) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 1098976173398310948) (lf 729111) (lf 729111)) (lf 16712130805)) (node (node (lf 1548437) (lf 123155503644696) (lf 1548437) (lf 1548437)) (node (lf 69823350956087) (lf 8781415865796572561416) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 9003074050948594499626) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 7046766629) (lf 123156577386536) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 855780690384781324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908841) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 1144026468625399884) (lf 40133852209157) (lf 40133852209157)) (node (lf 62125695688745) (lf 122607358050316) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 7010555462912068419604) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 1008918476381487180) (lf 12013707411) (lf 12013707411)) (node (lf 532521) (lf 1044957721713770556) (lf 532521) (lf 532521)) (node (lf 2023623) (lf 1098986069003108388) (lf 2023623) (lf 2023623)) (lf 14093884496544365527102)) (node (node (lf 1302681) (lf 7084369466302363254814) (lf 1302681) (lf 1302681)) (node (lf 140200551833759) (lf 8781505937789120135176) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 7674728336952530599984) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491)) (node (node (lf 1400875) (lf 1080976068271767598) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1062953972912341004) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803241) (lf 878307490654584856)))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 7600959383852160712768) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 1071934784022020110) (lf 59928820162629) (lf 59928820162629)) (lf 110016382146554406048989228)) (node (node (lf 7379454317793767399558) (lf 1080947483117223960) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 133603213631667) (lf 116009885581348) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556881) (lf 855775192826560548) (lf 123709085556881) (lf 123709085556881)) (lf 8892402629997261095088)) (node (node (lf 12282159251) (lf 7527028270378879615000) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 6936615357632695353352) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711884953) (lf 8781496947082539794470) (lf 16711884953) (lf 16711884953)) (lf 139654621692096)) (node (node (lf 3020234789) (lf 136350046027806) (lf 3020234789) (lf 3020234789)) (node (lf 565315) (lf 1098959680723648524) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8560226102284798001212) (lf 7315726437) (lf 7315726437)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 139651063988270) (lf 1409359877) (lf 1409359877)) (node (lf 129754989961386) (lf 131954281152576) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062970472298815690) (lf 8781496933888400261134) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69826572574767)) (node (node (lf 9887797121270128132100) (lf 1144006673993547816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499733) (lf 1004407181648838694) (lf 499733) (lf 499733)) (node (lf 102762089264516544363790356) (lf 801737494051029028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800691)) (node (node (lf 1302683) (lf 9150449835259330035736) (lf 1302683) (lf 1302683)) (node (lf 4094124077) (lf 6936723444023752441864) (lf 4094124077) (lf 4094124077)) (node (lf 2056403) (lf 7674692304856976687146) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 22542605918217) (lf 7600923341861002149928) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1062940778772611084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8781587035567761784900) (lf 7047274535) (lf 7047274535)) (lf 3342703))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585067) (lf 122604673597448) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717255) (lf 882786895388770324) (lf 131405532717255) (lf 131405532717255)) (lf 1974385)) (node (node (lf 9731956873) (lf 1008911879311720512) (lf 9731956873) (lf 9731956873)) (node (lf 135802505322663) (lf 1062965522348212272) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 1044938474622779428) (lf 974871) (lf 974871)) (lf 16712016089)) (node (node (lf 120958896783508) (lf 756691601904173086) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148527) (lf 7674638242969750470664) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 8781451916583824146480) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 57727649128457) (lf 837769590141796398) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 1062946276330831884) (lf 57729259970569) (lf 57729259970569)) (lf 108807751488355205487820840) (lf 3539327))) (node (node (node (lf 9740205152083657170950) (lf 1117015865977405536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446953) (lf 122608297689100) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 7010564470111323176980) (lf 53331750395977) (lf 53331750395977)) (lf 16175194349)) (node (node (lf 1220629) (lf 1080977169931173966) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 1044957721847988286) (lf 991273) (lf 991273)) (node (lf 1777753) (lf 1098992666072973348) (lf 1777753) (lf 1777753)) (lf 17114816751)) (node (node (lf 12953313433) (lf 9371783745845017919518) (lf 12953313433) (lf 12953313433)) (node (lf 1144019871287656606) (lf 8707800026287440527368) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 8707800048277673082928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 129205167038635) (lf 1080987063388209198) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 1098986069003108364) (lf 128107132035209) (lf 128107132035209)) (lf 8855486620552901755048) (lf 1080971123154092056)))) (node (node (node (node (lf 1138823) (lf 13087604776) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 9371846814931498893376) (lf 59927477755949) (lf 59927477755949)) (node (lf 59929625468941) (lf 8781415869095107444750) (lf 59929625468941) (lf 59929625468941)) (lf 132507057823949)) (node (node (lf 2885787659) (lf 918821195066474526) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 116010422517796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8855446076609906966728) (lf 1062940778772611108) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16577880243)) (node (node (lf 6715326495144419672198) (lf 864774695634190360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610987) (lf 747672307484622856) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 8707745999584586399782) (lf 1007691) (lf 1007691)) (lf 136355549806784)) (node (node (lf 88859811084653856798556166) (lf 864783491727212584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 97859890610188) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8707908141265799938108) (lf 7315693637) (lf 7315693637)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349391) (lf 8855392028460266979400) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 9002893891570336563214) (lf 61028331806735) (lf 61028331806735)) (lf 69826438094895)) (node (node (lf 43432789794823) (lf 1179694) (lf 43432789794823) (lf 43432789794823)) (node (lf 958485) (lf 1004407181917274154) (lf 958485) (lf 958485)) (node (lf 134705007206597) (lf 936845484885409828) (lf 134705007206597) (lf 134705007206597)) (lf 16712130791)) (node (node (lf 10671579283) (lf 109961363914776) (lf 10671579283) (lf 10671579283)) (node (lf 105565801365676) (lf 8707610875103090622472) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056347) (lf 8707718980185845383210) (lf 2056347) (lf 2056347)) (lf 3293455)) (node (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 855777391849848844) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8781695128555888640080) (lf 15638257863) (lf 15638257863)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 950362884595482632) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 1071938082556903444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913489)) (node (node (lf 14026940559) (lf 1144019868133081152) (lf 14026940559) (lf 14026940559)) (node (lf 1107986125593821334) (lf 1098994319367241776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023641) (lf 882809985133166628) (lf 2023641) (lf 2023641)) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 92369580261406) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705583) (lf 7231970428395444469768) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 8560136023695180660784) (lf 1827023) (lf 1827023)) (lf 3309863)) (node (node (lf 128104447402121) (lf 864793387331960878) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754491495030974873608) (lf 855787287454646284) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 132506789404841) (lf 107215269789760))) (node (node (node (lf 92919001325703) (lf 1144046259834699888) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030833321) (lf 129757338238988) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540220488) (lf 7674692292762348781588) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16175194321)) (node (node (lf 10268876933) (lf 1080987065535823968) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 1062965523690389572) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1071986461069115428) (lf 6510288969) (lf 6510288969)) (lf 17114718399)) (node (node (lf 1843353) (lf 9371810767442782191646) (lf 1843353) (lf 1843353)) (node (lf 35738356260913) (lf 747675606019325964) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 8781695110963702595632) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 1053944578863022218) (lf 9150449851752004452406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 1062977062656868364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960491) (lf 1144021517937393688)))) (node (node (node (node (lf 1204363) (lf 107215269134382) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 8560081961807954444302) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152652)) (node (node (lf 13624270987) (lf 92368640786472) (lf 13624270987) (lf 13624270987)) (node (lf 499763) (lf 122608297689124) (lf 499763) (lf 499763)) (node (lf 696403) (lf 846770192460890148) (lf 696403) (lf 696403)) (lf 8121131093)) (node (node (lf 10268893333) (lf 8264961083723387158552) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 855758700152127496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810643) (lf 6567833617236861780010) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 127005875298439) (lf 1144006672784932904) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 114354578292748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7674728344649111994430) (lf 6778560549) (lf 6778560549)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 1080971125435793466) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 131955086458956) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 9002947934765865107470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735759)) (node (node (lf 113809185431687) (lf 918834389206007862) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852040213) (lf 950362887279837232) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406036) (lf 846774590507466788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 12550627467) (lf 8265069170114444247064) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 7010528434717234380808) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 8560172049193664806954) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 3288670245) (lf 113260972589096) (lf 3288670245) (lf 3288670245)) (node (lf 13490512007) (lf 1071950177184858124) (lf 13490512007) (lf 13490512007)) (lf 16040911015) (lf 3187075))) (node (node (node (lf 11208417415) (lf 927853686511222860) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 14160265228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 6936741465019331723284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695729)) (node (node (lf 114910844559497) (lf 1080973871396290632) (lf 114910844559497) (lf 114910844559497)) (node (lf 450601) (lf 1004407183125233724) (lf 450601) (lf 450601)) (node (lf 1728663) (lf 936856480001851428) (lf 1728663) (lf 1728663)) (lf 16846250171)) (node (node (lf 10671546511) (lf 900806791724908574) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672799) (lf 8781496930589865377800) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 7674701315354766327856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522863)) (node (node (lf 1044931881915957384) (lf 12885426222) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 1062952873400696844) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388457) (lf 139651064135806))) (node (node (node (lf 92919001391241) (lf 756688309945958424) (lf 92919001391241) (lf 92919001391241)) (node (lf 864788446778294416) (lf 1004399483456716814) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858316945) (lf 8707800032884510294036) (lf 114912858316945) (lf 114912858316945)) (lf 132507057856689)) (node (node (lf 1237015) (lf 16644178040) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 792708304429219848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 8560054953404329705510) (lf 14564368585) (lf 14564368585)) (lf 17114800369)) (node (node (lf 12953264273) (lf 9371846796239801221150) (lf 12953264273) (lf 12953264273)) (node (lf 12953575613) (lf 1062927584632881164) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 9002857882564526833714) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 26941055131661) (lf 139650191573046) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 8707529813608332689422) (lf 5302231115) (lf 5302231115)) (lf 15906726059) (lf 878301993499017246))))) (node (node (node (node (node (lf 90117) (lf 1080971123556745246) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 8855337977568157040698) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 855761998687010830) (lf 13893197963) (lf 13893197963)) (lf 15772246187)) (node (node (lf 7379382255801213173892) (lf 918817896531591192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 950352989795991572) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 765703198936973348) (lf 132505178595473) (lf 132505178595473)) (lf 16175145137)) (node (node (lf 10268893319) (lf 86871619387416) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 1062924286097981448) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 7674692302657953431590) (lf 15101272217) (lf 15101272217)) (lf 16712081633)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 846758097832804364) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 7674728343549600366652) (lf 1990851) (lf 1990851)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 136352529055790) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365905588394) (lf 8855446067257749012544) (lf 103365905588394) (lf 103365905588394)) (node (lf 8707854109071898132676) (lf 7674692289463813898254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080994217999302828)) (node (node (lf 1207006482449645572) (lf 1008898685172187176) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7852154917) (lf 134155384815652) (lf 7852154917) (lf 7852154917)) (node (lf 1744981) (lf 1062942977795899428) (lf 1744981) (lf 1744981)) (lf 136355885498580)) (node (node (lf 1269787) (lf 7379562404179991855128) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1071931485487136776) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 8707664936990316838954) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 792724797103849484) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 9003056047545201262654) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1080971125838446656) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 131955623329876) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 801722100888141844) (lf 114912858300559) (lf 114912858300559)) (lf 1144046262788374734)) (node (node (lf 927828394321764490) (lf 900825488254632000) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322675) (lf 950373882396278832) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 855787287454646308) (lf 778263) (lf 778263)) (lf 16712130793)) (node (node (lf 1810581) (lf 131951596797976) (lf 1810581) (lf 1810581)) (node (lf 35738356146207) (lf 6936768480020026228744) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810645) (lf 7674647272159237783600) (lf 1810645) (lf 1810645)) (lf 3195173)) (node (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 882802288551657484) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 13826023502) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 116010422517772) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 7674638249566820237332) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488242360368)) (node (node (lf 12013723795) (lf 1080976070419546188) (lf 12013723795) (lf 12013723795)) (node (lf 532505) (lf 1062965523153518652) (lf 532505) (lf 532505)) (node (lf 1630359) (lf 1044949469739221028) (lf 1630359) (lf 1630359)) (lf 14093884494345342271550)) (node (node (lf 1302673) (lf 9371765731446508404766) (lf 1302673) (lf 1302673)) (node (lf 864796144299327646) (lf 7674728314962298044424) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843421) (lf 8560172052492199690288) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 32438747504683) (lf 13690830894) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 1071961172301299724) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185) (lf 900827138058944536)))) (node (node (node (node (lf 1138821) (lf 1144021518340046878) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 8265042170506912530496) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 6936723447322287325198) (lf 44535388872717) (lf 44535388872717)) (lf 132507057873101)) (node (node (lf 7379454317793767399556) (lf 10201727000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 133602945163411) (lf 122606955348004) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579089) (lf 882796790993436708) (lf 132505178579089) (lf 132505178579089)) (lf 16577896691)) (node (node (lf 10671546503) (lf 9150341748868272947224) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 8781289765007005958152) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 8560145025396877279270) (lf 761931) (lf 761931)) (lf 139654621561024)) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 91262015537164) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8707800054874742849596) (lf 7852597349) (lf 7852597349)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 878307492667850806) (lf 2483101701) (lf 2483101701)) (node (lf 129754989985965) (lf 136352327729216) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062970472097464516) (lf 8781505941087655018510) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856700463)) (node (node (lf 1207006484530044932) (lf 11543904300) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 958525) (lf 1004399485335765034) (lf 958525) (lf 958525)) (node (lf 102762974726248130400632852) (lf 846773490995822628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631)) (node (node (lf 1269907) (lf 105563317338136) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 7010510420318724866056) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 8560136020396645777450) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 57727112241189) (lf 8265006128515753967656) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 792726996127137804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 9002947964452679057476) (lf 7449927719) (lf 7449927719)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 1144021520621748288) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 950350789967396872) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 936830091722522644) (lf 113813078204559) (lf 113813078204559)) (lf 62129856946281)) (node (node (lf 97316511015049) (lf 1080969473349779520) (lf 97316511015049) (lf 97316511015049)) (node (lf 855784546461073558) (lf 1062972119417978928) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 1062952873400696868) (lf 1777875) (lf 1777875)) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 7084306415907579953182) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 8560081958509419560968) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 9002812845468741419056) (lf 1040479) (lf 1040479)) (lf 3162407)) (node (node (lf 7046766601) (lf 864791188308672558) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 1071953475719790604) (lf 57729796874249) (lf 57729796874249)) (lf 108807456308923179341512744) (lf 107213658325027))) (node (node (node (lf 9740205152083657170948) (lf 15033983072) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11215908654132681343016) (lf 116011630624780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62127843418185) (lf 7674647256766074994708) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107185)) (node (node (lf 5704458261) (lf 1117005966950203470) (lf 5704458261) (lf 5704458261)) (node (lf 991257) (lf 1071979319612260414) (lf 991257) (lf 991257)) (node (lf 6510288981) (lf 1062977062656868388) (lf 6510288981) (lf 6510288981)) (lf 17114816703)) (node (node (lf 12953313425) (lf 7379562407478526738462) (lf 12953313425) (lf 12953313425)) (node (lf 1144019321196298398) (lf 8707908112678497615880) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892581) (lf 8781587024572645507120) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 837764100167843978) (lf 15033172014) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 1044949469739221004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579047833768) (lf 1116999920173121560)))) (node (node (node (node (lf 1204359) (lf 1144021519011135528) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 8265060184905422045248) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 6936768483318561112078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057823917)) (node (node (lf 2885804043) (lf 1008893187614048286) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177395601554) (lf 122607492284452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906966672) (lf 1071947978161569828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16846315699)) (node (node (lf 1253401) (lf 10200924184) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 765686706262540296) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 8560226090190170095654) (lf 614427) (lf 614427)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 927833887449923624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 103358119837708) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 8781695117560772362300) (lf 7315693605) (lf 7315693605)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 878307492936286266) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 123158724870216) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 8560226076996030562318) (lf 61028197556239) (lf 61028197556239)) (lf 110620845065368920025317422)) (node (node (lf 43433863667727) (lf 139647641436206) (lf 43433863667727) (lf 43433863667727)) (node (lf 4093943829) (lf 1062972119015325738) (lf 4093943829) (lf 4093943829)) (node (lf 134704470204565) (lf 1044931877552914468) (lf 134704470204565) (lf 134704470204565)) (lf 16712130743)) (node (node (lf 10671579275) (lf 7600977376260437671960) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 8781397851398063046664) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 8781505956480817807402) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 2751782921) (lf 109962437656616) (lf 2751782921) (lf 2751782921)) (node (lf 5302198343) (lf 936842186350477324) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 8781713142954398154832) (lf 15638257831) (lf 15638257831)) (lf 3506545))) (node (node (node (lf 10134610055) (lf 1008916280780783688) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 1004406080123928584) (lf 61027123585039) (lf 61027123585039)) (node (lf 8191291231262545068174) (lf 1098959680723779604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856913457)) (node (node (lf 114910844559503) (lf 918844284810657864) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974220062870) (lf 1062972119552196658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777815) (lf 1044939574134423588) (lf 1777815) (lf 1777815)) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 819741997224280094) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 7674692286165279014920) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 8707709976285125509168) (lf 2089183) (lf 2089183)) (lf 3326247)) (node (node (lf 128104984289417) (lf 1144016568389681198) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 882808885621522444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835915977) (lf 136352529252472))) (node (node (node (lf 92918464454789) (lf 16644333688) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751766673) (lf 134154579509260) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 8707709960891962720276) (lf 114912858317001) (lf 114912858317001)) (lf 16175194289)) (node (node (lf 14295441557) (lf 1117015862554853472) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 1062965524495695952) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 1099008059235991588) (lf 6510288921) (lf 6510288921)) (lf 140204578889967)) (node (node (lf 1581201) (lf 7600959365160463040542) (lf 1581201) (lf 1581201)) (node (lf 4362592305) (lf 765690004797243404) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 9003056039848619868208) (lf 1876131) (lf 1876131)) (lf 3408201)) (node (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1071986461069115404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235) (lf 756694358199435294)))) (node (node (node (node (lf 1335435) (lf 109964249595950) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 8265069192104676802624) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510062301381) (lf 8707655914397899292686) (lf 121510062301381) (lf 121510062301381)) (lf 1080994218402152620)) (node (node (lf 11476885643) (lf 864783497096069160) (lf 11476885643) (lf 11476885643)) (node (lf 417829) (lf 127558314950692) (lf 417829) (lf 417829)) (node (lf 1745107) (lf 855777391849848868) (lf 1745107) (lf 1745107)) (lf 136905641320661)) (node (node (lf 10268893321) (lf 9150404799263056248856) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 882780298319003656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810635) (lf 6936768498711723900970) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 819747502366670982) (lf 6863008542915004121128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 127550328438796) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 8560172060188781084734) (lf 15906709733) (lf 15906709733)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 1116999922454822970) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994319) (lf 116562057658446) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 8781695092272004923406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485263)) (node (node (lf 113810124972175) (lf 12214992950) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 1004406082808283184) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 855781789896425508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783927)) (node (node (lf 1269909) (lf 8855364980474223640600) (lf 1269909) (lf 1269909)) (node (lf 69823350956091) (lf 7231889363602151653384) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 8560226092389193351210) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 26940786647049) (lf 8265096200508301541416) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 1098971775351734284) (lf 15503843527) (lf 15503843527)) (lf 16577781927) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1080976073842098252) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 14965571596) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 7010528441314304147476) (lf 1712209) (lf 1712209)) (lf 62129722499121)) (node (node (lf 14027202705) (lf 1117002668415320136) (lf 14027202705) (lf 14027202705)) (node (lf 450585) (lf 950367286131720252) (lf 450585) (lf 450585)) (node (lf 1827015) (lf 1044942872669356068) (lf 1827015) (lf 1827015)) (lf 1144052310303654074)) (node (node (lf 12819095695) (lf 10603577374) (lf 12819095695) (lf 12819095695)) (node (lf 69823216607263) (lf 7231979435594699227144) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 8560145030894435418160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569)) (node (node (lf 127554691580040) (lf 1144019866924613678) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035271) (lf 1071960072789655564) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899561) (lf 878288798956634136))) (node (node (node (lf 110511187435657) (lf 83572547764248) (lf 110511187435657) (lf 110511187435657)) (node (lf 1080969475564863656) (lf 950363984509779982) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573321) (lf 9002947938064399990804) (lf 123709085573321) (lf 123709085573321)) (lf 16175177937)) (node (node (lf 2080579607) (lf 17046831230) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559987) (lf 846751500762972168) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885013) (lf 7010555472807673069606) (lf 16711885013) (lf 16711885013)) (lf 17114800353)) (node (node (lf 1008911880251703440) (lf 112160789856286) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953575601) (lf 1071934784021839884) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 8781505960878864318514) (lf 1892515) (lf 1892515)) (lf 3457357)) (node (node (lf 59926672416811) (lf 8265006138411358617658) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 747675606019506190) (lf 13893214411) (lf 13893214411)) (lf 16846282987) (lf 878304192522305566))))) (node (node (node (node (node (lf 90119) (lf 1116999920575774750) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 8855364999165921312826) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 882783596853886990) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613)) (node (node (lf 7379454313395251101828) (lf 927825095786348568) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3959873587) (lf 1004407180440879124) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 792724797103849508) (lf 132505178579145) (lf 132505178579145)) (lf 132506789224625)) (node (node (lf 12282175639) (lf 6715371531134182948888) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 639585916293333000) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 8560136018197622521894) (lf 16711885001) (lf 16711885001)) (lf 16712081601)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 1581233) (lf 882786895388639244) (lf 1581233) (lf 1581233)) (node (lf 8929278100447367282850) (lf 8560172059089269456956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211601))) (node (node (node (lf 1089541) (lf 1335342) (lf 1089541) (lf 1089541)) (node (lf 129754184655018) (lf 123158187999296) (lf 129754184655018) (lf 129754184655018)) (node (lf 990906280989769924) (lf 8560136005003482988558) (lf 990906280989769924) (lf 990906280989769924)) (lf 1957999)) (node (node (lf 9887797121270128132100) (lf 1080956279210246184) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154901) (lf 950356289538883622) (lf 7852154901) (lf 7852154901)) (node (lf 64327135043605) (lf 1071950177184858148) (lf 64327135043605) (lf 64327135043605)) (lf 134706416615636)) (node (node (lf 2080595987) (lf 7527136356769936703512) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 6272640657369000624136) (lf 4362575931) (lf 4362575931)) (node (lf 1826971) (lf 7010609518202224869418) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 26940786663461) (lf 9371783751342576058408) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 846767993437601804) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 8560226106682844512324) (lf 16443547845) (lf 16443547845)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 1116999922857476160) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 136353669906516) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 846758097832935444) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788341966)) (node (node (lf 927828394321764486) (lf 918839886764146752) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617327796375) (lf 1044951123838697520) (lf 100617327796375) (lf 100617327796375)) (node (lf 974919) (lf 882808885621522468) (lf 974919) (lf 974919)) (lf 16712114409)) (node (node (lf 1810621) (lf 136349643374616) (lf 1810621) (lf 1810621)) (node (lf 69823350956079) (lf 7010555456314998652936) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810637) (lf 8560090987698906873904) (lf 1810637) (lf 1810637)) (lf 3227941)) (node (node (lf 3288670217) (lf 139649252048936) (lf 3288670217) (lf 3288670217)) (node (lf 57729796874309) (lf 936845484885409804) (lf 57729796874309) (lf 57729796874309)) (lf 66528037642281) (lf 3473791))) (node (node (node (lf 9740061028098481635332) (lf 1080980471888609364) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 116011093688332) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 9002803822876323872788) (lf 62127843434569) (lf 62127843434569)) (lf 13577312604388730732592)) (node (node (lf 12013756563) (lf 13691387980) (lf 12013756563) (lf 12013756563)) (node (lf 991297) (lf 1062972120223285308) (lf 991297) (lf 991297)) (node (lf 2023575) (lf 1062963868517138468) (lf 2023575) (lf 2023575)) (lf 115457101795695841518534718)) (node (node (lf 1581215) (lf 7084387480700872769566) (lf 1581215) (lf 1581215)) (node (lf 1144019871287689398) (lf 8707745983091911983112) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843417) (lf 8707746005082144538672) (lf 1843417) (lf 1843417)) (lf 3375425)) (node (node (lf 90068884478223274941366282) (lf 13825065006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 936856480001851404) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063176) (lf 918841536568459288)))) (node (node (node (node (lf 1204357) (lf 900827139132686376) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 8855337980866691924032) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 8781397854696597929998) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873069)) (node (node (lf 1138699) (lf 86871082647582) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 116010288283684) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 936839987327189028) (lf 123709085524113) (lf 123709085524113)) (lf 16846332147)) (node (node (lf 12282224791) (lf 92369177608216) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610995) (lf 9002650693891923230728) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007709) (lf 8781505954281794551846) (lf 1007709) (lf 1007709)) (lf 139654084690112)) (node (node (lf 1368103) (lf 819747494782418984) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 93461307228172) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8781587031169715273788) (lf 7047258181) (lf 7047258181)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 918841538581725238) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 139650862661696) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472298815684) (lf 8707745986390446866446) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 69826438324303)) (node (node (lf 1171471) (lf 105562780467246) (lf 1171471) (lf 1171471)) (node (lf 303125) (lf 950362886877184042) (lf 303125) (lf 303125)) (node (lf 119311307415701) (lf 855780690384781348) (lf 119311307415701) (lf 119311307415701)) (lf 16712130803)) (node (node (lf 1269899) (lf 7600959361861928157208) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 7674593206973476683784) (lf 12953559227) (lf 12953559227)) (node (lf 2056395) (lf 8707709972986590625834) (lf 2056395) (lf 2056395)) (lf 3211535)) (node (node (lf 3288670247) (lf 8855301938875533361192) (lf 3288670247) (lf 3288670247)) (node (lf 8412670170696942895236) (lf 801734195516096524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 8781713136357328388164) (lf 16040927463) (lf 16040927463)) (lf 3441009))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 950356287525617672) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 1044916484390027284) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946257)) (node (node (lf 114908697059465) (lf 1116998270368809024) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 1071972721602969648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827033) (lf 1071960072789655588) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 10551960965571011592206) (lf 7822176178857304195102) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 8707655911099364409352) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 7231970450385677025328) (lf 778271) (lf 778271)) (lf 3211559)) (node (node (lf 97318121824393) (lf 12214255662) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 1098975073886666764) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108807751456828358694338600) (lf 13086605347))) (node (node (node (lf 92918464454791) (lf 1144037463741677664) (lf 92918464454791) (lf 92918464454791)) (node (lf 11216124826914795126824) (lf 116012436029452) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192781) (lf 8707664924895688933396) (lf 62128917192781) (lf 62128917192781)) (lf 16175194345)) (node (node (lf 5704425477) (lf 13825605710) (lf 5704425477) (lf 5704425477)) (node (lf 4362412057) (lf 1099000917376532542) (lf 4362412057) (lf 4362412057)) (node (lf 5973385289) (lf 1071984262045827108) (lf 5973385289) (lf 5973385289)) (lf 17114783983)) (node (node (lf 1253521) (lf 8265006123018195828766) (lf 1253521) (lf 1253521)) (node (lf 1581121) (lf 8781695088973470040072) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9002947953457562779696) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 1053944578930204834) (lf 17046683694) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7969930299079227113608) (lf 1062963868517138444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052578913616040) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 8855355995265201438784) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 7231916388498450808846) (lf 114912724082885) (lf 114912724082885)) (lf 132507057627309)) (node (node (lf 10403045515) (lf 10604380190) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376418857106) (lf 116011093688356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855446076609906933904) (lf 792726996127137828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9224480056519836713138)) (node (node (lf 1677893641) (lf 1143997876691910680) (lf 1677893641) (lf 1677893641)) (node (lf 138001260109995) (lf 792708304429416456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 8707908129171172032550) (lf 1007643) (lf 1007643)) (lf 3293443)) (node (node (lf 100616656707719) (lf 1008898681950552104) (lf 100616656707719) (lf 100616656707719)) (node (lf 55530505183301) (lf 104457765683212) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 8781713131959281877052) (lf 7852564549) (lf 7852564549)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 900827140340645946) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994343) (lf 116561923440716) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 8707800029585975410702) (lf 61028197523471) (lf 61028197523471)) (lf 132507192090831)) (node (node (lf 9961593105863866925062) (lf 837769595913191478) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7852236837) (lf 1071979318270083114) (lf 7852236837) (lf 7852236837)) (node (lf 9003002018649834406084) (lf 1062946276330831908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783987)) (node (node (lf 12550660251) (lf 8855355973274968883224) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 6494019600652427411464) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 9002866885365735079978) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 7046766631) (lf 7600977385056530694184) (lf 7046766631) (lf 7046766631)) (node (lf 13893181639) (lf 1044928579017981964) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 8781713156148537688168) (lf 16577847527) (lf 16577847527)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 91277957880799342247591950) (lf 1044957718224109576) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781650092566125297806) (lf 6494019607249497178132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856716849)) (node (node (lf 11879456905) (lf 927851484065415240) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 1098994319501459506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1062953972912341028) (lf 1728711) (lf 1728711)) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 837756396002197534) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 8560136001704948105224) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 8781496952580097933360) (lf 1826975) (lf 1826975)) (lf 3162411)) (node (node (lf 96768366002312) (lf 900825483422728238) (lf 96768366002312) (lf 96768366002312)) (node (lf 99135754527527676485861384) (lf 936852081955274764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835915945) (lf 1335440))) (node (node (node (lf 110510650499205) (lf 16644595832) (lf 110510650499205) (lf 110510650499205)) (node (lf 132503030833297) (lf 950350790370050062) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 9002857866071852417044) (lf 123709085573325) (lf 123709085573325)) (lf 16175177961)) (node (node (lf 14295408773) (lf 15033565280) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 74769206706184) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 1099009158747635748) (lf 5973286937) (lf 5973286937)) (lf 140204578824383)) (node (node (lf 1843345) (lf 8265042151815214858270) (lf 1843345) (lf 1843345)) (node (lf 4362575921) (lf 792711602964119564) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 8781713125362212110384) (lf 1925351) (lf 1925351)) (lf 3424585)) (node (node (lf 26941055131685) (lf 113261912113206) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 1099008059235991564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846266603) (lf 878296495940796446)))) (node (node (node (node (lf 1597579) (lf 112163272884270) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 8855365002464456196160) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 8781442890692871716878) (lf 130306155323589) (lf 130306155323589)) (lf 8855504637150434525356)) (node (node (lf 13624500363) (lf 900812294115098664) (lf 13624500363) (lf 13624500363)) (node (lf 417813) (lf 129756532932644) (lf 417813) (lf 417813)) (node (lf 1728707) (lf 882798990016725028) (lf 1728707) (lf 1728707)) (lf 136905641205973)) (node (node (lf 14563877013) (lf 100065759117336) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 936823494652755976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056413) (lf 7010555475006696325162) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 1035927981128999074) (lf 7084369471799921393704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 129749620129804) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 8781532989073698357310) (lf 16443580645) (lf 16443580645)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 918841539252813888) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 123159127523406) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929432590) (lf 9003074035555431710734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 711647915559436422) (lf 1144014370574942262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228309031) (lf 1004407182319927344) (lf 4228309031) (lf 4228309031)) (node (lf 729159) (lf 936846584397053988) (lf 729159) (lf 729159)) (lf 16577781943)) (node (node (lf 1548443) (lf 113259898847256) (lf 1548443) (lf 1548443)) (node (lf 35738356211759) (lf 7674611221371986198536) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 8707800044979138199594) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 57727649128485) (lf 116559507521576) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 801737494051029004) (lf 13893165191) (lf 13893165191)) (lf 15503777959) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1117004870861127756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 122606955347980) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 9002776801278559600660) (lf 44535523156041) (lf 44535523156041)) (lf 62129454063665)) (node (node (lf 936845489248256136) (lf 13422952520) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 991287) (lf 1004410481660166204) (lf 991287) (lf 991287)) (node (lf 2023647) (lf 1062957271447273508) (lf 2023647) (lf 2023647)) (lf 2089087)) (node (node (lf 105014032031887) (lf 1144001175226794014) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866551) (lf 7674701293364533772296) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348696) (lf 8781505959779352690736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309873)) (node (node (lf 1044931881915957384) (lf 1144024264971190318) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 936853181466918924) (lf 128106595147913) (lf 128106595147913)) (lf 128108474212521) (lf 107212584632344))) (node (node (node (lf 110512261177481) (lf 837753103238774808) (lf 110512261177481) (lf 110512261177481)) (node (lf 1080969475564863632) (lf 1004407180038225934) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595529) (lf 8781713109969049321492) (lf 132505178595529) (lf 132505178595529)) (lf 16175177905)) (node (node (lf 3691241495) (lf 6198817661073102192664) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 855758700151930888) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 8560081975002093977638) (lf 14564368537) (lf 14564368537)) (lf 17114800321)) (node (node (lf 303139) (lf 8265069173412979130398) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 81366276538380) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 9002947954557074407474) (lf 1990891) (lf 1990891)) (lf 3359055)) (node (node (lf 33538124898341) (lf 105565599039546) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 765690004797423630) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 878307491057238046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10940039198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 123157785346106) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 1062927584633061390) (lf 1679437) (lf 1679437)) (lf 62129722466349)) (node (node (lf 7379454317793297612932) (lf 1008889889079164952) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102816619585683) (lf 122606686879780) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724066449) (lf 846767993437601828) (lf 114912724066449) (lf 114912724066449)) (lf 16174948529)) (node (node (lf 10671546515) (lf 7084306412609045069848) (lf 10671546515) (lf 10671546515)) (node (lf 103916399583387) (lf 6493893499862860808200) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 8707709970787567370278) (lf 14564270233) (lf 14564270233)) (lf 16175079617)) (node (node (lf 1466531) (lf 131951999451166) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 1062930883167813644) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8707746011679214305340) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 872488965) (lf 1597486) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025450) (lf 9371954901322555981888) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1062963875027697860) (lf 8707709957593427836942) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69826572574799)) (node (node (lf 1207006484530044938) (lf 11275468840) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 499749) (lf 1004399485067329574) (lf 499749) (lf 499749)) (node (lf 102762974726248130400632900) (lf 1098971775351734308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136355885383892)) (node (node (lf 3959676955) (lf 8265006119719660945432) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 6494001586253917896712) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728715) (lf 7231970447087142141994) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 2751782949) (lf 7527136365566029725736) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167502018) (lf 855775192826560524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 8707800059272789360708) (lf 7449944167) (lf 7449944167)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 34637770743823) (lf 131956428636256) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 855765297221894164) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758)) (node (node (lf 927828394254614662) (lf 927847086018904128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642742935) (lf 1044957720908464176) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 936852081955274788) (lf 581655) (lf 581655)) (lf 16712114393)) (node (node (lf 14832607381) (lf 139648178307096) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956063) (lf 7231916385199915925512) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 8707664940288851722288) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 7046832169) (lf 105564659515436) (lf 7046832169) (lf 7046832169)) (node (lf 44535120437257) (lf 1044931877552914444) (lf 44535120437257) (lf 44535120437257)) (lf 62129453998121) (lf 3506559))) (node (node (node (lf 9740205152082650513412) (lf 14228676692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446957) (lf 122608163454988) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 6936777493816350752788) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 1008919575893114958) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 335897) (lf 1098994320172548156) (lf 335897) (lf 335897)) (node (lf 9076798002143725928598) (lf 1071971067906097188) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816759)) (node (node (lf 1843359) (lf 102265185058846) (lf 1843359) (lf 1843359)) (node (lf 1144019871287689374) (lf 8560226073697495678984) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843409) (lf 8560226095687728234544) (lf 1843409) (lf 1843409)) (lf 3506497)) (node (node (lf 102815948431499) (lf 14227767342) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668971721) (lf 1062957271447273484) (lf 128107668971721) (lf 128107668971721)) (lf 9150666052579048063144) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 918841537642201128) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 109964048269376) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 6936741461720796839950) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029)) (node (node (lf 1006739467) (lf 864777999537930270) (lf 1006739467) (lf 1006739467)) (node (lf 837769598262853778) (lf 122607358050340) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178546321) (lf 1044926379994693668) (lf 132505178546321) (lf 132505178546321)) (lf 16443662515)) (node (node (lf 12282159239) (lf 94568200896536) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 7674512142180183867400) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 7674728331454972461094) (lf 761883) (lf 761883)) (lf 1144050660901912768)) (node (node (lf 88859811120685952419553314) (lf 837761893560336424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 96760244764684) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 9002947960054632546364) (lf 7047258149) (lf 7047258149)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 34637904994347) (lf 8855355999663247949896) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 8781532962685419290638) (lf 1695823) (lf 1695823)) (lf 69826438291535)) (node (node (lf 43432789794827) (lf 136349106503726) (lf 43432789794827) (lf 43432789794827)) (node (lf 958501) (lf 1004406082405629994) (lf 958501) (lf 958501)) (node (lf 134704738771093) (lf 882802288551657508) (lf 134704738771093) (lf 134704738771093)) (lf 17114800375)) (node (node (lf 1532059) (lf 8855337958876459368472) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 8560036922513145774088) (lf 12685107373) (lf 12685107373)) (node (lf 1663131) (lf 8781496949281563050026) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 26940786663433) (lf 9150449844055423057960) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 846770192460890124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 8707908152260916215888) (lf 16577798375) (lf 16577798375)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 927851487487967304) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 1004399483054063624) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 1062930883167944724) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946225)) (node (node (lf 11879456911) (lf 12886081600) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974220161174) (lf 1071979318672736304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777863) (lf 1098981670956531748) (lf 1777863) (lf 1777863)) (lf 8523833403)) (node (node (lf 10551960982613777399830) (lf 8264898036627138740254) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576082975) (lf 8781442887394336833544) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 7674692308155511570480) (lf 1843423) (lf 1843423)) (lf 3227943)) (node (node (lf 128104984289447) (lf 1144014369366392878) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 1062947375842476044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905372803303) (lf 107212585435160))) (node (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390276241) (lf 129756532932620) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192777) (lf 9002812830075578630164) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074417)) (node (node (lf 14295408787) (lf 14228258900) (lf 14295408787) (lf 14295408787)) (node (lf 8120705049) (lf 950373883738456132) (lf 8120705049) (lf 8120705049)) (node (lf 5973385241) (lf 1099005860212703268) (lf 5973385241) (lf 5973385241)) (lf 17114783935)) (node (node (lf 1581209) (lf 105563719991326) (lf 1581209) (lf 1581209)) (node (lf 4362592317) (lf 78067741605900) (lf 4362592317) (lf 4362592317)) (node (lf 1990885) (lf 8707908134668730171440) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 1053936882281627786) (lf 7084387493895012302902) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 1098992666072973324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 107214866432046) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 9150503900445091135552) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323595) (lf 7674638246268285353998) (lf 130306155323595) (lf 130306155323595)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 1144001176435408926) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 122608163455012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609772716176) (lf 801734195516096548) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007157)) (node (node (lf 10330573011789929414664) (lf 7084369463003828371480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010609527555859234970) (lf 846751500763168776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827037) (lf 8781695105466144456742) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 127005875314855) (lf 11274666024) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 107756703219724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9003074060844199149628) (lf 7852564517) (lf 7852564517)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 918841538850160698) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 123158993305676) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8781587005880947834894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192058063)) (node (node (lf 113809185431691) (lf 864791193677463606) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852236821) (lf 1004400585250062384) (lf 7852236821) (lf 7852236821)) (node (lf 8117540287063797563540) (lf 1098975073886666788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880247)) (node (node (lf 12550627475) (lf 112160387203096) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244527) (lf 6936741458422261956616) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 7674728333653995716650) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 57727112241161) (lf 8265069178910537269288) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1062942977795899404) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 9003083094431732973676) (lf 16040911047) (lf 16040911047)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1144024269602144328) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 116008409006092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 6567806583544469602324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695761)) (node (node (lf 14026940553) (lf 1008916277358231624) (lf 14026940553) (lf 14026940553)) (node (lf 532535) (lf 1099000916571226162) (lf 532535) (lf 532535)) (node (lf 2023635) (lf 1071961172301299748) (lf 2023635) (lf 2023635)) (lf 16846315707)) (node (node (lf 10671579279) (lf 864777994169073694) (lf 10671579279) (lf 10671579279)) (node (lf 69823216672815) (lf 8707709954294892953608) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 7231979457584931782704) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 127555161366694) (lf 1008911876090232878) (lf 127555161366694) (lf 127555161366694)) (node (lf 128106595147973) (lf 1044938474622779404) (lf 128106595147973) (lf 128106595147973)) (lf 128108608430249) (lf 1597584))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (node (lf 132503030800529) (lf 1004396184921784334) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595533) (lf 9002893894868871446548) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856721)) (node (node (lf 954846693886673028) (lf 16107307120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 765686706262343688) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 6936741474914936373286) (lf 15101272277) (lf 15101272277)) (lf 9408965512754617893054)) (node (node (lf 1843393) (lf 8855337962174994251806) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702576) (lf 846754799297871884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 8707709977384637136946) (lf 1990887) (lf 1990887)) (lf 3457353)) (node (node (lf 33538393350187) (lf 131953610063926) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 1099009158747635724) (lf 1663051) (lf 1663051)) (lf 15906726091) (lf 107212987285534)))) (node (node (node (node (lf 1335443) (lf 123158389325870) (lf 1335443) (lf 1335443)) (node (lf 130304812884139) (lf 113262583201856) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960662733) (lf 8781451897892126474254) (lf 130306960662733) (lf 130306960662733)) (lf 1080994218401956012)) (node (node (lf 909820593553129611) (lf 918826692624613416) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 958515) (lf 129757338239012) (lf 958515) (lf 958515)) (node (lf 1990867) (lf 936842186350477348) (lf 1990867) (lf 1990867)) (lf 1117027414004498644)) (node (node (lf 14563877001) (lf 7084387477402337886232) (lf 14563877001) (lf 14563877001)) (node (lf 9224218816401005428890) (lf 1044909887320260616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 8707655929791062081578) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 1035920284480454790) (lf 7600878305864728363048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 130849265975308) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8560226103384309628990) (lf 15638241477) (lf 15638241477)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 954870336271843392) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060943) (lf 139651802185806) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 765693303332306964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144046262788374758)) (node (node (lf 7600770206283894702214) (lf 864793392700719162) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 950367285326413872) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1062947375842476068) (lf 974937) (lf 974937)) (lf 2039929)) (node (node (lf 12684845205) (lf 116558433779736) (lf 12684845205) (lf 12684845205)) (node (lf 35738356211743) (lf 8560054936911655288840) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 8707908131370195288106) (lf 1843421) (lf 1843421)) (lf 3522847)) (node (node (lf 2751766537) (lf 8855446054063609479208) (lf 2751766537) (lf 2751766537)) (node (lf 15503777927) (lf 846773490995822604) (lf 15503777927) (lf 15503777927)) (lf 9076870068535266164902) (lf 3359103))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 116010288283660) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 6567833605142233874452) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 927853683088670796) (lf 10134659219) (lf 10134659219)) (node (lf 4362526745) (lf 1044951124644003900) (lf 4362526745) (lf 4362526745)) (node (lf 1826967) (lf 1071964470836232228) (lf 1826967) (lf 1826967)) (lf 14093884496544902398014)) (node (node (lf 8191210140077751713934) (lf 6863008537417445982238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 8560145008904202862600) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348688) (lf 9002866888664269963312) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 127555161366664) (lf 1008918473160097838) (lf 127555161366664) (lf 127555161366664)) (node (lf 128107132035269) (lf 1044939574134423564) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803273) (lf 878304192119652376))) (node (node (node (lf 110512261243017) (lf 864774701003046936) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564830864) (lf 1071979316391034894) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912858284177) (lf 9003074038853966594068) (lf 114912858284177) (lf 114912858284177)) (lf 132507057660081)) (node (node (lf 10268893331) (lf 8264852997332330070040) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 882780298318807048) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 8781442903887011250214) (lf 15101272265) (lf 15101272265)) (lf 17114734817)) (node (node (lf 319523) (lf 8855364983772758523934) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 765693303332175884) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 9003074055346641010738) (lf 1925315) (lf 1925315)) (lf 3457359)) (node (node (lf 24741897609229) (lf 9371810782835944980538) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 792711602964299790) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 900827138461597726))))))
set_option maxRecDepth 524288 in
private def p23056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ea0a7c54d029d3abe279855b8a8e156a756c30b03da15f40f58019052912d627c854109691b8e2a586e28117061c0454e5189363942394c1850e51382e0c18e0a8eef06143bb4b39830e2ce2755c5b9158137960c28de49b9f061c6e74645830a19121d3c38b074d0eb61c583ac8d2b127c34a40e78942039a0d0c183034107ae0c281ea833f060c0cf419d830606720cdc183033512ee24d84ba896f126c25b4405871e10121d4c38b07510eae1c583aa88a7154422943c1871a0f020f8c18503e107b60c281ec83df06140f744558aa21152228c55108a1115e2a8845688b3154422c46f78aa61bda14ac18705290a5e0c382968527061c149428f830e0a3a148c187052136f60c38dbc9cd71ad47354e3b830638ea098c55502613aa601e84249d4f14142ef86ca82bf15540af4ea5876e139a751c3b508fe0fca750c01301ed3a7e1fd84289d3b035c0444e9b8aa20ed42734e998ebe1ce23d6c3dd09cd1dd63d687748ee71dcc1e6455d8a8e157274bc54d01f6053a74ac46307a51ede3db87749d271b3c2a5834d0d561b7a72cce591d23130425f8dca8953126425443d387660f4a3d6c7b70f591c561c983cc800f001c3c587149cbf153472f4623830a188a727c59b0b0936fe2a683591b7d1f065b68b2303562cca3bec7c10ef937d60c28df4896b126c25a4cfb8936393a3d7c7b10f5d1dae5a28cfb035232b23acc76b0eb13a3e23e83e29b97152c6e542cd87f614ca165c2cb09ca0b326e5cdcb029d3a3628e851f06353a2e22380c28ebf1ef43af4e898d6a1ae42c24b4f89362d3a730c5151cc11da63b587688f8b1f143bfc7b10efd39c62a5835b1ce11566278846f0ab139ce24f85328f2f16cc2f447958942126c07b47378eca1d9c3e087970e6e1e54739814e9cbf397c07d8799029e1cfe3b5873e8e6b1edc39a4e878d621ab42c24e858a7e39fa3dfc7c10f7d3a0e3b287670f821e5c39b8795029e143c2ae4e6f9cde1cda740c6d30da21612735c49f0da21a5239ec73d1cd60dda1afc5530daa0d7c37b44b98936150425c4e7f893612e225ac39b096939f62a2847907f6109273dc59b0c3539e624d84b49cef1e5c3ca408b81c20a3a044c0890012022a73ac6d5066139ce260855c9ce318a43704e598a963962737c7c10f191efe2a587be9cb315743c687c10f7f1cdc3df8e589cdb1e54735c7970ecd39a63c68e678f821efa732c78d13e1398e15481169cc3152c35583590dbd397e279855c8f0f0ed41f944ef89de126429b87869cb7153419c8127029d1e1e0758e5a8ee71e1c3de8772850b0a1417c4e5d893213ac72dc4ab1bb227c272cc14f09921b7a72bc49b0d3a17ec2c24e558f2e1cf2729c3b3079d062e01c818a9ca313e42a184b69c9f15041cd84b68e97019c3a587b90e3116ee2de85bb09cd39362ff863e9c9715f42c080e50529063e15e85ab031d39262d086209c8f026c2994e458a0a139a721cb1d054e2c3e5a98b1d055a2c3a720c5f903d938fe2be861a9c13061c7044e3d8be608a271dc5b3039e382a71cc099089638de05e8e3580a6139a719c5ad0c7d0df6339837d04fd38c63598e2f8a0a178c365418f82fa069c127818e8e53025c0f740a18f161ca40504e2d830e1a3c1494e2b830e1a4c1494e299c0e1d02596c1ab16592c3e0a08b0e9c4f16bc2c24e258772008a054c0910151388e1c484a5073138860c380130525387e04780a09c3b192430c4e1b89f2139a70cc3d70bd1378601f8de09c2f17cc30d4e15827204dc01147258f761c92709c6010a65384621084190a65383e2968428875f0e2c1d74e0d80b6139a705c055033d38260708b389c0f1ee43a5474f8b5a1b142f347138e261d3a702c38d00ae113c2db83c09c071864700c5f50bee14ca6ffc1470a6537f62c280230332161401186bd021e0b4a6fdc6c50d4137e63a687578f761d5a6fbc0090016067c2ba81ee9beb17e40f747558e461ee43aa442d89a60b4a213c42d0a36109a6f9c38b075e008c2a283ff085137c66ed81488f4f1e9c6f7c78b0e512d3e2a184b896831c9c3b7c7b50edd2ce634782948f4b1e943a2c7b50e89188e2ff81ee8c3f187c2b68622818b1f0439b40c3818600440624b35808e16a40c8422f966a08bc5a28249169d08be119822f16c12cd659a8b41047a2ce26f6c5e50b3608a26f5c09d0a6537a604c85328eef025c2fc81f08bdb1ec43bb45eb8bda15ac2f54de78d0e09fa6e8c54f093613dc27341a58362069458f43e38aa237421ebc3e307ae139a560c5ff0c812afe5608abf09cd379630081ee9bc70c7c1fac6d90dae16121f7c3f5099e0fba6f0c38b096616941d74ddf8dde1c3a2fdc5fd0bf614ca6eec5070241376e095812d004537663c78dd78f7a1e1a099c133013d37560c181da8f03154c27386e70a651c5e38b87808987132426186de9ba715441da83fb08e6114a6e8c3b508ad373e36a8693052919162ff81f08c8719142ba86429b9b1aec1b34dcb8dbe372639e87970f8d371e35e85849b8b07ac0f7812f0c021e16301853286331db43dd8784862f0c6429883168263041c098815e9b870e24237846d072d3706328864d1b2127c62a384eb0a6e157248dc91b05c60b6c4f8491b92520b5c48d4dbf81fa053a6dec0e1052536ee0be818a9b7336e4018802b15fd36e65cb80271635) (q (ReplayFast.packedGroup 6 0x3e127d3c60f0b093e9604b86449e3b13ac78e4fa39cde054a7d0c9ab1352117c4d34f9f8322172c3c587529f3b16e47054f9b8aa2155404b8055018d3e6615482ad199d3e5e7cb8ac703822a3a7cbc1b9038e2a6a7cacf95038206fc5af4f9599a6072c58c4da399a60abc6d14f938a0a14240434b4180660e245a080a28f4b17e410e87288b27164c3ab87a50c113e4604882328eaf00c46dd426d875600f40ef42338be208cc136875703013e3e3b887209f1b18c4370443b8c56119c21d4f8b855a0a746544f899f1231ac1568cbc9f130a6c14e8c4a9f0f0ab414e8cbe9f0b17cc30c4c7998f20ab46724f838c6e0eec22844238a820fec23b86110746108a1f2c3e50b3e00f41d64f8189e2118c2ad4f7f89e207927bec54502913dee5df8cab0432354a7bcc03d0b3e0f941d54f7781e612da7bac1f104453dce7b98c8f03662c7a7b9c1a7037e2cba64bc7af0f2528be1e28a2e964f2c9c0de81b103922c42593cc97038606ac5934c97992e2c525e3cbc719922f5c1058d50978f3dcc5e3820917353dce10a820f19653dc67b88cc703fe2f527b8c20303fa2e62694cd291766085464f429781c20a5a7b3cf711ece2ebc1008b929ecf081c7b34f7197b2332c0ff8d2c9edf3dbc101821519453dbe5db81fd17393db60ab809501792e1609d8532806b00d401c803117093dae237846910b539062758e409ed3331c5ea820b1a9d3d9e10c8c989ecb2e846798213196d348e2ff81ec992f06dc6424bad975a325c10081ff179d325e65f820717212eb66918c9704322eb2637cc6f19820ac46214c6f855e0ab46374bbd9eca2e440fa8bbc9ecb07fc0fc8ca89a332eb468c820b192d3d8e21d8f618a16156a7afc5390ab53d7629c846d0ab53d6e2bc857f0c813d662b686409eaf150c73c4f2b9e563c86790855c9eab1a3c7a9c5a10d413d4635085a5096d3d3e201802299f713e467d4f4d8bee10127a5c12d025601ce039806d00453d26279855c9e8f172c7a2c78b0e913d0e26984e307e13d067378eae9d333a6417c47898a6e1e22782cf0507113ade2e580670f431c7c3d04447888e124a1fcc3f90875042e0858eb69e7f017c1f64f238256101429941559e460552690c6d30ded2f365e681ff1a413cf60f58f369e771d143934f379e6e3cf479d8d1b042a2eaa79ec1f5041608245d74f3b83fa07fc5df4f379e6e32ac5c7820319293cde79b8b8d041e326279cc1fd0402354a79bc1f903ee2e4a79ac1f504162eea088c0df02213a860048ea09e67002c00c80f69e6300fc1d74e698a1a15721f3c6e31cd2156a1edc3e707b6139a2d7c5b10b5e139a24cc53709313cbe07080f69e5b1a3c6de4f2b8a1e14346e54f0f83d216123abc7570eb539460978f0e87430e8407a8e509e5314142ef83ea9e4f0a24352477b89da1dea792c09700453c8e768843c9cc7045c731829d05f13c866df878c9e3f0e3c2994f1d8a6e156a78dc63908a13c666e486e29e2f13940af4f158c0602740f74e59824e0d4c3678e589e27271c788c17311553c360058f0c9e1f1b5418d4f0d8a8a37c2785cb4107113c262a285329e0f15142124f058ee21d22781c63d0c761612780c5a307553bfe1e084e69cbb03f472e4efd8c561982766cecd0e713bee73b855c9df31a343504ef78daa1bda77ac4e107e53bce1da84509de301c40818ee09ddf122c21446958d5a1a52776c52f085137161d98dc49d7314dc275846907263ae23c4c78909313bae1d685a308513ba61ae86f69dcf0a2434a4ee5899e138c0904ee38bb61612770c50902413b7e3bf87929dbb117c6e24edb8d5a0a4276cc5ad0c813b5e08686bb06c20b3a76ac1970d7a16fa769c6bb06c21bda72ec1271cb9020e02580829da31dfc39d4ecf87fa1612730c5150a9536fe0628e671cc236fa766cdd7094d3b2e36a85329d93025c3114ec78bf611342024ec5876a114a761c3ff08491e6e2e4879b0f3d3b062d0861a9d7f0ff429947a3821e1e8a75ece5502a537666ec84a69d4701f428285e31d453aee25487899bae1e3c2ae477b872612a4209877b0f113ae62548dd70f1e156a3b9c53b07261dcc25447178e2e1eca75bc10700453ad627981e4966b14142f18b3507e13ace2d283aa9d070fec22846a78c5610f2351c6a70ade1a8a72ec6cf0696372a72bc58f1b7539062ad8dd9093115a62fd8640800f001c2b44df78b3e0eaa6f9c0c50f1a07926e2c3f9086d2cd627086ca8f7b105c29947bb8d661b2a3dcc3b507d51ed601d803d096d1ec6087805180a2139a3d4c3a31cf11e8e08480228f3b00fc6f947378d36395a2a3c5471d051b7e2a387368ac306146e2454d8a6e39720c5c599031515260c28e40834b06bc0d244ab836e2cd21cbc1851bed05462a6815083cb151c2b0419182fe06420c0c18103c90e261c4839687330e241cc44398a9210e224cc4990955129e24c84a68abf151c2af454b8a961b7a0aac54d02a905362a6814c82a715340a946e18a961b82372c54b0dc910fe2a4843e887b152421e44378a9210da21dc54908751c763da871c8f371eec3cd476d8f761db23a1c7bb0e851dee3d8877a8ef31ef43bc47638ec61ea23c5c7630f451dc63b187708e631e2c398471f8f161c7a395c7b90e5515a63ce85688f371e6c2b44eb18b52064e0bf81928ab3151c2ac4dfb8b3a) (ReplayFast.packedGroup 6 0x1fc6ee47138e261c9a83cc175111524561a38914a0ef1b54810831d20eb180c202507387ea14ca48ac343122941c61978148a0df05d447b506d87d638961c68e2491670d0c4594deb8b46166c1f549e98e4a1c6a4edc34f13b526fe6f5856082ff05fc023874a84bf097c4f482691329097e12f8263137d418e28e9062a0d71ae437b50698a5e0522833c3bf0b7d3a167428a2487f3118405983f8a0cb04b429950638a620522830c34f13ad41663d19058a09b15ac8264b6d8af20e342bf838f16d9417e02580bca067038414a4e8582ee40ca3b0c19b033a01642dd44f789ee3a147598760a0bb067c02c82cea0b702740f850598772386a82bc185044541560c382871bf937de1ef8df6a0a704bc36a831ca0a3168c2fb8618a09f17e430c504d8aea1862825c4d3059d412634686daa08f15b42be86a08103012c040504585960b4c0848294a087075c80e81de9f0f3e1c6278c6d853631b2820c2c30582139a81fc4cd0a6512ee2d085a3097540f62b7857d0c313d7e22f8f5ea077079c18e5039898e10fa81bc19703b940d62a18532a06705cc47a4f519ea22d3a818c469110140be1758173111540b61a78fdaa05718342c2442d89a210b280dd01b145140a62d18f30a04f0ed405b4dd988d20e4c6ec855aa04b1684811cf851a421862810c5530daa37ac18e501f892e114280ec04f0341406e0b988f6a03311a446c4fc389fa3f0a2a5ce5f0a95405e29c8f48a02b098c45850138c560fe438b866087f318ac1fc50118012002c05e500f89fe11ec3c3500d852a0b52805c0ef01ea008a804c5671b1517662e885d91d013ce665a8f391a3d3c8e00c84a11e45401e3038660a00b2cbc27e8eb31f8503fe07f80e6970f2e1c5be820d17013ff60c3818305a13fe626b849f052a0b42473c3f307da01ae2cf83ae80d311b423088e6800301a4000806a900f201c40480229f8703cc5a74ec588fe3b122c9c2190b251dce2768772850303641404f9786b63e5a4ffc9ff1f851d3e2ce874e9c8314dc7204f9985623e6279cc1f51e713bbe2a28eee9fcf154c7fe4fd38b4a3f4a3e1c09703d5062e2a28ec282fb05f40c546918d2215f42bb86410d261bda3b0c4f71fcd0be617c87610ebe39543e18ff88e7b1cf40a84f4f88ae11541de8f4ea007156423787930f5e199270dc49b1c35400623183b3086d112622486409fff126c2a18ec78a6602647634ffd893a0e3428486af09cd0f4e03183d29ff73fec1558d97055e332a40ac81510be181c4374ffb99e60a9c6cb4ff187160e3c2a2848b08493dde27d8f569ee315146d84b2f8a863dda29ec4f70a7a39e2240c38f0afe0e342bc84811ee11f0659787c1036e070c6494db187160e3c215464f9b5e359c3278db09ee318fc2284d17890e1092676cc6f0536314a5b6c63f08b12cbe5b68d17035233b20d2cb271fe2069464781bb165d34a67b88d289ff3049c7fbc3531feb152c0a7c4c9029d3fce7b382171edd0c3e18785329fd3154c24e838d10b31aec7f4484f90b2117c234884e90b32164231884c9eef13f47bb407b87160e3403d850707d93c6e241838f071a3c6a7f8cb27169632cc0d48cfc9e530e2c1c68f289fdf13ec2a184b69fdb13ec25b4feb8a1212741c686b31fd304142734d7b821a0b4a41fccd7053635ea3bac83d072620fa1e9c46507a61dd433240b7816e100c22947b988fa1ee27f3c53d096d3f4e25983ac9dc717547714e5f8a1a145472f4acb8e7e1f243704abb95763f4c104821715953f4e5478211153d29267f08a489e8b15442aa8f2b8012002c0634825904a209c2c24aeb84962baa538cfd314ce296c10b8a70958f37841f544ab830e061418f417f82fe12aa524ca49158d17267a285c895b31aac7954abb95ca2aec1068a9695532aa456c4ab3956629741008a70956707fc10c8ab29fcb296c5458207153d2b6656c837515793f8e06780c29fc316cc0ce4fdd9fba2984533820914b53f767ee8a8f041e2a5a7efc01103dd3f76105821515753f6e0938e969fb3118c7bf4fd39fa6086410a8ae49faf019c7eac71f0e8d3f4e54b821b153d3e460fc8f909fa313742a9854f099a2a6e385870d0d061b2a140c1d30d0a0a0252ac5530a9e19f43864a49949229540dd8a9a949306f45244fcf8066387a563ca8f149e070c56349ff8aaa2a9c4ff835b06a225924ffc5530aaa25c41a789fe949307245244fcd8c4e27927dcc5b903392a9e7dc8aa69f970d6c4ff46098bde18227cbc34706b2272a553c5530aaa2a9c4e9834712a92a9e2a9855506720cec4ae4a87950e06e40d381bf154d2a1e7cb81a3151e06b40e28a8714fe2922553c1a31f2e2a9c53f8a4e9f93013c0cf4ab5809e066a53fc04f14ef16cc0cf4249849229dc1298ab4849309241238a7e9cbb381c7d84acf8d56397234fc6c50d3d12461e1849095530dcc1b78aba94f32b3c554823d14f12aa65548abc959f29fc575823b159d028605087469f8f154c2a7870c9f8b14dc72c4fc38aa615544e8895706a6276a7e0c367059d3e6e0238fac94f3094c1278a791f362a9a554c23f047229f47cd8aa89f7f1b2c3854fbd839a013c7ddc5b9033d3ee62a98555068a0d0c19b89689f6f011c0c94fb58aa2154c3214fb38b4e172a7d8c04904a23eb27d7c04f00453eb62d581909f57154c4594fa98c92))) (q (ReplayFast.packedGroup 6 0x65c34e83f5143929e648e909d15b112667f8812f0a8a052467d8323128a43ac4988fed076613c4231839103ca1e443cc87b70ed20f341e783770b82072402f825b03be243205fc0bf093224aa4c5c5c7200518d61098b92893305cc05f888a874740bc4a240bf8c6a02fc0b9832d8aae1c320eed02f145502fe47d832d0c6a02fc88381dd01f613cc07490ef0f221cd408b805f05ce1e3c6eb83590296155c0bd8141025e0dfc1c290af074622ec35984990db21b5c8688223062a0b2c16784d302121b2c07b85b3001e161224cc6b3215e0c6c18e8ee701c207a407b800f114e0a1e77181de83bb3c4c1ac814b0aae05ec07d84f301d243bc3c88735022e017c173878f1bae05042a2837f070a42bc0ee852d0db20e8c45d86b3050e186c79b859b062a412c36543a381d20e8a0eec12f03ba0c721d1c6970d8a12640ef89bc83bb3f7450e40bf8296155c0bd898b220e0b9c07780f509360d640a0812f0a8a052c1bf8385215e07747bb838b074622ec35980bf0db21b5c8628dfc817f3b9c05f41dd89360d6407484f301f6052c259869d0d361b1405f86cd0a5a1b64212845b03ca1e343c88e670e6a045c02f8a7911ee39c44cb81dd032e209253cc1df134102fe857831b063a36f40f381e9221241542a88017104e3d6c05f8a7893170d640a5855702f6441c17384fb028204bc2a2837f070a42bc88585230a5a1b6487f8f7711760e2c1d186b31ce6441436585b313160b2c18a8f36a21742bc07780f5093604bc2a2831b063a442c7bb83a311760a248848fdd1155442e24d84b30d3a1a6c71691090a4210ac2fc861aa2133c7c29983ff07fa37f287fc4b321fd441e81788f8865b18d42ab832d02e61c326d8c2fb05a510ee2d086a4850f3ccc6d8842b007e03dc3d18287059d05363be80c501660534289843aa20b1b5c36c8ee307ea1ac4365432d8a8a04bc0a5855702f60cb40a44ebd8512415231ac0fb025e1514882817309163fc44238a2d13b20d6c72f8ebd0c6a287a882d02f0aae052c0bd870511f1440e250849f052543de2a986d51e3e10a421285a31ce53e3605990f69d7b3af47c646359cfa0fec31a90bb0b463bba75ec7c701663af26e5c7330e6a03143c88dca88733b7c21c50d58776114a864c467016618ac7b18152943b15144df84a10936149c79980f703de00fc86a49a9932202cc4d44a0da192287450650c988de4322522c53714893d261ad86291cbe1b843e38f219cee39546e5cf490a1e3a5a1acc4f301f60d643558f211cbe143c6e544b989f612e2880c9f1144143fe760842aa1fb0d6c7c646358db218d423b5089802e00741c680bd08a53d0e07d815288ef15441fd847721123a0a175c07f1e850b7617582dd122d43ee27182d2a1f302bc3178006a04f11fc8134f438a0e3d0c09046998d3223ba133c37704ce243a87bc34302a527be1a789eea1eb0ffc04f4f1f893a3c7a879c93d0166244a878c16d11f543be4f888eea1db422c46e50eb8fda108c49e50e9a1d2230a83dc5b70c811256215842707f61252038c07120f543a623788caa1cf05b446750e58b4a10aa07fc28701fd438e31c8710a1c30fec22a5071825e41c235fc6bf0e21129e29b84a693930ce44e450df87f6422422c502fa05e0bac86f816d05ca24aa86fd02f05ca233a86ec3230291436e4238a0f0846118c50f4423893615441fd84771f06108a166c551059912de1d284b6a1b305bc44550d7816623b2850c3fb08e642826e9cdd30bc943562fc842aa05f05bc81750d385d6222a868c6170455433e7548148a19b0fec2398ef2a1970fec31e8e729ec31cec062877f0f1a3d8421c50bb8aa23e0c73950738a5a10a424285310a5a42ec0a44423884641ca739c58507ea39ca2adc50f0ab542862a290a09d5f1e347574f638e7603143bf878d1ec541a68348424943b11bc50e4d1396ce338c0d48d128b87170c80150c988ce2822863c3bb09cd43160f38222a1871d643cc4a1d88c62872860c5a3075d42fe09784aaa17b0d3c48842e985d60ba44834ee98d763ba285dc42b1fa700fc7e950b988de3aca85bc46f03c93ace3c68f7e8ec71d8c3a94e7f896e3acc73f4edd87663dfc3c6877d1db93bee77d8766a16b03f419f815293930cfc4e450b3992e198a858c1af1f3517162e282690cc542be0c38185062d17b62f687929d970ffc09c8ecaa15b185413a822a85ab1aec1ae8ef705aa3aac19050ab8b46168473c471788ca0ecc059862b0e2d42a62148a118b46186a502c0c51fb60d3c4ec49d594220d6c4ea4a038aea186a500ca0108de118c5024a019402119c50150a79d12139a754c5450a5e3aa46ed50a58b02186a353c3b30d4d428e24390a18736109271ac0571c69427e3418710a13b03ec07e891ca13723bc46e839311c9099612e8265132d3bae7758424a13322c413188f6a12f0974458426784ce250a84ac26304d2265a05bc479016d424e12e891293930d0c4e4509187f611e4214508f83ce0c7a846c0550179371622e8dc490f721ec1318888a1170e6c597508989aa14ca843c39b09f2389403783eca10b1b7c1318376a0b30e8482c900a910b0cc430a84288e2f198c38b843c910322042328884a10719a477b50818c7241fa83bd0770a6541fe35d835d1ded41f62d183a6a0f7041409048e7876a11fc4734ddd820a) (q (ReplayFast.packedGroup 6 0x36243258d8aa0db36346c986571b2941760df81b3190d40ee14f82af19713f8e0118e1520753ede0ad8fe29c5300ac7db8e291b75416e0978309137d416608282cea0ab11b42af50518ad616cc35286ca85f31b3c093835305f13bee77d8376a0973afc2c24e6180b6067a36fc263066e0dda2a3c49f1e0512fe3b285470dbe399c25f8e60a02b13c423786650f6639dc85b455b8ab60cb43c650038232037c07b4f179e2e1bda73fc6110b091ed63da8e7e9fef1bc43214fed8b66382a7ecc59f07593f5620483c707113dbe2ba85e89ecf3d9c7b7821b040a2e32304c64d0c113cfe0168f3f00cd057e08686e50a62057a7d1c0b301fa054a1d0c487074233ec1cd818b01de421c8054f8f8252057a7bdc5050a02125a7b1c0130032030279fcfd502f9292652487609e273e3c1c44eff8d1e0a42774c0451dcf009c0334e53812e07c231ace530c6935e636a855320ed33067738cc1054e35e2773c2990536333a76fc55502523c7a759c45108aa0ef405e4e918c4600440cf4e718d4a3fb43504e69837a1d5a0c8c049046e064201ac0351cd22df401b8b969cd300bc0198c489ca7394c734820904162f62734ce53179208547bd4e53842e08641068bbe8c6b394c31a8b8f04363dea31ac2110c69394e65a8b9d041e332a720c5bb1dfd37ce1b682e5123536fe30081ec886f1eac3d9877d1cee157c0f2850b097a10da3e2c49b093e1a92372c6bb0ded13260a98151098e13242898515087e1f143724ad986161912553c28f0522004c2bb81a0945717e43944a1d859615dc35b905c9423049c19c815089870d1c26149ff820a1acc7fe455b824e1b3c74881e48987399c06284c28983054c0a884c10ab527e639d8f630efe12f421e47a98d3a13ec3d449cf9be63f6a07fc13701fd129e27584a68f131adc773474f8832414239bcaa713fd1b8e336874e8c07180c82d463d9422109227cc39b074233ec27c818b01d203bc7128f3f022d18e634786a4865b049c73380c50d9e3fda16ac553219505562dc8e4c829b025c84640bf817e05bc0b6812f0a8a40bc19686d50c7223e435788cf0faa23dc80a814d07f60b3424d88ef13e21e643b481550c7618f4458834306ee1e2487b80e90556116c72041558daa0b3424d88ef0a6e3ba437180fd1175053647b90150faa1abc2848545025e154c36a8f1f11da119c0aa8625139e1e4c0a687af1176198c082835d05aa170416986cb0b721cdc7ac8f26939f27c47bf90ed11dd053607e878d029a22c20aac4670daa3ba477b88bb066603f445890c9029a02cc31584bd0f1a0554287855e8dc71b542a98ef706660b3426a90df1d0602b422d8fa30abd18e619680bf02da40bc37c88f88bbf18e423b4423a05e2332196c0bf02de108c19644b9839e09fa211c0bf02de05b42ab870b0bbe23ec05f816d02de108c87780bf02da05bc21186b30a121e3c3cc8dd70ed21b8c1a388ef09d614dc25c8789874a1e22371c0bf02de439a211c6b3020a3ff4284812f0a8a2cbc079908b07160e441d281210846017c47686e31fb223723dfc3470f7d1b8e3c887990f6e1da437183470f1322ac195909706ed1b8e50790db09e2394a2efc5df0dc623ea261c15102a6145426146e38dc61e3487745df825e1514597908b0716177c51682d713f1177e2ef870185ae22ea371cdbf1175177e4f98a0f21b636fc75944b981d21e24254869707221b2c3408675084d0e96097832f1ef90cfe19f8343139d099e2e983b707d502fe81785df017e0e9450e835d127e27c43cc87690f1e375c29b84eb0daa3ba40a58557097205ec38086e30a8a04bc2a98f1f128a099c07481410952394418e839101c20a242ff8e7d01ee3aac01d87ed05c2243477181da84cf151413383431225287681780bf0bbe28aa380c4b91255177e1d286e3017e1c040b9849906ba177c0a08e5101c203dc01f8e7d05c605cc50e45df8daa3ba42a290710bbe0b8c50ec0fb220228a450e8a1e89330b8c53c43a58dc6151409780bf0daa154c78f902f0aae126c29983f707fe0ff41fd849909722b6435d835d1dd218941d28141095641644a1893d126240042788edf216d2b6681780bf093228ae25c892b05ae247225cc6fd128912661718a2a874b04bc2a290710e2212e47f6869d0d360e9424c4a2b8e0205cc27980fb017e1b542a2812f0aa6126c29983fb07fe1b8c78f8a2b028203d42558a790f461aec1ae8ee9063a3aac1694a7985b627ca515c6d50a8a04bc2a9849b0a660fec67d8a29143e283c85b8a1d8f1a05344ec4701817e40bc2ab814b02f61bf447c46e3817e40bc38086e30df22512371c2e30df228aa2efc54508f239f41fd863b2151126682a86230641053e0628e670dc21b8c28a814e817f02fc24c836d0659099e097814920e20c8c1334499817e0b8c4a380bf05c6126449f84eb017e052c2ab836d02f60b8c24c8545143a03a449f89f10f1e375c29b83470916151c2548391084e1854487832b0bbd28761a3812f029241c4191890f127e13ac2a385dfa1260dda24cc0bf068e052c2ab836d02f6122c1718545205e12640a080f501de25143f684fb143a13c449885df21460e6c1ff906c943b0d1c53c90ad1439151e1a387650ece151c7338e771cd2130a50ec90f0d6613ec3f68ff1025e0b8448685e104ee075c3658fdd1e6e) (ReplayFast.packedGroup 6 0x1dea281c01b1e1912de8448006886f13c485b42e985ca0ba221ac663192e3c72219c6d70f110e5662a81ff17010e1e2a28543075d0de62cc8f0502f90dae28185090e210c0e07084ad007e03da072c30301ca2ce2139c541096d05460a881a7035a06d4659415182a206e40e08cfc82a332140e38c8e824b117c47440b1a062221a057cba3179609445ba407b81660d0c0a84007a05e001a030c16311dd001e3eb817510d61f5c0b1836b04e6001c4048061103a218c42d846700f620dc31583791eb6218405986af20fe3bdc4168333016101861398007101201ec431853908be02bc030855f0f1a1df41fc881680c309cc00380af00c22024357886308be3d6c83f8ef70666209c41880b30c5602c64fc8fa2815f0184431845f0a72202403d88390dfa210c2af878d018a3d6c410907f016642d44fb406190c6117c404806110e20de4410406190c6117c29c880900c2157c3c6877d07f220a2030c5830ae215fc2bc886308be1b3a003c7d706d609cc4319113109e191c00386f90c4e202a003c86304e60dac3eb9113109e191c0b986f9222619241c3873f09e603ec3cd8007034602bc1bc862f0c5a0d1c72f81e51e421e343c787910f8e130c3df87790f6e152c05884350866143c09286a910361f3440e8d1d086e01841e6839521f102be4308f5f0f1a03147c68828800f001c1768812800f13cc1c3862f0c5a0d1c72f81e51e421e343c787910f8e130c3df87790f6e152c05880af086a10cc28781250d520bb4407880d0f9610dc68e8061000e0e541e647c9838e070458a479b90960de440c473f8df205b43f883790fb9191e3cd87c91dba191c39f47c9a2261be442b837910351e6e88988011dba1ffa39fc6f910c11b767bf90ff0f1905be2788dc50efa05ba367c3791049191e1bc881c8c4f18c43fb44378f3616342c4841286f302cc318835b13f213221b5c7d702e60dac03d883306d601ec0b687df1fe2040441a8a011efe1e341bc80fb02c61fea1bcc0c500f6218c0b187fb1f1a205a1b5c16306f20daa1bfc0b321bd0dae431838b071e05cc7f88f710a8a181421280bf08b6202c3fe88030c4e10dc33082630fed09ce3e9827306d61f4c03d883b02ea02fc43443798daa154c1c7849d025e3c221b5c7d302da217443187d302ea21a43f584f302e6058c7af8845100a1e3407d80c51f1a208a03dd02f00f50bde283885880f701ec43a427382c62012118c10d1f1d057e1b0815e845b13ac6ec407b90ce01ec3e786fd0fb1078e1d984631ec105ae676829f18dd04061c5838f0a8a345a03dc07b02d61f4408081630ff905be3c68f5e820305bc03d816b0fc20404116884082d705ac0f181650fed078e0f1816b0202207c116c353024e13cc74b80c50e7e1e343e488630d9e3a4c0f241e382d605bc3ee416b8fae1b742bc857f0c8e0bc400e81f110c618c41a8801702d6031c1b581e3185630441bc837b1852307417b822d183e0afc60641e38afe0bc400e81f10166078c1bf8d3283c7078c12182310fea09cc6ae8cff06f20afc6aa82f71a910dae2bf801d03e215e400b81a106d630ac68682431a653ca67f98f6697832f046568c9b03f22e52660ccc1055640ea0b7c16f10cd3b7e1c7849d1bff04fc6ff48678f9e01ec3e847cf80f605cc424410180f605dc0ba87d080f701ec171810102ea1f3a080c17100f721ac03d880902023b7c43b8fe701f2396c062878d13e20e2c59788669dbf0ce4431855b08ce3a4e794886e82030b8c3f7407b85c601ec08087ee80f7155417182f10afe160c43b87ef0db63fac4188e930f8e39dc03d85351dbd01ee4318f8110aa157c22d84671e5201ec47b410182023f9a794c86308c6116c7948854a227123c794511188c6079268ec3b308c634741e7858d05da1e6a367c6cf0c4e1b82676cc6f053a33b274ac5290a46139a68ec4f11d292f065e0820b03fe34725e0cbc103ea2ec2815c61320551c3e35986bb0e1d162e7008e7a806f162c1e480369b8f1a3c77f8b39208a00846e34f1182b6417a4e3c6910525243e1f983ef073e3892455c8ab121e3c4417189c69ccb43fc73248ab82da22aa720c4fb169d38367068e408f0b1acc27343218f0a0c820e8c1d114fd443e82e8b288b2710342c9510d8b36199c30d4a2f881628ba30ec5f30cd63b020aec5f30cd6187204ac15d012a442e75980c29c471e2c2e54037806e388a0c9c0470b5206dc0c94f9f835616a40248f9e8f2f073c3cb5109860a0cc2882c57d0b420cc43528543025e3802881c40b11a544063498294a1ff0d1c0a750ef8216139a3c1c0f309fa04823acc7590f0543b62f190caa1d71abc71750df86b6054286dc5af0bd143460ed827e9d37141474d50cb8a0a0fca165c18703060b2a864c4db099e138c26a85af03a60f742f450c5a18a32340db8d12a18b070c6894c3b987630bc1e48b0a967b34dc1e48b3ca0d70f2466c4db9805a36e27dcc19d1f7241aa854c59b0c31428e8818dbd0d2614ca6bfc29b1afd42763758532a1170c944b347558eaa0602843c49f0529272604c80c092bf2724843895f066e254a843c335067a255242cc55310b141ee1038c94940715ac50146998d3223e24e5c9d112ae0d2c4e5507789ce17ec83d506d820a04041b14e458d0e09f2565cacb02a5179e2f485e70d6639126e0d06d1b82)))) (q (q (ReplayFast.packedGroup 6 0xbae7db86eb0fba1bc4067815b0ace1144293854680ab0bac1868055019e441a02ac0cf02b640440b880830aca159c097835d101210041bd8fb7066602b438187cd04fa09fc1978dd50d96015407c84e305821e8c04b8099063e1144366862507260f3c37088d0879f1f1c72a8153111d0e4e17189031596251a02ac37b019e09f4097835d03023edc2a883930fba015427387c5075315ac2b6863e87270cbc0ad80cf10123edc1888e9507761fac1fa430d85d604bc1ae818102b6033c1bd817b020a1c3438586870cfa19cc3e68509061a050402a8311045101567db815b0fba01543e982d0861b04140c08fb7019e056c18686f500aa0bec168436b881a2bc2175c15b06f60d9c1b582eb019e23d21b5c6eb02b6033c8088fb70aa20dec24d900502f613dc09d854710190bae0ad837b06ce1bc40c080cf0a9640447db856702e20bac07b87e1029214bc75942eb8ace056c1bd83670dfe1bac37881811f6e04f422682ea80ab033c02a908d1eda0264175c7dd08a10606200815b019e0dec05685350a7e15140a1854302f60604175827f0e1e1c34388836b1bba0d7436586970752281c5208985144a28dc51984ed14220e4c76643a991de27c43c78dd72136129a175c15b019e051428d8fb70d0e19f43398eb3012e08a61148f29115506060ad837b019e14fc0bd85430a8a051429a851f0a3a146c200854b20223edc056836906c61bbc37882eb08a23acc77984cf0776015c04680970752068418f88170cfa1be440c8181205e236a0c0c3b109e215743c68791018a1edc4778813072611a46c18d0f1b4a369c6d48d37079e08140db8180903314fc81788f2902f1c4471686ca9027224445c90b511890bae0a185450a7e033c3438de7092e1c441758e2f0b4a0e1a406c49b2069202600b801d0179201621582fb02d51ea6261878c829b0dec067827d02b608a40a687a88f0f3bcc3c3840320bd200e283807f0f0d1ea61bd80cf04fe09f420082290f52076a3fbc5451dd51fd60a285328fd71684114430da0220c3417f82d10fc242323efc3c722051f762a884d5089614ca3e9c55120821f3e29384508deb404409087e120bd1ade04b80bc8bb7151421444018d061002215c7f71f3231141578c748803033c1bd827d08020cbc215454b8026006405e45478fd6100c05e442b86f6033c13e8401044209fc0e98e3b02b640447db8367089a10ac2a384d50fbd151e0ad8fb706f6100422683670aa204f40a2909c88570d9c1b1855102f604f40a081451dca41b46ee87830a963f64299842b0dea407a226c15b06f61f3c1b380cf1f6e15442938403089602f402987eb09ce0dac0bd440186f6033c13e8e3b1f6e15440ad85db028604ec226840106c6151c114859b0d6e149c1fd8e028d6f166c3e7836706c604ec0a185510d6e05ec3e984d50fb91f4e2a8909c8d6f04ec0a1811d0232152c7f48ffd0a6616bc74045478276050c2a8809703e2180c30084b78a9614ca200c5db0276050c1bd80cf04fa38ec0ad8fb70aa2151c1b48401030a025c188830b03d202f478f805305a21fd435b440182b60dec2a3844d0bb6033c13e90111f6e08a42cd84010e1a04ec0a181710f2a0dec13e82290b3615442998e0308ea1f4c25b8eb30776006c1fa440182b60dec1b4813b019e40447db85510a4e0e3c29684030802112c85f831f0f461adc0709041023a05ec6e880f68a8f176c09d837b019e09f47db835d0daa151c114831f0bba0fec20090a88bbb04ec0a185512145151e22685db02860dec067827f04fa056c8088fb7043a025c05e80570bba175c401849b0a4e3f642a384509007014c7db855106f6033c0ad85af0fd604740bd45dd82b6033c04b80bd00a6015c1bd827d03d20c2c10e86d5217e3edc2a885db028604ec78f844d04fe177429387eb02f6047485387f58b3a33023f5c05300ae15943f545dd8aa21b5478f84511ce6167c2ee85478856159c24b444d8bb604ec0a1837b019e09f47db855102b63a2c22685ad096e151c3ec86f50c7642fc739859b0b3a08a404b8ad919811f6631f8e4d1c79151e067815b1d1612dc7db844d0bb604ec0a1837b04fa15441b183670f9e3e943ec86f504523ff4299859b0a8d176e2ed852b0a3205222edc7f510060dec067827f03a6056c0bd8ee504fa3edc2ed85e31de23db405e8f7d012e026424b82291f0a1142401c37b0fea427a3fdc495092d1fd62b287f48fef3e6415382ab18a51fd60ad80cf202214fc3f080bd00a6015c1bd827d1f6e154427390710f9d1fae2a886ef09cd1f86008801b003a37c23efc6f10fbb159c22847d989c61bc422847d3a19a0dec13e855108a211d40bd811d0232139c2d787cd1bd91f4614d8d768f9f37341b141818be209140c047cd8d661abc1b441819f3637e40c0430f86220c3a35bc6b71c4d1f2e15f8aa68f7f435c458439987920e6225fc347097d156e4af89ca86f30ce42ad403980720de23d4c0971e211e6e2c88fd48743082c734410182020e82116c5390459152e250854a8a07007428147898a7221aa3bdc5f322191cfe02f8db8896f0e3c25b46cf96da001a240c481000d027604e90748d5315043d446479e36001a317ce0b0aea1ca216ac63b05a90b2e1658dfc8c5b1474839462788c2404a2c1c881111115e609c90208a9713647fc453b8a76) (q (ReplayFast.packedGroup 6 0x257e08787a31c2a423a4acc19703ad25262cd8796925f098c77d491992c60d144a9490b8c2e3e9a353c4650d4d241e35d83611af5241616b891883c702cc0f1807a917315dc45c48f384c609a44a448db81b2109a466c463125d22e62be86409123171c331488f8b720b4a444c62b2001221e131846d0cc5160630388aa8af715ec2c08640910314b4297831a90e319446a841d18a121b2c09081d105a521a628e852d08491a9e05986a690cf182c73f445988b2001a431c6af0ded053e1ad8629029d2176093834f1d3240b2427c84f10ba332410d8b9a90bb085c10c8bd6909f2fc467582151b210b2616382c91c19212e4258a3f0c5627b2425c6291f991f7602b84d50a661f744e4484588d23dfa421c84305c60b5c4824843933a0b6c483483b85d20b8c170890a80e320ec41a820d00e120ee14d829f1ec920e615c8d4a903b2df440e8c40906f2a0454882a5154120d65c88ca9042632fa3f5cbbd1a31114602385a91d6d056e1c7815a83f70e341c78451000d056e1c687eb000d05360a681fb106a07e40ad483583f634b41078bb683f7084410981fb175d20ce2bb86bd20191fae2418452817b02f43f548318562357a417c5f30cce38ca3f5c7eb105e086483d482f971e08045d5482d974207e465348299052296c416820d05362b4a416c29b156d20a64148a9f04262a3a414c29b04322b4a412c07f0bc6077a411c5bb0b5e0542410c821055a0a6c62f48219f16310240fc29f1521206e1b5881a903b07e461f45dd903a1774634481d85360a74623481b81ca14ca40cc12f06390f7e1ef8fd2902f1b4434586f6862f0c5c715831c86af25444cb835b13890d36452846d113d0d261a4898d131e0d344cc434986ae0d441a489a286af266c1ab89a49027150427d8e78901306fc0e28cb28fd702f465a8d1f03fe2f223f0c1ef1e2a07b409c85328ab7257c2ad87e106920d544b247e193de25823e6c7cd0fc2326c1038b948fc308641008bb08f9b2f8466a81ff1a6115e60f6857903dd1e963d28d4b053632da3d2c2af053e32a2060c09701811e1e3c38345068e25623c3c9dd068625e23b1c6730ded028e39280a28e63163c0e18dba8e2707fc1018a948dff07fc54e417f804e05fa37ac4fb07591bbe2fe84288d9b13ec27346bf8a0a0fb234fcd3d17da07fc672463d885640cc66045358a6a2ca2319c19705a518b62cf859d1cf1177e4ff882e8bbb0ab465d4085801a021229ac5351a09152e1a1833712cd151e31e861e8a6b070c643436b8942421a08ec36b023a2bca11cc239047e29d224ec185093e12742fc8e4e89ef1974517419183620642276c1b10e260642274c49b09aa132c860907d007a0fca1b5c40b06d512de24f849b0b3a1a7a1bec37d151111ee0b688ee832316a40c84477807a430223ac58f035616a42e544738d0e1afa238c04700cd112e11c90b0880319ac1f8c5f30c810f3e02280668713073453f437d854e0ab4556814115050dee265903e86330e2418c8470861b150421442ff8b563ec43b1863285d710c47d881818ea21cc405a415b83ee2f620a6cf39029a2eac1028bbe829b086c1038d1a817b02f4105821303f2328a05ec0bd173a07d45db40bd83f608345c640958b4e00ac0e183cb1e8e36ea038c2af1afd01562008fb706f6033c0ad818100aa0ed404a90a108e64334038867306fa1bc413e870921da0d9c8388f3320bd02567db8055076a0604200815b019e15441bd809502f611ec807856507d61e1c02586730de23db413e836720e20cbc0a68deb2052126c70140959f6e01541da81810802056c06790110aa20dec0b8850700e2110c3438de7061a01fc1f880951c360ebc2d28e2f0e2102563e68dde80e3141c401837d0f0d01560c0815b019e20242008fb70aa20dec03880550aae05ec05e87cd0a120bac18680950a521bac74a836706d20eec18782ff13fe0fd436585a1045102560ad837b017a1f34067807100aa155c0bd85091f6e0bac2a88181061a0f3c26a844b089a0254339870c889b1a1c24b444b8de21be480f43cf89ce14cc02b8f6c861b1364082906d06d204bc84e42eb8aa2149c71c411d881e2bba05ec07106f601542ab870b02b6033c808807106f601542ab817b200a06047db855104b61bbc37886eb05d61a1c04a85270a5e100c22580bd00a6139c274811d21ba0ccc8178a450aba1e643b4837711990bae1bd807100aa155c388409588a202543ee40718302033c7db837b00e20bac38587110dd61bc41fd8687012a177a175cfb707f606041bd847505d61c2433e842885d7033c378809505d501c67db83fb030210041bd80cf02b61f3403884750aca1bec381836704fa0e942128fd30d9501c60ad837b0f9a3edc1fd818108021544067817b0a120c341b1836720da1bac37c86cb04fe0f3c7708071039a3db425b43cf82763f4c2998495072716843e2430d82b60dec067817b0a121f34200830d06ba1b2c1c982ff0e1a19f43164393825e056c0678fb707f640442a8880d07263a2c3fb439386ba0dec0978fb7030211dc386430d825e056c1bd80cf02f614243e68fb707f6060420083690dd61be413e832f074a1774365831f1fa61e9424a405583023edc2a8837b019e056c02a836906c61bbc37886eb025e1f74175817b205e23cc37c8509092e114429384031c6d) (ReplayFast.packedGroup 6 0x116c27c88dd08de1c1447b49c7a1b21bf447d80bf0e0a239447b9017138e1e3268fc16511290a1e0eb8287208528de51b81f09a3b3304045842a9a37220421243f5871a0e2c1f5431d82720fd470a802306360a3418e49ed890a27b235ac5050d6934663d690da9a2f14e429b8a34956b356c1798d4494ff00fc53f4317883a08aa09cc13900320c5a0cdc19d033615dc7104a49956a2922687c289143934361498cc09a0b42bc7f14267873612d413384870d36258a042c01301093406859855c98433a5437b49c7829e22c249dc287033d1eb636187ac926b156423785c7216524ce3258d6a925b180c29946b58d623a92085c4d10d6a3d42083d0af026a041c085831783ce0c5a060c0c1138d23364968467119924b649d846f12591436499846d0a1924ce49a8467126524a60d1892893ff1c1c80442dd9be60b724e4c2a71841230e0138e1e84cf1414133488f8e0e1c42416c4d71391006e00d89fe8db31ac4447407184b601c2228c1b708a10c8636c83208fbb0e4c88242878d620a1a3acc4db0fb905fe0db817e8a1f3cd4416450d88be24ea25fc3470a1910f623488c284af095c3ac843c86a70d1c25f433b86760d4a286c377097f1d9425f80c51cce143c2868ff4925f0d0c4974cff991206fc595443588ce18ac21a4a05944227c4502878c8ad315142b4423186c208c267ec5f30dc90a16093828499db04f41664cbf9ffa3ebc053498f94be07fc5464957868e263a48dc03b1e5d0b7616e891a8e0f05d41c18957119d0d4e1a98706953f126c54f475d8eba09aa65dc33712b9255e0b88956866307cc198495785c641e2177c17505dd1c1e1a8895685df0bbc38388ce85df0bbc3818cba85df05c40ba82ef111532ee0ba88f895ef2bd4581820115ed1826206860899730f246d54cb58056070c651c3cb1fae1cc2647c46d1189227644e8e8f114105762cd815d0b5a374c2004b538132031a123c24716a5303e2b58c0e824b04944784c0f8aea188259bcc0f03fe3002504cb3715f5117622e846908be28221ccc02d07313216071828e96a736245a983c91b05020604480810a0a00f41f54b37966e07fc58b4c758a8a41a24d1c38d071e268a637c545219d31a654a8ab90416299222eca0b08ba286a389c37d0e2629925c8ccc917ae07fc69543e987d23a722f3c5e71fc12d0e5c88cab1686070c6a845e78b6629dc02d85e698cf16e47484c558ad615b47ef819e98a707cc0f7405580aa3602028c04d00a1311e0238ee698173c543218e4d1d92302a28ec51d1c1d30ae28f8eec8bcf01642f34c1d8a8a4242605c5b708a52d561578d8e96a3443c82e81a7162d091e1238d8507962d42120c2411839091e1e283c716a909061238c0b0482303a123c24d048e33da614cc2119720a746224c2185360ab46334c1f830e371a60ecc211a02090c6924bbf977e33240e58b16977f06fc0e08b5492530ba441d82e7125114d65df85349823309c5bb82191801303610c8bd0977f2efc0d581b7162d17262c781c30b921cc25dfccc916aa06a468246cd89361b325decd8b198e08645ea4bb78bfe3b6208fc11f0236139a0f6c1f303d92ec628183a503e12ebe2aa90ee8157203435140a78f460b42001c0a7000602aa5d5cea11f250bfe2f782fe97232e4458b81c919912e460de81bb16a92e361e183aa970317cc335821d0a921f8436a83a90c351d5e02280b4815302a479d8756815300c40544b6d8a8a15823bdc1f30ef5238e01580a10e61049609288e293d3387c4f483ce8f433ba43d085ca95e3001403349d7811e1e9a4eac03308163c2c0554181811e0644024818092a7254c23690188f4f0f144ea460981561e9c30449d5881616345a0496b83e6187a4a9c8e308de234a480c2e5120124564ea896a867f2454481433d92a60cfc19e490585c6241212fc25f1356288c13089d68c0318047294aef88d6238256cc5f90c06391c0f84ad382da23d2565c2e3128d28de3018e128b03291c2c08a36956f15bc71f4aad8c021b6a13ec1f304f92a7e855899a950f2a1c4b04a9186b60dfc3188f189513250c30389368fa31f446654a839452181c50c4a81999a2f6c0ff8d2e8d9f226c03188c2863b0fd418e46338d7a18ca05dc0070176056c3674a7f9e0208aa1e6c3b107990c76787831c94eb06a47144a4583f63d3a41dc36d10750e662c683988e6300ac398479b805a1e6a1d0c58f0741140e0088502850f15dc82841d583aa0a1a520c32f20b528ce2c78f9e945f017c8624a019c4a0fca17fc43104a20bfa4ffc13907fe39ca224c5330bf611220f1c4f103c527be2a886bd218d11661c6838f08b115a6166856893db0e6c2134195821e0654168488d868a223248cc007090607ea1a0c4f10ab908fe11f84c2867b24641a0833d12b9113e1a1908481833d8c098405780ae113c06049dd89361aa42a089cb87ea412a4e4c6b11d0e0fd475f49c58b6e139a4d2c49b2156380a4d1c453000d26763078f7484cf121c133499b9c02186a480c2e3120126661a1825d1df5263e1a2833b12a91c562348714859f0bf418082ce8d5b1ac4356902a931b25841694953868a254a11fc23f21fd254e1b683411f2e254a4bcc6b320b10746359810503a1259e4b082d0916b0d0419d88b492c7242c2138429073a3b3a4b0c4e70b7639820eac18303a9))) (q (q (ReplayFast.packedGroup 6 0x15bc2bb8d1d0cce1f1c36b84df01c203dc097880d04520c2c18e804d00b208ac27c84d31eae0eac04e80531bee11f406d90d080a7001c333842b198236f42b787c71a3a1b5c26f80e101ee04bc4068229013a134c7ab83ab068a15dc185831d009a041c115854309f2014c27183f307c619bc3ec87d70df60b723ebc3e302f62cb475182d990860b6417082e7122d199e00383451a3a10ac66080e11b7a1b5c3e380f70a86014c26f812f101a134c7ab857d0aee15bc27184d91c223c04310903d0cfa088c185809d063a3a3c23e804d0cce0fca3e3c1190855006e003854500351ea61e185e880a7001c26f84d900a638546f4802282b30cec4ed89708267001c2a190ab09360e0c1a287071fde1d3c3868fc702b20cbc0998eff1672206c08486d30dd63a042dd8c1e82670e0c2a190ab1f8e0564099813d134905663ee861a8267001c7f7841d1f1209cc67d86c507063f1c36087070e1a1d3c34d849b068a0cbc110821f121620840ac87a909c61f1c2dc80591d06376c40686eb02661f5416b89f70caa156c41f47d5941a282c50d846514451f1e27186c50d8216fc374813d10191ea624d870710461b342dd83bb03ae097c50682d713ee119c4cf415984e6126c0ac850d8b760b420acc00719f61c1c386834509c604140878ddb101a1ba47418ed504be2834171850c8267001c2738baf02b204ca3d2c5a10c711e260d188f085d30ba441d89ae8f0f43a446447758d5e1c42399c733103e2a82399c29b055e2b52370c6e114b51c0e28486ca849309245588aeb14f91b860fc8a8e8dbb1fac410829b053a15c235fc5b908011aae3c389148c8f1b1484f45df94ba2a2c1058aaa8aff0ac440e4571987e07e45be455f994a08545dc455999ca08545f6417f879205fa287c8351a8e082c5e74481839e179a22cc459187d0fd61fa8ca688b3313c1038b7c87eb33cc1038ba087cf0ab463682010536315a1c7c987024b181c4bd407180e21e92034c12500d20e3c23388e0871f01a446f438d8fba39221c5c50f179a32da1a2c34509f2211a1aac14102d50d1617187ed205e21cc16b85de853306dc58941fb8daa42fa0f7c299185105e60c290571e6e22aa0adc56b1eb1034e00381851e49008659981bf1925007610a8ca0802f0cbc4554007a05e001c43a400f89f21c42003c007068a003c0f787d70e66005c51a886510a213c40bc40078fae056c06d838b1fde15c43eb8733002e15fc30c80d3000e13e40108551003a268c38686e91ffe3b7c09781f1045107be0ad87d7000e0e2c1c7838d08fe3b1406586be801f008443584a3001e034c31287d702b6096c39980170a6e07bc426885b1ed6156449a8793101e1ebc13788150cc107be275801702f221ba007c15b0fae1ccc003800f071e07ba0bcc17901a618940ad825b0fae3d7423687930f5e401c33188ab04de209c1aa88550b8e2042069c15b0fae07ec069845883df141476280cb11cd056e0bc801703de056c17187e882b707bc413815b0fae1ccc1a2885f05c600843c483e709e20c8c3eb892f02c61f6a1f3c46d00421e242af87930f5e0d5417187e286ab1f5c003850508fe1f541fa86250b82221a1a2c02110d507be0b687d682b7056c3eb80170e6615fc2b8861882b708ac0ad417989f221220adc57f003a07ba05dc3c91ac9008600b87d70df6120200bc703068a05e401080170fae209c0ad80ad0c8e02ec39984f910821ff441e835b0f1211a47a08f42868b1f5c323887682f3005c3eb83450fce05e442043458042005c00387d7104e191c05d84830aa20e2c39987ef1fd62cbc0bc8369105620f43ba84691b320d543fe40218fae444c42a40178fae246431286470176444c1c5801710a61ffc42b86e11cca1f8c5978850802f1f5c3238017004205b43f84021802e1f5c43583451232189432380bb0e6600821a2c017000e1f5c413834510d613c448c86250c8e02ec2a8878908d21b741f387db0d563fac3fc402187161f944008b2f1cca28d200bc7a910d61f5c32380bb001e008400e80170dc2201a3d4c7d7104e056c0568647017621b4405873306863d0c43080c50f1211a475746e189e60d1c7908e5f0f8e1b8431281fb08b2116c05687a903c925a61e28b5e844f09fc6a941ef83de05360a68227115525966548cb7054a31024aac96512aa274c1a389d092cb25941a18fca92cb25a41a2896499770ce465d4b2da1c61c2a264d0fd1b9213224fdc25b165a193a4b6c9fb20c225b2621c1851e1d2dae328864d19d634540d48b6a96f32de4641824b17f52de6128824517f924ce32d8d671ade19346b8465b8cb6195c3288d748cb724cc6b4464f8c9e195432d8db4965b194c32e8db2945f28bc6898b2d1639285e8178a1695df06dc5c544058aea27bc2024ab395663f9254fca9f16de086c6034a9f842e08545bc49c987fa10a2039c0d70192268c03949c7812e3c546f28532933b154c54f90ab0a6233f430d450d8a1a33ec46642678a82099a448c2611121254e34d8432829f053c85c48f194920542053c00d0042038405348d7933a08aa3eac00708fe07ea399c38b1cfa001a27cc17309f11c164a988d715de23c237ec5d5206d0a664e482a90532310a27cc1771a3e23d481788f90faa436407d84f30dfa23ec4e388c11cb20cb429c85370e661e3447288ef03ca) (ReplayFast.packedGroup 6 0x202e1b687070c921c3231cd0f1159512fe16b82e3117605b448e43a385c61c1c1d18940889319d408843a38e0e2b4a1c6c1050c71092638388f481871c1c0618ad30745030e1d189171216030c124801704ba05b481788ae8493096c00b81050d660b3c0a086dd05f60dcc5e040c3922e0e8c485810506da0c8c25f88110a121acc22486f9018605b40a08121071a0734124438d9b620b42124c2e11151030e48b881112160db41d18323097e005c3598105059e142405e80bf0892030c2a8880b071a1eea061c0170d66041416788eb0a12052c05f816d0282030c4058821017a1eec17d838d04923eaa475c66901792046191891712160e8c1b6870710221c2c83f90810c4a40bc475816d115d23ae8178343123205b4475481186da2042224c7070e1a1acc08282cf0a1204bc00b85530daa0d7483f82d30b7205b413e893310b205142244933951a05041568394923302cc1bb873d0eca144c062877d20723e32485c2d7121622ea48bc8c1121705b41d1c90b07460b8c49f8917002e0c8c275853713320b8c48949178e0e21d21d1c90b0e0e0e8c43ac2e312810e8e17183a30a86005c48b894705ae24741ae8553093613ec37c8875122629041a187cc922f0c8c1a3835306ee424c00b49159c02168c310490b85c62482478c8411ddd1dd63ba8ef68c7314240a0812089c3154c28487c50c72138442c48e789e6273a442c0e70045202e33a868301791ffe07a82728cb3141435783450d960cc42e987fe86430c843f0464f81b610a20f2c665192e0792308c4cb093e202a241c93313f6196432743798fae1b32196cc9f173207e4658410189061c1c0b681730c2204044a082e3144904060b9816d068a0de4516896f1256287c27780bf09e628844fe8101065a283c3c6911086f305b41bc86d785c6240a1bcc17302da02fc198861515960b8c49e89211cb20de429b8463127e27b44984483890605b40b98611926e0b8c50c448389060d141fd8545183a182c3088173110a04bc36b48e1928605b447b48d785ce26b2138c5090e061eec76d41f383e609c245bc1f31c2d0c760f9831c871b07cc1c648ab83e6271a443c1f31e79001e00388aa8fff1ffc455426784ce22aa43bc8d7115521d60f9899c90e729fc4554317862e22aa09cc13911551ff63fe88aa90df07cc607486d83e6280a0aec1f302b921ae0f98c0a90cf07cc633486583e631522c0c1f30b0121860f98ab690bf07cc5b6485b976222aa356c6ad11551fa63f488aa8fcf1f9c455485783e6266a42ac1f31be91f860f987e08af307cc2bc485383e639ea3ecc7d91155151e0f985468c5f07cc317458b83e6162a3e3c7c7115521460f98a2a909b07cc88447dd83e61f7230ec1f30c3921260f98e74908f07cc722484383e636fa420c1f31e2920fe85688aa907b07cc76043a5874a22aa41dd071115520b60f989be8a9307cc2a4428183e60a02415c1f31a45209e0f98ec88f8707cc3e1482383e63ab2394c1f30e510e5e0f98396903f07cc6f2460f8c1e22aa110c2211155087e10f88aa843b087445541e983d222aa13cc1f304f109ee0f9827a83d707cc0f5460d8c1a22aa13ac2751155185630a88aa8c4307cc310422b845622aa112c2251155185e30b88aa8c27184c4554223844622aa30dc1f30c3515860f9856084df09bc45541e783ce22aa40ed06f148d205630f8b4e902305c4388480f9ada318c15c8cb09017160c403c7d70d95138626784e309c2259a400c58505a5001e0038c428fff001c4b14267800e099a3fec0071a091fe60038cbe8fe3001c63747ef800e2eba3f6c00713951ab600386ac8fd3001c48547e7800e257a3f2c00710591f8e00389dc8fb7001c43347d7800e3a1a3e3c00720550b5600382d483ab001c0ea47a3800e39ca36bc007217519be0038f4a8ccf001c7544623800e3af22ecc0070bb1187e003900a8b0b001c3d14583800e3b8a2b9c0071e0515660038e8889cb001c74042cb800e0b2a25ac0071be111f60038dda8883001c6f1432f800e1612011c00700450c762b990a485b72c4c0d98c8282cb2bd40d98b8a82332ef42ac821704362e62078c6f10751002600480f10012139426f84d909a60cbc097861f0a8a162c365888e82231c1c38640f1990a0d52004c4e5023234740b2835f085633046de80f109f2002408881350dae15dc81e84df09b215a20b2cd1d01e213e400481190e1a044627284d30cd219d41af8fbe801310ac029800902ce044208cc42b00a60024088c119022103c668e842b0452330418984df01e2428c0a1842a81e3330468e842b00a608a41858313001236f436b857709ca137c26c8165115613e411580f10222058c0b3831d0dee1d8c13f85690e220b6c8758705020d0c762158053001203c4088816702ca22ac11584f909a6139454d42db8dee110434841659a3a10ac0298cc1001208a4185800b09ca07cc1388ef7023218d427284d3022205940b38a9a80a7014c68e842b198236f436b84df01c21f1c07b812f101a199c78a822884e3188c11440538cce1f1c27c822b00a609c416c40539a3a10ac6608dbd0dae137c07087c701ee04bc40684d31eae014c20a854309b20b3425a866704520c2c27c86910e1a05d4083858305c60b6c45b4107820e2d546634107854e0aac6744053800e0d142158cc11b7a)) (q (ReplayFast.packedGroup 6 0xcc2c6840b06310b3666f83c916450b2627286f6846708cc5f141b983722d2a124c50901ed04ce20586cd02f901860a0816b001204cc1a282cd0d5a0b241c9869704421c1c33a86c702c2092416b89c100c2058c277887885af054416b8a4884930b34164816b02c20884004867b1f121b1c33a81330c2a13e40ef847702c60e3c3dc83c10492117c476438f89f20b2400481630c2a058433d8f89071e0f0646282e311050e3e383836d05c602c216bc10d150d04ce27c800902d60e4c16482cd068a1ab434d87c7071e1be400b816305ae0d942ee88b502650b5e45e82d711a10e3e27d8555021a1432166c2c902d60024309870709f23be40b082dd0cd23b4c38542c9801213e400b82c9059a01e41c783a182da22521c7c0790dad0d4603c8984859b27644fe896f069e1be41b385dc850b0c8c14242c989f20b24166433b8dae25ba166c2cd120225ba166c07903b90b2627c816d112a01e421142a18e0e154c385428789f2078c1c7846908be2352139c45d142d065e383870a826722fc4688351115904c64aa815906760cdc03c895c818325940608c5f05463192060c2a11071028605083a0810702846dd40098f0e00240a084fb02662d3a020c8d7128500263c384f902221abc2a980170e0e050414387a506d6010409480830c7204c4365859b02c6065c30785450182002414782910b5e139c00986d10ad20b3413983c11c5e08be17088a68183154c1a28361021a03042d781d189ca14ca0cbc707207a1c140348f8520460a441da87d2826301040b187870a0a134c0a0804102c20a1c3d280830c7204a427c81110e0e1c14307813107f603043ea83610f6904c62a2837b0fee00346e740c18d5e14b41fd86f701821b643204083808204a400b828706d61e940a0878709f204443578553043e08841a2814502c638040cb86170e7a1ba437586d109ca373c148800d021204c435a863302c2020c0e882e30d9e08bc173899083a324ac43d887d03a232b41568c6083a30cdc48941979ef642a436540a983ae1ef2020c28709f2044400b813d028a02a402082c8815313e40888553027a005c143836b028a38040a087a50f0e074416386af043e088481e904d2152186414a86cb0b0e168c009800d0a0a02a40cf8f9309f902a60d181d501ae18e40cb82ad055e2e2463b8c5d081602a20cbc197056231345be8c49078a27520cbccef196e338427b8ba08083051409e84f902820a1c3d280170f0e07441b581110d5e154c1a2861700821bac36884e51b9e4114009800d021216ec2d981971f2612fc1708f9505ce25bc85e891e80830dac08886af0aa60d1470885330e7a0b341ff863904ce141471786590d960a2c34882c1208234640208e2483a30dac08886af0aa61c0c284859b027a051470182c9020a0e3442c81d10b5e0f74375878885930dac1b182910d221b4416642c78e0e05ea143c14109f204443c382210e0e05ac22783930f061b1c3468577207a13843d8828702f613e41108787022205040b583930f061b1c227868d0aee40f427087b10ffd0a1e0b184f904421e1c088814102d60e4c3c186c7089e1a342bb903d09c215143578553068a0a1c16381df03ae19bc2b482cd0592205a163c55312ce287416387bd82a212fa143c16b0726088427c82868f63058414387898a8a1abc2a9838d10b21ec467683c0850f0a1c3c444e189f205040b587870d8e1e0c2d083930442044400b87bd02c2209427087898f1212fa3dec44f207a1abc3de87ff9dae0a1c16c47bd8aee05ac34683930aa61c1c09e817b1c221cf42b483eb07de205c271807d12ce0d8a3dac70705c62334482478789f2223a3c1c6c5111d1cf620f87bc8d9b3cec00146a98d1e39c227ec1d909f918e631c8c4b056233a231cc2ad055e31ea27ec1a5097f254403c89b088f703440bd444f82d6223c363813308750e8e1d18ce9197a0a9462543a3874635f41508c7a887b1c1c51243a385460ae4635438f871e18541d188d908ce23521d1c46f08c623a21c7c8df08c6234a1b6c43d119109ce1b682730f0d0db6464846d119509ce1b68273219a323c50a427384e6232a1b6ca471426433413942e58e0e253c03c89aa84e7232423388c684cf1c1c3ea807904ce291c4bb846312fd099e383827304ce11944ba427388de119c4b942678e0e25f403c8a1a83c71c1c4498079119104065418079071d030e05b8ca104322ed205bc201040e2e6a03cc2e503c601e40b688f880f3078c1d1832301860ce405b82e10a6e13ac77d8101097e1be41c6909900f242544e141e381860e8c05b853706460b941718101024e244c2278944816f0b8c23d80b704e6244a05bc36d01860bc419882e505c6040425f83a3024e0d14139888b128a13ec31c893704ce1ffc27e893109c616140f180b7127918e606182e30646049c08083a30a72113e22786f9128513f635d85530d9a13ec2a1849b04ce1aa43ff893103c624f44f783bd09ca11f416642738a860b941708101097e030c0938339068a0c8c082816d01e613f43c188a711f237743da86f9080e4264139873c88f711ec49f42738936154c0b68fc301e62cbc27e88590f7e239413985a507f60eec1de84e508fa2032080c6391016030c178814b06da0d9c25f83a306460b9472c82f90a720b8c14f828311c20404445897911f1) (ReplayFast.packedGroup 6 0x20ca1c9c5270f8a0e4c872469d86fa263c0fa81f914b1024e17e83010125001e2ff80070fae27121bcc3450d361a741bc83bf065d1b6e19986e50ab5088e1118ad904e51a460028f3e80b7016c02c87850ec1157e13488ce84e309c4348435b8abe2f1217bc35b05ed1b3e343867d023115562aa8d0c8d9b06dc64146b58d6a33e40d48b3e8d6b070c0d58b2484e309c468581a916bd09c60e182708d43070c0d58b308d23334c64481b7163119be5d28bdb05fe2f62264c4c90cde086c10b8b948cdf30346614299994202dc67540c38d1619bc06182070532320a0dac1b503962c42345cc9119d606dc590466f97362e2c0db8af68cd7327c1038b988cb305dc0ba827c8c6f0c9449045698ad231a41078215151910fe3bf843e8c6b0c944604633895201e444a861989520584308c2e3111512a627c88ce881314dc27589f10f1e375c25382b10951047608e8a6b14de1024536409f813e008a2efca5714e60a9453145dd83fa29622b4c56918d117462ef86e103fe07d453045bb8b7607fc1018c448b77316410a8c3e8ad3297c1048a588abf353c10a8cb08aab10ac0708cc08a1b08245cb44fd9502157c10181fd173d13de58f81fd167d13be35e90fb0b7d13860e587c889bb1bdc77b8842899333545f082151b0112fe3df889488bb195c3288476869b0d34451405d899e134c02e444f966e1172102c205176a086c69f4205840a080c5f8401d97220074101844e88ef2fcc6ca821519e1117e5718a6f042a2a7222ecb7316de07f45bb444f83fa2e6a225c841061e110e42088431c8e07aa00ec01d176910b654f8c10829b02747a6814c88470ed471885e3158d101629c905487bb13c438a43c1868a1842080c38302010e3e1a28806814f0064053410b8d5e042a11bc5d512b1060611b818086db1f7400442118d2608421b2c0bd04490d1e41e800886773cdc1114187830e1a3c1974321868a1e7218ccfb50ad10576335815c860f13743f242f7816618c426441098c6e0422174c16711290b0e1a3888c8517096c139c635045509c60d58b2a84db3cdc33e8228846718542134221878a0f2c59d81fd1635087e34586a084230c545564197832e2a3454e82111529065e0cb8209042e2b220cbcae3041a2ae2042c3e3010a2912099c76b035a33fa084c3bb0ba23b52072c0470e96112a058ca4f149a14ca054c6b30e05028649482e8813321042144093860e0c82040c85101b901ce39288c2808313e408982e3008209bc465406180c20abc14d8ad680c32a8c14f8a92805f0d54660400981320204004860d00c201cc347834501523d5437c838f0f8e1e9427d83930632185410f822109f2005c2a18eff167204c40098019021210144f7881b018e29f45588a8514d22a645748abd012600bc05040998012183403080730d1e0d147aa86f9071e1f1c3d284fb01ca0e4c30a8555002e150c40683491dfe2ce479184030809020603080730d1e005c819407381520c6403080090c26183411084f90102005c0398271032e0d142ac86690dee1a4c2728959052101ce00b8099010202a418c80610012184c30a860d09f201cc05881410cf618e2058c45b068a065c33485590dee14b434984e51f060a4476a83b7016201e419d40b18e0e09ca039c017013202040d180a90632018400486130c2a1834324821f04420d1427c86ad0df204c40eb81df100e38bc553867b0cd2134c27d826d0c661f1c145891b058e04cc31c8073011a02c44188c60816308cc7c880b08267316c69a82b9193502c66ce813319ad02662aa80a900c20024309860d068a005c0b08129069205040b18f8f028a02642ac867b0cd21bdc2968dcf09ca3e0c7b1409980c20dac00486150c1a0d1438384f907ba14cc04c8f4d08861c2c3568e9b0c7202c41b688c481631c1c17180b11105020600b8080850f15648414081801219ec33480810586002427c806101520d14309860d0ab21bdc34982911b9e13942968f83057e057c383817b20660dac82286390b7a0bdc14342c3801219a403080a9068a184c30680810ab21bdc349829109f2373c272867b0a5a3e0c15f815f0df205b44948364857f006400980c702c63d8a040c0090cf601841b584f901520c64309860d068a1c1c38586ad058615540b0812907ba0d240b18f8f08460afc0a285770eb2382c2738379010214147b983c08693043464242bf884615dc7058009068a1c1c27c870b0d5a02a418c82210d960afc0a8842d0691108e00484f9058605841a287070e161ab4030829108460b84173887e87bb1a4c36d42bf801213e405482c3068a1c1c38586ad063208843658ea7057e0f72161c4f901520c641108131097e368c15fc1c7038232b2054c06105f61f2c18c822103ae018418c822103360544054419b857e066a054c4f90632088405481610586002437c84f905d1021e1e1808686cb254403c902f135d0b0e03082fb06d6002427c83190c2a183411083450e0e0d941b382c305820afc2aa812902a2075c38584230f4a1a3c59c90490d8e20343e380190809108e383800909f21c2c18c87bb1d4e0f7627d83c180121c1c27c831900c21c2c13889b30cf618540b183c107ba03a451a89bb08d218e21eec9b30e0e0f0407480eb0c7202c448443c18e0e27044778eb9113d0e3e18286da863319d400442d7878a))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec18183cb078a246c58d413d89b2137c5204131803603b4038870704ee05ea094c37d0dfe29ba061c189018502f605e867d003502f619882fd05f62eb414d829d017904867b981c10369046e70889148207184446740ed82c6233c0b1861100e30584873807907410106020808a805b00b41e480470e96064a01ac0350cae1944678403599ca192c673400d801a050401a86c502d500d61c18707006a1c2c2a9813d028a050403880ed0012005c006816b044a12dc77c892c80e30034038835481db05042ce80ec806b0e0c0068345006a11242cd867510c221b42a9833112d637ec3998093825e15143f640358706024c01a86c50b3a12dc77c86a3208e0a842a187e0806b024c01a80ed801a05aa049c00d175a0d94038829f011501c61c187070c8d00d60a38383001a1c1c01a868300e21b14399806106621c3436a809280e30e0c383909e806b051c09f800d00e220a4362859d096e3be4416400d87061c1c00680350602427c388867506c902f60a0845881170fd410081ff0432350201ac3310069010615782a2806b084c01a8fc3001a05b434c8213006a3f0c383800d0e2219b4340800911de05040b081e30a9a27c4076878f1bae129c1c88639055a0b0201ac035025204c400b8707001a1c44336909f00120514020815f05b901060208364806b04c4006801700121c1c84f87110d02051409e817b006a03741128041868a010437386d10dd617641488fed208901061b58553125900d6383817b027a0514098800d002e002484f87110cda0dac2a98345044a00d420381f5013a02842ec8532806b1c1c0bd8035051a285a01ac017001208943018eee801b050409885530d921b0c05e80170012003437882b90dd20a9437c82130236005c01a85ad06d6002438382c704de263407182950ade22e42f48c1d08fe18e40208943011611b4493807911fd022e48482e11249010602082e705c60b9423689a6806b0dac1488c850ade139c8648121058e09bc16c400d857202f400b8131006a040c045800c8207241c71d815e801b00d41098e41026202f400b82b900121be4383828f001a058c13f85e31fb2040c22685450ff5040e3838639084e1c1201ac131017a005c00486f90aa6046c05e801706d604c408182b90426050436485530b5e002437c86c3058e09bc16a80db0c7200d4020894285ab167c70c4035806a0abc1568c7f0c9a320215cc131017a005c1b580090aa6051409e82d505221a4c15c42d5826202f400b86c3068a0b5436886eb0da6373c8228583002629da16ac1310aa602f400b836b001204f40a282b98a66180c112410381c632140818dcf0dc907d61b280d70192180c22a411b82820dac364821302360e346428120823705040a2816d1c821b2438383e502361eb424a849703e90ac617382e112550a961b581290692139c7c781451c0a3b1c1ed83d7084d02f609886f901790a8e158845882631c1c151844902620c041b24131826211241b2428d80f22402098c28d0e0e1c2c362813d04220dac09882a4806b00d415c82c1974233d46798ce10b22182215cc03505622df46248c4f18a2165430442a58c061fd2151c6830e190a360b1863284cf392c0f842138d1e37ea106c68304f907e62ac86f683eb1c1431c413186ce04c4088ca99055e2bb2081c2c11909040638782d081cf426407382e302da244a073c26321320b8c0b6894281831b5438640bd8036030407380bd028204047c3883504260a745c34101841a0a6c28740bd8182006c05e40e78036030405e801b0282208205ec0bd06020e0c19840c1870625ac203801b066204bc0a0814501ce0404081838b0d3a162c42b85870b4612ec06083050e7a044440781f5171e32cc64a8caf01220f145a041f585720e52088c1410222082c0fa82b916fd04460a0801b065a04445be8b971736129432e8a42822307e461f8ca1193a129432e89d7078a23bc5fe8a3101920fba060c38b01821fac15182a50ae1040e00d8331025e051407381410602030408188370416177a081c331025e0514184882d02031c1c2a9870c81cf25ac1c985a1068e215c2fc85d080370e040738a5500360db41a3401b87020cc4097814501ce0404088884902060dec302801b111d040e1c08141028a039c0808a55022225ac4368331025e1c1c29384190bee105c1fd858b111e1abc08180d507de099c1d182fb0c821dd2080c3810201039e1c080e70203058c13e40e7870205140a0870702021c34388827d01b60354848842907fe149c3578553066204bc1a2870704f6210414082670a0a178c48790ed09c641dc07382fb0ee90a0634f86e1043219aa081c70302f5006e357810107020514198812f02820d1438386cb100a1dd43bd85ad0502167c16a801b0bfa193c13e401b8b3e05ac3578553025e0d14197801b0f46127c219828d082a31e4133839f0bc60f5c011810305b10a0621380db050209e459a849482030e040808a1900f225ea080c38104fa0e040b6810112860b8c5144101870205b406a80db0e0e1c34424871112d604040a28331025e096c20983510879104e3578553064614e423684051c862bcc3c787990f2614cc3bc87690f5e0fdc20986650cc20e441e485c10c4a0fbc83f86f706660ddc53c892284032eec1008bf48dc32e645f6820117651af635e85bf09c6) (q (ReplayFast.packedGroup 6 0x10c404d8b57014a36446e082d71b0e00f40e082511a0e073404288a0814b002404d8b57184e2f646c5808f07120294683409b8012309c6c5843117b2023c312809b1b2204a42cf80e507861a0c3cb8d0703520942094c00917b2362c0248d87084e1f7c20583e311bd03960048d8b15c62b942cf80e5034606a468386830bcd03960048c27086218940248ae315ca094468381cf113a179a04dc58f0b4e19440e183cb0f41012600481e3184e00345ec8ccb009236442c78207044a2d5c06d8d8b07963ba4390878b013636546e08fb281370024072822516ae003410380491b22332c0f18c27008a036c6c58129045221045ec80310b1e03646c38ae315ca07cc415886b0016026c36a853302e6341c7558ffb1d8a169425883ac82e7002410380491b22332c0f18c27044a2d5c022800d01b6362c094822901ca21ac5ec83cb1dd21c64395808f02e602d412686f11b0105ce004822516ae078c61382070092364400680db1b16011466580e502e604a413d8229085e10c46ca8eab03b5081e00480491b22332c00681c3042501260048ccb00922d5c0df800904ce00340f1804916ae167c6c3858717b2332c0188c27040e03661e3840b1e263ba2024c0091996078c6138bd9011e003406c83891b16341c0248d95014b069c12840498012078c613800d0712341c02480d91b16099c2cf88db03a6361c2c38bd9199600c4072815b085e029412680f11b010296205808f13c202d4397872d0ede1c946e180a513be05dc13d4267801208a400680e515c62b942408d0704ce068c13782851b2a16b40f98ac1204e1794146c6c51ff50a1600481e3184e2f6404782850019099e004800d042600240f18c2715ca2b8c072800d0902341c6658bd9011e06a41338d95050b0944103426780121b8c7fd425180920944175422581aa0032109c0d516ad081e06d8d8a83eb06f466541e38012033c13940e58012078c0728207040207d46c886831fda0372100c009044907d600485c101ca081c0fa8c271f3a1a2413a862f045107d600481e316ae362c1e58bd9004e03941038649015a011406e8275199608a40e1858f10ce019c6ca87210b4e388a0f1c0d501ae078c072804f040e29dc34441e381ca013c1038fba81cb0024139800903c6341c0728b5703ea361c7bc8d91040e09d406580d9184e362c6658229035621043398d9508aa10c4128899283eb002468380e516ae084c06a80091b2203945ab8d53040200240d8858d0b5203945ab864903221d4c3c585cb078a035c6c540e5801203940d781b71aa61a0c6c840e5801207d407282131b220f2c6c582258d0e09ca109c0090d0609ca0fac0090056332a072c009008e192403387210f1603946c884751995039634180091aa603940fa4207801209dc13942018192309a0fac66d1b29078e004883f11e208a20cac009032a3da20dacb15042a2be20cbc009067617e441e867b0b4218842b48fdd0a8a21040a3882d1e0e1a34259843a832b00241ad8209041e2e620c9c345065d062630f843a828b22544608acf1175005e17780090452005c0a281890992064c41581eb0f86210c04d870b1e2e1b6a0c9c009031202f411482731082005c538814503260c54189870b0ec6135c0a1853283270024728870a831300241148823005d057e004845f042e086c52c4145801209cc37c86830289051e28f852b025e110a0a2c00904522104538842b1982084409d814321460dec3dd4079807601e20a0cb63081e2da209fc599010504f670890c0826f023c041c031010504c604d8266825300ac651410b9a9e21c46aa40fb89a23bd2076c0191082110c40f81370a65030e2fc861a817b002421540b7a0d62c7203cc4fb175501c60388b5d1b320f246cf407180e22d6c1e58d9a80e30f1c4b44061925625bc4f98a2506b228b202fcabb032e217a020c6750cd2419c3ed401b8cae19746a94017870a00361398009870603b403c896f008201e40388145001a002400b84991255002603c843d008201e403880ed028a0504383817b003600340308e410d820cc40048323125627f44ec80fb09e6049c816834f0e72031472f8dcb11ce1d7c3c6828510ba398c22d901713e60a0c02f8a19032a037460e8b53085101864958a0513f9010603c81dc802f005c359813d0082018203cc07900e203b436b408b83e21914690406180c20e2c0a082af0afd0186180806101150106198812f0ba20d9434e85a10282051436e884d02361aa2006c00d01da01c4383801b04de05ea00dc0ed00e20ac44d8807905c623f2006c141028a0104006807101da0cc405e801b0cfa19cc343813102161be436386c1027e0b64687813d0d4a15ac2d280c305a63f241f78ab305021f344c686ab06fa04a405b820707962bda061c041001a01c40768331017a006c33e86730d0e04c408586f90d8e1b0409f82d9027a09e408780d51276030c48682e3136104fe13c812f0936150c34d80cf01aa0b6409e8ab305021f344c684e307e6115c355813f05320f2c5908af7040e2c4a09fc34503120f9c17282c508d2118c27787e3136904f609e82ce82171c1c38586a31dee150c0854041817a006c33e81310d0e0cc47e8804101170c24180884102d61ccc6ff404181da01c4006828101161f3401780a105b2010415786f90d663a9c3dd82990d56) (ReplayFast.packedGroup 6 0xc6e0048dc086130024831430580123df2181c009215d0c0600484aa83df00240f742fd80123f7217dc00914e10bae0048aa885d300245e342e7801234a2172c0091ca10b5e004850285ab002474642d3801212d2167c00908810b1e0048ba48587002464342c180122a5a15ec00914cd0ae60048a64856300245eb42a980122b82152c00915bd0a8e0048cc885430024573429f80122f4214ec00915b90a6e0048bd285330024693429580123532148c00915b50a3e0048c22851b00246c6428b80122d62142c0091b2509fe0048bda84e70024622426780122a5212ec009199909460048c98849f00245c9424d80123312122c009162d08ae0048b828453002462c422780122aba112c00918e1084e0048a50841b0024529414980120522103c0090635080e0048d8883eb002466741e3801232aa0edc0091a9d073e0048bd4839b002457d41c78012331a0d7c0091651065e0048c24831f0024600417780122dda0b9c009063d05a60048cf682af002458441478012304a09ac329140d04a600484c8823f14940a34103801207bc0cb8cc081a70ffc83240c18012362469d81fd19c502561fd90d48113002419d408580120df438982030bb901fe09690f480e71f045b58a2e80d30efc27380590b7d012e3398ff68093002415682a9198d00c60048c871a12340c5d285ef0b25006e36a8600802f3b447c6400180020bbc00480310036000400b8d950de205dc3844031801200040248d81006222c41a182e880630124025800080370024000804902ee1bec46780730036360416188b3112d006e039800102ee1bec1b38009002e36545718ae5000214fc09785fb00e601240bb86fb0aae207428080690752190c31f83690b5a36441c789ff0ace006c13e827f006220ec211809511b901ce0b3800080d3002400085570092068c27c8069103a157c113404b82ee233a000c4f90012012c6a98001009201cc84b88ac80e7002402480010096354c12e88ce8097002403980018012012400081a300d2089c0258161001200040d18085002e365403f8d910dc602245ab81bb199502260048d9700920fa40448f791b160f0c6c3859513aa2f6203fc00903e901a6004801700d23652025c0090002005c6ca804b00d319cc3368d53038e3642025c04902f61c3400480010346021400b8d9500922b8c57286f10dd21bb403f8d8b0e0a01a428383b5009501fe00480171b2a1bb437486f10002068c042804915c62b9424b84930a0e1114025c859023e09fc7dc8b571aa606bc68340018012021400b8d950092040c6c586710002226c451889f114a10143c987af00961982000c0090092005c6ca80850206362c0698c270ce203040bd84970786044c03f8b5700021c6c39288c317b1040e02480c102f6021422d81030e0a0d3403488030bc61c42081c009002e3654339822a8183058406040d38ce2111a060c0490205021600480171b2a012404281a30012030413f8272818300243398272810b0214018c009080e2f6400187270e8a332c0188e56810b002400b8d950252354c3398d91051a1c42039c0171b2a0124339827c80ab0454032404b84c6226200bc009002e012c0d18273070a05ca025c00904e601cc00b8055010a012a02ac0090b56169c069404b8012005c0398ccb0096364471d8d0700aa1d343a1817d1ff60ab46c383df18e50156004807300aa332a025c00909f201cc114809700962d5c00b8ccb00922b8c572858f0e621d043a48e070f1605a42e485cd0c920f0c1e48d87026a113420d8415031e055c29980c1146d063e004809700922b8c57286b7211a010c6838fad1d62093c15d8d81061e0d8a0b4c4f902d204d609a801682d311cc00b413588b627fa042c3850109012e025807281a7364471d8d06802f0024039801716ae012e004804b19961f441568c73007603840698228812b00241e183c51fa6361a00bc00900e6332c0948d53002e025471d8d070b5604d42c385990b2e361c6cb87d1055a1a3c6398e091b7a12cc7934055831e015209ac00914ea0af402a40958012362c3128d911b82163c04a4017801204a46a980730c4a01245718ae5002e06a404b87c31082442c09a88ab001201240b4888b022a050c6394169809205a410641a9801208a2032c2451f361d4438f804700c9005e00481291aa6332c6c580730c4a36446e0858f0b4e070c1e585cb0f3e1db41148009070a36440248ae315ca025c39487c304fa21042b6857d002e442c09a88ab0d4a128c25883991b0d04a6004828a813710c43ab40858092211a039c009184e332c5ec82730452021404d812916ae0e140048685009209f413f84b90346341c7d880730e9904a6004827301361a1402481d3070a09fa04dc00904e6012404d81a30351026e004809b1b0e36442d38ccb0b1e2f64139804902522d5c02283c91dd23cfc390878b070a172c324827c825300241398049025207340d4c3851bcd05ce0248de6825300246658d9117b200c413980491a0e3ec43a687431cae0e1442340e5870a09e204dc009199636445ec80310382026c5ab8045055a31cc072806707860abc7e98d9681cb0024665822915c62b9438d87430e623fec3e88de11c120c5420d812f105902961e18fd28137002466583e1055a3fec7e98c72810b00240c28c2717b2023c31280491b16))) (q (ReplayFast.packedGroup 6 0x168c09583ad074e002c012803f083a108420c8855003b10f404082e707260f2c2a388b7003a042c1f18949034601540b48065022a0f6c115416982d207fc163406580ca0ab4114405584e6094402a82c282570584095841d12d5089e15e822703fe0b0214ec27d010104ae2d18161053a108415280c302550a9629485230a62215a095c161053a020409584bb054904ae1cf812d02560c747128659001e43b413d42a586aa384214ec96b02c319f4040c00d0112015c0b0808085230aa414e83c904190a2e109829107920a9212cc6d5025e1cf20b0c05702c2091c12c8351092a17e420f82fd006109660b0896a848f12244b54161848e015c33d8160848f17e402b885101ba19dc4294201890a10f20d7c6e90929025e013867b0401009e0138057012e02240b0c0dd10a213e204bc10d004e015c0d780dd02f2091c3448089012e05841b59029007e03bc2568a0082c3009c02b810d01ba06bc12386890b46058c0b082559076146c2a18387074e3bcc79542478cd200320d7c1030711009e01380568063112c191402784ea1924339867d07520ca40678001006216240d7839907960e8c0138450846305d402b41af835e0a2c58782ff02ad08be0678056831b00342d0807682e319ec24a416790c612520b0c00d0eee02220a2c5530929044e2ac8438821b0fbc123843c820b123c21e40ff879210f2079ce6f202d01de006904f0111015e88380f311ee015c47d84a9116218a4171805711f612a4445807702e2058447788f51cca2252079c05711f612a417788f501e6222c03b850911de27c43c68619112a3f1426188c108120e4407f88a70bc212fc05f87b9213503fe17084a881e70b8c25440779116015c0b081451129015e254870100ae08bc2544057a20e12a445886f901ce015c44a84a90686044c44586f911ee043408288f501e63bc47708ddd00ee10f421b87990ed20ddc31a832b0daa03fc1ae835881e703a407988ef0a6e13ac2a682ab125d044e02b8113021b1bec27f4057a20e1be447b836102ce23d411880ad02c2222c08686bb0aa612a445880e7120e063402b88c1066e095447682590a1e10dc17cc3b50879096625488c10f321da431a86de84ab119c3158eb52186096202bc0ad0d76154c83f836d0c4a078402b82552186143a141c1030c29052e74d843c828b23ec44584a9029610b44608145064a1acc08282f905061322216c543111603cc21644ff91f205c4869417b89fe10f2089c11302f5143e21b89f1087a386c477450b83d2079c3114331866200ec0f7444f84ea033c22744f98d12209c1b2410189f20402283c4f90db5077627c81dc814313e4050447b89f211ea281c4f90ee9056627c81588a0313e44aa44fd89f225b216ec4f905b913be27c8fa084bf13e412f44df89f22a0a26bc4f90ab5132627c8fc0898f13e44d444c589f21c3a260c4f9213d12ee27c8a54897313e439b44b789f226aa25ac4f9142512c627c8a1a895713e450f44a789f22862252c4f91295128e27c89b0893313e4495449789f21c2224ac4f90e19124e27c8a2c86cf13e41b3447789f2276223ac4f9122111ce27c896e86d313e41b4446389f2289a22fc4f913f9113e4208454859f17e462988510016006452242798df21a8a081c1030a3e14ac292853104da09e430587e1011109e6006826d89f219f40818c2b0916211a081c2790cfa0bbc227826d02060b3c2a4410384f219f4227826d0df20844081406189f2018213cc1a91082176c27c8279001a09dc423427989f2117c245841d04f2003222fc315089e19f4136845d9082176a22cc397042f0ca41ef8459042e1a8222cc3df06521a2c10d8aef15e9113e17e800d07ae384218ac51d0cfa0c52226c5050de90c56044851d0a920c54081418383061d842c28960887f03ec28290cb09c6258221cc4f90e150dfe1f7843c82a70d0c05984670c5627e40a9807b0982131c289843885ef0bdc28a80b305ee0dfc54885110e76131421f444987f6111e779843c888b11b48038c970809005e00b86a6888718ac2318891126a1eac285877d1111110619c88e6887b10f427c8a0e887b10f40b688dc887b0b8c498427d89f209f2216c12f029110ae1318efc859f13e436a870a83130d141f0818903dd061e0c382ce884711f4442417b89f205ea20dc4f9144109ee27c827a882b1b1401742d989f20b62209cd5b168a0f246ab43f5868a00440058f3305a50d8e2978148856f13e41b1422d845a0adc75c43e9958206a2085c56d1edd0026004810a848f002412343e7801231d202fc00900bd0f96004844e87c7002427e42238012088a1f0c0090aa90f7e004853487b700242dd43d7801215a21d4c0090d9d0e8e004866e803b002400e43a1801211da1ccc00908590536004814c872b002422e4393801228221c6c0091e6d09b6004826c8717002440c4389801220fa0f9c00903e507ee00481fa870b00245df411980120462029c00900a5041e004810682f300240bc43838012221a1c0c0090c790df6004887686f700245a8436d8012414a1b5c00910e50d6e0048d1a862f002418b4139801204e21acc0090ff90d56004871286a30024634434d80122d0a120c00904810d2600487f0868f00246bc433b8012216a198c0090fcd0cb60048880865300244274323801215e218fc0090fb1) (q (ReplayFast.packedGroup 6 0x85c30f82588023109c008801907fe0c341904303986e30cc3258c3481c70d1407185851c5905d610d82fe816f02dc0ba837e85ff085c12842fd865612aa17dc63709310bde10a800e85eb134c271824c85df16b43d442d586660bd41b6829e859f0bd414f42c38432014412842c1864a128a15ed07f053d0ae60288086855b120c344820c84930be4114824883db145c0f6429f88be0b8c14f420184021a24141837e8553146c1b142a58a3a0c5430a408581860212150c3fb04550a7e0b68920853b0be4114845685331be405142918a3214ac0a442878df2083213ec2f908ad09de24d802484eb085417c825080d70944035824884570be422940578456015a114c22900ad01d603a8056820b041402b407d80fa015a037c06f00ad09ce245805684df122402b426d88f2015a068c0d100ad036e06d805681ab035402b40cd819a015a06bc0d700ad0986137805680db01b402b40b98172015a064c0c900ad032e065805682c7058c02b403d807a015a020c30b0a15005600a804080bf215402f40318aa600c20dbc261088506160c282ce81b300cc06c40ed86060a1a04dc4eb013501e6284807881a7151406940a7894203b2016c1b70059007e00f80a682630c4c098425d87860e9a12cc3c30759094e1e185ea84a30fcc21e424d87d610f2124c3ed0879091e1cd843c84870e7c21e422b890e10f2114c47f087901d603a843c844f0f6421e407d80fa10f2112c5d7087908861ce843c8437174c21e406f80de10f210cc3b90879085e1db843c842b141421e421387060df2107c2d506b5083647082e32035082e1b680cf06ba36f2104c649001d06ce2f1843c834f10f42468056804300840d381b31645016e02d819e83ff18c417b41fd87e20fa20b6c16d00ad037606e805683db14940a441eb8aa61ae427340498092312c153822483732cf41e283cb1675030669d8d39078e2cfa013c3ef087a03040dc8027169106e61e283cb168d03061f780c1087906d609583c9036a0074104820f15e904ae0dc812b0a1a2f0a0dcc29b049a082c14a40c19ace2d2c1e38d62816f007406083ef087a2cf40fe80b6834706fc0d98c8c82ef11ac237832b096905d600e817502ee0f1c66d81fd1a7105de27b801c82eb088400e416b864e00720b4c32b00390396072803d04f503fe5f28b0117d60fbc07f4161898a20020aec507014505665cd8b6f03222e2a095c20f042a32ba094c4fb0491042e35984968207138440481b9163d03ee2d885ad08ad033e0978172807b09d433e803d0d0e1a0c06a8329023200741f7843d07960f14085403d819e03540ac812b0ce61a1c13a867d04ee06a442084550232040c341816302ea03ec094803d042e21941d5412982520dbc27740fb8252057c17d81a901f6137421c843f042e0d5a0acc27501aa0072095c67d04ea06a417d815f089604ac2b685a503da0c2c0a1816a82570bec0d4815f0256112a01ec1a9007a1162095c387001600fc0f5830b03dd01c6038837e82172bfc10d8b64815b15140818ec28147028c0ac85008147255c65d8500813714dc75d4097866a0d2c2524081865e139434d869480cb125402ac55304b100a61e48b60804f35841e48d66804b13ec71a861e803b0074012873f00aa0194056810b005209340c7809704a2009c08682e70b3602041618243116e0f8c205808f0136028c3964081803a00a40138065021a166c13382c100aa1204040411585e240ca04bc0570102036c03285f9003a0154429810c8053025c014806500aa0074095810d048e04544b5412b805201942fc805510a5046e15782a0822b17e400e841f090e10f4148828b006205c2014c055010200a4056802502160f9402b81ff003a0a642cc873f0102036406d82e68217042c04040ad810202b40bb810b80aa033c13e40ad8102015c06d8025003a0a6c03280550e7e020408681cf078e10f42cd8045015a0ae415e827b0902068c2f182c700ce057438c8e5d04fd019602a8025003a1cfc040800100ca009c08681190f360f1c3b88721021604541cc80450052019a08ace3b04f60b1c0d18470821700043cd87710e420f1c10c810b073238ec13d82c30346311a085c59100520362013c055004e020204bc29d00ab0204343805480cb0a6c10c824c80ab020400e8683021900a60d1827a804f036c13e40258726020401285f9004e19e44294027804a020400e810d0cfe0834109802710aa1524123896b092a107c7654027803a0094040810d0cfe09f2012c1cd00020864122401d80ae0204012827704da00740d48683004e015410b8096804f00940408277003a0ea433986870d0606a417d826d09360194013839710ca0e1c2258001005206a413b80cf089e0e6421889b513261034129829e80cb02040128683070901561cb8865075d00a613f821904b9009600e8025007e00040148080804b009400e8001010205d424a802902da06a42a980f71e6612840a185608053036c0b6802918560c12014c02909bd009600e8001004a0e6c26f816d00530b8c5444025887a0074000808101b605d40d4811908ba160423784691471007602a8025093605842d1896b10c2186c210839b0bea00747e98227023604bc1c0401d80aa0e4c012816112d60e6c210841d0b461d3c02a801d005200ac13940558b460584061402582c2) (ReplayFast.packedGroup 6 0x24009804b045e0252025c009007a15140098e9f07f610942d185f30a8e0984177809f1f7608747da831f0326127c3688e1101aa04bc11786f10099004e004803d0a8a15ec0ad88b9002616b420086ef065d004e004803d1172190c0ad854500261ba402581490422106413b404b801208bc01e815b0c860354025812f025a30ac32288b70d7e0984026c04d07be09c416a8104809b265c14f82c10481004e004803d02b6109c43488b7043a035402581828013058c2a2823100120a44040801307ce1094434813b0a4e14841fd83190b6a021c02682bf018e0054094800e809b03740b1801307ce151421283fb010e00241488527027621a418c85b90b5a085c040823100be08341098099041e0384007835900da013436c8151002f26844a880fd017e265425b8017136d026600482910a8a004c21283fb1fed021e795803b01b9004e004829100be00342f9808906760024148805f001a004c150408180120a4402f800d0c2e062c1ff82d70422004e294801280bf00342f9805f02ce062a02fc05f01110026004800d071a00242a285f918a62104056854680a3065409583c505d1008e42a809880130024044401b85e2422c2394009862608c42a2833b0036109443482330c06038c18581790626006c2138617046608c40078495004641fc2a2842507f6062c0b681631d42031c06e803b001215dc352802e801305b40bc87e91cd61b140049043010d008e0088080803704ec1898231021e00fc00682830832003c24a801b04b2126c009401b8aa605e40b185450012086c18a830d04b9002611881790a8a0ab40118051014e11f40908e0100120a9430a80d318a60222004c231014e014415680230242006c106800f092a08543578008824301440bc854505a605b43ca40b983ce0a7a053c06f0432080417b825080a301d4121837e804713342a984db092a0a0c126401b82f21514169847d055a380400d852d10d20a942a38012803705e423e82ad0a8a380411881631c22034c1bf82f5004601f404480a70036185c30a8113041a003c12f8215017e25840a888f3094900262a982ad02f21514028800905860bfc1bf82430442106423e81d0801305b4037807d001241fc16c400982f2199c2a982ad0a8a01447008349053e006c43486eb0da20884113800905fa3084162829680a32b0c56286511599006e2a28ad9011100260048ab5024219446a482f31ab9004e0448313007e04ec14185a3046205b40bc8545001e1254101844d0aa6384400d86d501ba084c028801307ea0ae4123409f877a02e42294013819210640bc83490076151403e85a304b2004c04f861f0506030c0f385f9095a126c05286670462003c0a28e1122020e3c2ea808109290a8600684190b46084609d803f0522085c7da8210852309cc01e829105060032148c669084d085e11880570a8a0a441f3842510d204ec2938319042e16b417b824c852305b412182470542128407b829085430ca42f9824704863ed402b832d064e04f419083050c8618fc15080c905fd0c1619482471f6a090c193813d04420c1419683230a8a1b443798573200641da19ac29f132e0d3c4a84327846204bc193432d84620bda194c0570a8a10a428e8c2b0a4e0ca2193c3231f6a015c11082430a8a0c9c23e8531185601bc45b8223045e0a841f886bf0b5a017417f432780ae0c9c28e8329800e0c62193cfb5048e090c0d7813c8647015c0bc857b045e0a82190c6e9105d0c5e20d82ed127d0c5624f821b03250c4e2a2860f13910c3e15a8c38861b14cc3d186eb06cd06fe0df81c685fb15642df825c859301f406e425d8ab20b22087c5a30b3e0ab2085c10f09ce1aec08541f1805e12cc0f741058d6a2c4c3668ca081eb0c24071400b8016041402b80f48017036c18b800d0112168c2fc8b8d04ba002c01f8543107607c2108c80d04b104c6098821110190a1636a820a81eb036c00685a300ed002607a80090cba195414242cf871e1a6c0c9409f88fa027a149c553013a04bc18783468027004c07782d2851b003c24a86fd09c909de003842907fa064a11ec03d041908961e884bd07a9044e3eb811284071f5c2ac849683e70d7414f40c181820dfa0dcc59b0d8a01dc137800e833319d4106418386fe0304086807107160b3a060c1b9018104664b5811882cf168c30d41219a860bcc6ac40f58012080c329828c81c7059c0074097801e125410a87808037006c24a4059847a0dcc23a401580a238d406e4011802215041a288130a7a062c73c861f00b213440038577002a003a02cc57703320f82008c0070aee3d4c36284b303160d1407a85750a82109429080070aee3d4c30f83790b0a038c24d86b1095e0efc3f7805900a209dc1fd886900d2004409089a101ba2e0402580cf00e2025c14f401181ba18741304007802216b42d88e83000e0894186820d001a074c130801d05fa119408c40df8462003a008c56b061a083406f85451856052408c8329002207cc1ca40df800e0066130800c800f0c3418984270352003461585450bb63a7c182803f07fe148429385750ad60d1411881f1001e1ac42268183000e0c541858415007e15ac2df80690031001e29085270aee15ac1a280070096161406f829306590c5601f83ff0aee15d42b5832d0c4636f2189c27b00190c3601e800c8033)))) (q (q (ReplayFast.packedGroup 6 0x1924811407f8c921d3a03dc649207901a6172829e80cb0d7c14f405f8c923aaa02ec311053d016636a829e80af183410640558cf60832026c6690419012e2f0820c807b173c106402d8c921902014c6130419008e103829e803f04bc14f401d86160a7a00dc289053d005e3248494802716bc3d4400f960e30541e48c188007004c00180db01ae003c02b801d001a0ba420e81b48027006c00180db001a185c3078089003e002c0bc80d7001e09cc106826f00ae004c20981710226140c045808d002e008c5af8bdf19a606ec09f40238ca600a200bcd9b0ca63672009c00301b6035c00781df0006036c06b800f0206000c06d800d0c0a007c0b6816304e60834136805704de116c00b8013053d005e001801704e609bc1ae8494802f058c0018273041a09b402b826f002e0ada00dc00304da09cc32186f1000609bc02b800f01ae002c00f827304da036c006860f01120cec09d8fb51d5606940ec841702c61514068820d082606bc4cb853304c629ec26384a48027004c2e3890d0036254200fc0030016058c06d80d7001e09b4139826f001a022430786170676007c01181a5092a0cd4001826f00ae09cc00780d701b6058c01e826d0c8216dc0bc85590276105c2a2820d00aa1b5400b84cb09b20a2c15d84a306e22b1455f80b1005a2a9201ec3330a060cd2011c01f1d561254199850302060cd200fc33302f2076475584950a0607e414684d68037239c4e04013802627047428941147a09a427a83d280273dfc80a878d018a004c7ed88f308e5004e48682690931004614f801b05f60c944738e84801f000c06d85450022003c29585250a6204bc111400f8006022400685f90b3609cc137800f0372004c1e0801f0236099a00fc00d0006022424e85b301a2035c30285c104e60834137805708b6007c80a8f7f0f261ebc32f8239132e07140d68a4a803f097c1558ad08027000c1378273001e1b2424a85530022035c0b68089001a17e419d80e904da166c302817902c61704106805708b6019439e86d109ca1bac2c185b30b6207ac07c801304be01ec02f84fc802713c480a8f7f0f1a1e443c980c50e6a1ebc32f8013038a04cc08b805880270a7c4a88e5b09450046001827304de004404484950aa6151408f83d70b160032008c0db0005001e06e8851000d00260f4829e800f007401381f70181000e2a280110852002401e820d002608c400f80230352180c130800301aa3a7c0b1849520fe005c03980070339008e18d85450852210410283950501007e2a280110852109c0018009007a167c00387a904c221040d44011801200f400180110a8a007c1188023009609843d48577043a04bc0a482850929012e18e886d10c2021425d8092803f00240088023000600f4106829f003e09840e980c305ce05ac237803984623a1200fc0090022008c3028003002600f4106825b02c609ec12987a90626087435885770b6216cc7418231045e01fc00f816d00f5007e199815d09ae21a4184803f003e0b2a008c0230c0a000c004803d041a096c0b185450072012c29385210a5a14bc20c83fb10ae05b41188261043a060c199807b0096106401c80090a5e149c011803d0a8a148442b821d0a5a060c13082a9045e08c40b683fd07fe0c0406780110f4a0134197843305b101362bb820b092900462a280110c3e066c0c3805d1cf1012e01c80230c0a000c0098009007a083412d81630a8a10940b68231045e4384025831304c2087403f8087014a00fc09d8259093603bc2568345102a013425d83450a8a1094256849b0f4601a418380de809b0d141068091009a0ccc25c80a309ae097408585bd0d790246232846f12720b8c25840878c0a0c241d2815d00f70134232846f00be12c2026c29f009a017c21b84f103ca1e342e380c512a23f6c486404d88ee3a1425581b70945012e10685450c3600742fa804b029204bc14f815d026a05ac237849911ce11ca025c03f0276096425d880c807303540044023801215142d1859b0c2e109442080d5016d000e00480030442109c2cd802181aa0dfa001c0030a8a10a4213824700120aa4010816d04860ffc615851d000e03dc75080e102e6008c130819f0006109c0048261046215142148247055205b4121803d01ee400c070810105b1008630181a8800708c40098449001200f40b18545080e01341f3842501d2149c290852f10ae05b411780d504c208741bf85e700f6003c3628f7700960a7c00182c1007207d4127818f048a071c2ca80d880070dec01082a702ca0b6c5bc8003012217c43aa407b801200f42a28231009a1094293852f0a42215c0b68013007a125483f826105b101b61578c30809b091c1218009007a0134097806d0c3617d404284bb027901b62a28009007a1064026812f01aa01b4189800f092a07ec0ba90f680db132c26784d3012d013600480d502da0a7c1238013089200f410681630a8a013407481490612048c0ae806d093211cc74284ab08ce239a036c29f04b605ac130807b00be01b44f8878d018a006c040cfdb21e6284203dc3770eca1d9c0628e7700da27c44f58a3d00f62612026c247072200f40b1804d04c2012a036c3171379012e106804b00be026c4f38a3b02a6260a02fc9c105da2502025c04b1d09013614f801d02d604d4025c09b0835004e004803d042e) (q (ReplayFast.packedGroup 6 0x3eec5d44035805a00d404780710157163c052c1c1010501c601a80d5005a01e459083cb11861c9c38e81cb1dd100d603c8035045e301a01ac07900020acc15a822f17f202ac61e403180e201e422d8dad006a000415982b518fa02ac6db402d80f201c40168827074100b603880790742003403c800102be116c2e085ff10820294016803081cb0f2c1bf402d88b603542b18051025608ac10a82ff005901f6045807908b6046c091807d021e209c60d89d7179101f62e0839108b60f141bf812300fa0392091c5c10722116c1e2837f01aa046c03c808b0b1a0f144ea8bc882370f142c6808b00e202dc10e89d5179617041c8845b078a021c06182f9049a046c10a80508243168c04b40ad95e2020a03fc5a300fe02b422340078246001a08fc121000d046608f80068027004c00341178232001a089c117000d03d607a80068007000c089410b8216001a084c00700060422082c00700060412039c073000d04be181800680d7000c03540f1800e000c078412d829e001a095c007000605da073c0e7000d01de003800300ed04a62228006824f10ac0034035806a001a06cc0d9000d049620280068187030c00340b7800602dc00340b18162001a088c003024a001a087c65b000d040e7a4800681f324d400340f39a02001a077c98b000d03b621a8006814b029400340a38146001a04fc0070006027a071c84b000d026e00380030135034e00190288127000c049800681230244003409d80060272067c437000d031e38b80068183170c00340bf8b8a001a043c0070006021a05ec3f9000d02160038003010901fe03f800680f7000c03d8006815f189c00340ad800e000c7d440ab8006378202fc05f000d029e32980068143181c003409780063874003409588c2001a046c46b000d022e32e800680f3195c00340718ca2001a030c46d000d00b6016800680bb197c00340578cc2001a02ac5c7000d01461048006809f000c49b404d8c56001a025c663000d01061318006802f005c003403d8cca001a017c12d08ed005679680ce800f00540938557000e00bc143816302da0182017c01503b900a600184a6804b3ae40758498800f009411e8015001a00a425181df0096001a014c1990205001e07981270aae08f40038057001a00a40278438804b001c012804d005e001c012803d024e03cc11e804d02f2005402082370129010604b80c100361a5c0f780e90a9a106a01ec0f3047a001c012804d02f201440568095008200bc21d803d02510146079823d000e0094026816d02f2010405080bf02f2022402e801d01f207bc1688ea100f224ea020c0f3047a001c0128029009a05e42a1808b011200ec07780b90082161401780bf0ff1013e0f980c6809b05b4093855702c60054030828702da0b72003c0250006013411e819900aa001c2d186210bf20222026c00310de00540938557047a035c06481950332022402682e90bf221540c28621011a043c028812b00fa1e9c7e484ef00e206c40de8b8a802b000c00a802510de08f402780d7019206540448199009a17e442a82e90c420234087805102560b243d38fc904ca01c60578b75174628cc5c7404f82d2005611e800d047a03cc00a8133009e029c06e8071033204ba038c00d0112007c055803f1e8a01c2055c0030052430402081f0814f013c00a8025005f08f40bc80f30112007c017803b03da01c618482a9015602f2017c0b900521614020802f03de087c35180ef0ff1013e027816d05c60b84486404f8006005411e80f3050e049c02b816d02c6012c012802900e201f4278804f1a2e0b8c2ae8903126e251c489893f067e1e341a9823f045a0dda027c04b09f60b3c06982e3009d01c611e81de809f240c49e894703fe244a012c23d00190056012823d01e6015c0bc81270aae00340448439005202e42a980c70ab2007402a802f03de038c3e284af002a187a012c23d02da058c0798287067a0da4053800d011204cc0cc80250192013402781d705b1013e001804f203a16f42bb845707c206240a682eb026210ea012c13302c603cc11e80dd000605e400680bf005201c4274804d01da3cc46f08111004904ce11e8055001904be11e810d06ea009a093c231020305b409a40578012015c1b240f3846205b40b180f3020204bc742410185c604cc0b1816d1206058c0b6823101e62614171812e81e7000c4ad81270202244c4f180f313d50406080833903b904ce001823102da24dc4a08539205e39640998944826b21d474240f381e63a5a099c287128d04be00184a7025b126423980f3205904a63dd80790179048e37880168243153c2a98016823f15943648208823705ec12640138c92004a008c2f1002104663248bb6822f19240fe40f58c9203d2089c293053d042e32487a88213192424841058c920462080c20d05e20a6207ec20b053d033e067829e81f30cc414f40f18c920632076c255053d0106020829e81cf19240b040778c9201da071c2790419037e1788a3681b3192407340d382120832063c20d01da0a7a061c64907e103064a9829e817f1ab410640b78c9225aa058c64901e102b6687829e814f04e414f40a58c9221aa051c64902a9027e32489a481371924812409985e2152a04bc433053d02563e3820c8127192485440918c923fda045c83b053d021e324904c810b) (ReplayFast.packedGroup 6 0xd43168231130a260c42285ed07b9004e27184cf0b36004a021c0390086013c05b859b04c2011c1178034809f00e4118822f001200a401c8043009e011c2e0825b011a189402587b31cee211400389eb068636840508261005e167c01a404f8052002401c822f08aa0aa407480430b82011c046845707621dcc20183bd099e05b411884c10d8a0d1440a82e3127d011e01c8047045e09f2023c039045e010c2d68047046200e4115851b0a4e14bc20180170de21bb40a482310aa2130408c81b30d8a016c0a58345049200fc07380528087010c118804704ea0142023c0d50071010e1188039045e05b412d804704c2010c014808d1282243429c80cf09e2015407c80ef0f222fac312840f0f6e0f3422b404780520234082404385c6002201dc029011a01540318b66807300e4007c0290012023400680890bf2003c04980d91acd00e60bc823100720a7406e822b00de01d429384030552187c801801700a21bb40a540398072003404485f90192024c1bf403980fe003201ac0fb021500c626a87ce805f00a46cc8da1081e2f72015c325001300d424981dd0df63a140b1816d001100960928028801300a40178008802b00a405980ae8013002401a80150462118a00ac1dd00121bec742400983ba010c05b804f00b21abc0128015001207cc15e8069010a00c4070859b0b4602a47bb8ea101ee00ec0ef8fbb034a128a004c043009e07743578025002a02dc02c80090126025c01881dd0b463ddc043816d1d4206840a8904309450026021807b004a02dc0278059001203f200ac059016e009c04d800903e60052012c029003e00ac0a4816d0a86009420d402b8052010c01580970b46024c302806102c60aa4092878d0f261df43d780210112003c02e8039008d008606d8020805700a40ee804f0d5e010c2f980650bee00ac092878d0efa011a027c0350925011e014847308ee02f42554043808600a40308105008b036c00640438086003201ec02900c22d3405d803c808700a40b68163024a1e343be806103ba096c13080db045e03540218b0108e6126423b84a309e602f403180370955010e0148163024a1e443db878d0efa018429c81dd08e6126423b84a309e602f4255803701de018c02a840f044900de01480610a72085417c829d04a2189401b40398c4a00aa01ac16d006a126201bc5c101e500d601c803502c611ca01ac10308ed00ce7f7813b013d00a601482e302da013a018c07b043a03f2016c34d00ee02240068587001e0ac40cb8137054500ae1148446804f168404b400f8062009c0078005016e08740788033005a002c015402d805a02dc10e8005001e009c01880f10b1e06f409b82b517dd00ce05b858f037a04dc05382b517ed00ae05b821d01e200c4007858f000a06f401381370bf200d401b817d0e821d0c703875b032200ac0198ba6806b02dc10e80f10062003c2c78005037a009c09b805f014608a43788035006f0ad45f440358b1e06f409b817d07921d0c3ad802b01ae2bf2018c0b7001e163c00281bd004e04dc053802d04fe073c005829b02fa1d047038191058e017c11483c901ae0732015c371047609aa013c02701ae02dc013800b001e0874068802b01e200c41e4806c8063009c05b821d01a203c4007803502ad00ae05b8005014e003c0de802700160344018821d0452017c015815701e200d615a8b0c8057163c398802b0e8e1c7c0568067008e2dc2018c5c1161630bc61d8b7b0d22238a013c5f90b8200c4013800f016e087401685c1006a04340788e43056a32e201ac5f9024100c600780b7043a00b4064828f01e20c3a007c02d001e00c2019c0b1012d00c605b821d01e2041a007c0d7000a029c05b800f00aa00c400582cd01a200cc02f80a3085e00d41e4873f172e301470f86f1011e01143918cd10e5608ec05a4035960a091458d8af50de23f3c58c8def06e208ec3ae403384620424217803307922c1457a8181162100ce6458b9703023012018c00f0bf200b458e83c902423362007c5f90b82003c013c12106fd003e00280b7043a002c11480d1001e017c5938027160a2c6c57a8b11006613b470f40278b821cfc0138b6f17f600c40bf8c04806308d40488c02804f0f3c38c871b1c0e1c9470f8158801f029c66f8b2318122e7c01981c913d1001605b821d005a0014658800b195e003c58a83c90452027406880b7001632bc58a83c9034e03c465b8b8f151a2a3c5ff88c30e4e1dbc01b8c41004e050c5c2402783c601ec0b880590dd6045465682f31951003e05b821d000a00b406b8cb0800b02dc002821d005a2f1400780d715f1003e05b821d000a00b45e2800b17860f240e18f3f008a03445ba4005816e17e410e85c10062009c05b80ab016e0874018800b011e003c00280d11829003e05b821d038600d2002c08f000a170405b821d0062002c02180d1001d010e05b821d1e7e00d60688b06806302dc10e80f10b1e02dc018808f014900c605b821d005a00c40a380cd03b500c601680b7043a00c406b8c16806302dc10e80cd056a35b2016c08b00fa00b405b821d0bf2048465782a70529009e0908026805b003403e802d006201e401a8be719ba163c02180cb1f7a30b4688808f0356020a021c07908b617040728b64806b00b4130807d006201e401a8b9d01aa2c0c65a8043008e))) (q (q (ReplayFast.packedGroup 5 0xa40088063127900260028605008900160098031000600540028009009603bc0228011801e003413089b88013001400980310462005451e8045001d0016009803104620054004800f01b605b423d80048013021c01a8003147a030c0258341025a1e3451f80c502da002415e8010802708c4001803b130a012c1a087930f5e000400c80130c0a01744c04013801e154411889850096000c1a087930f5e00c4005816d1206011c4a8826101ae00643028013130603ac027401982da240c023801912a1004e2a1804b0006030401e898909f600ca001c2310005004649e805f13e9000e032802701b600e4024802701aa036c03280390002390c028821500060044043816d04c2096c75080d3033e00840d185c11382265c4dc80ed1379004608f80390a86027c09d80488007005c0b6802701aa036c000826102c6096c0328039003a004c24d85430352390c0018011005601540df8996803b014410a802701aa036c03281a90226045c17f4013802e047c01380db00ca00e400e8049027600fc02b8012803b009c06d8051042a0354035821909aa138c00b811f02da00040b1825b00ca00e41a2847d002603d419980110352007405c8422802705b40a18f330352037c0014011826a00440128e6d0025009e02d8001001a00dc068800581ae02242fc80050126009c659802d056a35ca01bc00d00ca00e404485f9000a024c6b34001808602dc01b8000807300e40208a3c80cb08a4007400981020022014c14100510186220800880bf0b7c004405d824e002202dc0d90011015e08e802880ab0264004405382de00a2027ceb90051012e29c8028808f0bb40044043814200a2020c095005100ee04680288073018401440378656002201ac343001100c6020800880270ddc004400f807208bc014800902c6003c1188043130a018401c825b053a18940b680d5024a04a4481879304c213cc3d78951006e02fc4c4400f801e00a404681630086096c009862500621704118804b0f6639dc4228984806300a4009862504b6058c021803104c208c409489848063004c021862502c600c44a8802904b602340b180551b5e2fac118816d01aa104401d80f911fd00c6014825b011a058c302823102da035402b87b31cee21144a7803b11fd004e014808d02c6010c2a88031045e115c22a83bd07760fdc20180350c0a02dc13082a9033e004c06a80e9145e14ec3f9861f129900d6014822f08aa115c1dd83bd011a058c0218035025e011c0b1819f01aa01cc4a8404784c20444420895b1a7a092c6d94035805208bc22a851b08ae0ec4267808d006a09844208280806b00a42e081630086) (ReplayFast.packedGroup 2 0x14c02f80610c4a038c15e89cc800b05b4489800182c600040028605002600d40188003007605b4003800b0352078400483b3009a02cc12b4009801e0042003c16d000a18140098035046200c4001803b0012003c006802f045e035400380150b82031c008c011008e24f200ac00f000600ec09780ff0166)) (q (ReplayFast.packedGroup 1 0x7c0038109002e014402c82bd03e6008c31d801b03a900260808003000a058c000803b00c2256a003c00113d6003c0b180050002000c01d89e512b6) (ReplayFast.packedGroup 0 0x462001c06d800701ae0004002805f139a000c02389970012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23056 : (runProg 6 (evenMask 217) (s23056,get4 s23056 0) p23056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h62 h64 h70 h78 h80 h82 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,Z5718,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z7073 u82 82),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z188,(R Z4742 u8 8),Z188,Z188⟩,⟨Z1253,(R Z6174 u82 82),Z1253,Z1253⟩,⟨Z2084,Z7290,Z2084,Z2084⟩,(R u128 Z2883 128)⟩,⟨⟨(R u107 Z545 107),Z4934,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1497,(R Z6725 u70 70),Z1497,Z1497⟩,⟨(R u107 Z2274 107),Z7531,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5296 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1665 80),(R Z6905 u70 70),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2517 113),Z7772,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,(R (R Z5777 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1986,Z7137,Z1986,Z1986⟩,(R Z2785 u126 126)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4792 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1315 26),(R Z6342 u82 82),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7418 u82 82),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R Z615 u92 92),(R (R Z5010 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,(R Z6789 u82 82),Z1518,Z1518⟩,⟨(R u109 Z2319 109),Z7576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨(R Z988 u87 87),(R (R Z5361 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R (R Z6944 u70 70) u82 82),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z7804,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4572,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1159,(R (R Z5855 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2025,(R Z7190 u82 82),Z2025,Z2025⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1398,Z6468,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z7442 u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5049 u62 62) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1579,Z6815,Z1579,Z1579⟩,⟨(R u109 Z2360 109),Z7628,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R u28 Z1004 28),(R (R Z5410 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1833,(R Z6974 u70 70),Z1833,Z1833⟩,Z2628,Z3881⟩⟩,⟨⟨⟨Z156,Z4648,Z156,Z156⟩,⟨Z1208,(R Z6056 u70 70),Z1208,Z1208⟩,⟨Z2052,Z7230,Z2052,Z2052⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4878 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z6584,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2238 107),(R Z7472 u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5248,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1617,Z6860,Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),Z7667,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z1042,(R Z5562 u87 87),Z1042,Z1042⟩,⟨Z1876,(R Z7012 u70 70),Z1876,Z1876⟩,Z2672,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4248 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,Z5754,Z1106,Z1106⟩,⟨Z1955,(R Z7079 u82 82),Z1955,Z1955⟩,Z2757⟩,⟨⟨Z192,(R Z4747 u8 8),Z192,Z192⟩,⟨Z1293,(R Z6298 u82 82),Z1293,Z1293⟩,⟨Z2090,(R Z7403 u82 82),Z2090,Z2090⟩,Z2889⟩,⟨⟨(R u107 Z554 107),Z4944,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1501,Z6739,Z1501,Z1501⟩,⟨(R u107 Z2278 107),Z7536,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨(R u26 Z894 26),(R (R Z5310 u62 62) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6915 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z7782,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1146 u70 70) u82 82),(R (R Z5784 u62 62) u126 126),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R Z1993 u70 70),Z7142,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2796⟩,⟨⟨(R Z272 u14 14),(R Z4798 u8 8),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z6372,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2177,(R Z7423 u82 82),Z2177,Z2177⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5018,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1524 26),Z6797,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2323 109),Z7599,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z992,Z5375,Z992,Z992⟩,⟨Z1779,(R Z6955 u70 70),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z7820,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4584 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1163,(R Z5972 u82 82),Z1163,Z1163⟩,⟨Z2034,(R Z7195 u82 82),Z2034,Z2034⟩,Z2840⟩,⟨⟨(R u80 Z384 80),(R Z4863 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1404,Z6478,Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z7456 u82 82),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5194 u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1583,Z6823,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7640,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3496⟩,⟨⟨Z1008,(R Z5521 u87 87),Z1008,Z1008⟩,⟨Z1853,(R Z6978 u70 70),Z1853,Z1853⟩,Z2650,Z3886⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4700,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1219,(R Z6072 u70 70),Z1219,Z1219⟩,⟨Z2060,Z7240,Z2060,Z2060⟩,(R u128 Z2868 128)⟩,⟨⟨Z459,(R Z4885 u8 8),Z459,Z459⟩,⟨(R u28 (R u26 Z1428 26) 28),Z6612,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨Z2242,(R Z7477 u82 82),Z2242,Z2242⟩,(R u128 Z3239 128)⟩,⟨⟨(R u80 Z809 80),Z5267,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1623 u87 87),Z6870,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2505 49),Z7674,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩,⟨⟨Z1077,(R Z5577 u87 87),Z1077,Z1077⟩,⟨Z1882,(R Z7020 u70 70),Z1882,Z1882⟩,Z2677,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4308 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z5760,Z1110,Z1110⟩,⟨Z1963,Z7104,Z1963,Z1963⟩,Z2772⟩,⟨⟨(R u1 Z200 1),(R Z4776 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u90 90),(R Z6306 u82 82),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2096,(R Z7407 u82 82),Z2096,Z2096⟩,(R u113 Z2934 113)⟩,⟨⟨Z559,(R Z4969 u87 87),Z559,Z559⟩,⟨Z1507,(R Z6779 u82 82),Z1507,Z1507⟩,⟨(R u45 Z2309 45),Z7548,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z959,(R Z5330 u87 87),Z959,Z959⟩,⟨Z1731,(R (R Z6935 u70 70) u82 82),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z7787,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4508 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1151,Z5803,Z1151,Z1151⟩,⟨Z2006,Z7156,Z2006,Z2006⟩,Z2807⟩,⟨⟨Z318,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z318,Z318⟩,⟨(R u28 (R u26 Z1323 26) 28),Z6420,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2198,(R Z7428 u82 82),Z2198,Z2198⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z5027 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6802,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2327 109),Z7608,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3388⟩,⟨⟨Z996,(R (R Z5380 u62 62) u126 126),Z996,Z996⟩,⟨Z1784,(R Z6963 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z7834,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5994,Z1167,Z1167⟩,⟨Z2043,(R Z7199 u82 82),Z2043,Z2043⟩,Z2846⟩,⟨⟨(R u80 Z388 80),(R Z4867 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1410 u92 92),Z6486,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2229 107),(R Z7461 u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5206 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1587,Z6849,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7655,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3505⟩,⟨⟨Z1025,(R Z5532 u87 87),Z1025,Z1025⟩,⟨Z1860,(R Z7001 u70 70),Z1860,Z1860⟩,Z2661,(R Z4012 u8 8)⟩⟩,⟨⟨⟨Z175,Z4720,Z175,Z175⟩,⟨Z1240,(R Z6088 u70 70),Z1240,Z1240⟩,⟨(R Z2072 u8 8),Z7259,(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u78 Z496 78),(R Z4894 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,Z6638,Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z7483 u82 82),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5276,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1627,(R Z6887 u70 70),Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z7679,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨(R Z1094 u87 87),Z5669,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,(R Z7027 u70 70),Z1887,Z1887⟩,(R u49 Z2694 49),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4384 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5766 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1975,Z7113,Z1975,Z1975⟩,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4785 u8 8) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z6320 u82 82),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7414 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u80 Z592 80),Z4997,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1514,(R Z6785 u82 82),Z1514,Z1514⟩,⟨(R u109 Z2314 109),Z7567,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z982,(R Z5339 u87 87),Z982,Z982⟩,⟨Z1755,(R (R Z6940 u70 70) u82 82),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z7797,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R (R Z5833 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2018,Z7161,Z2018,Z2018⟩,Z2821⟩,⟨⟨Z333,(R Z4841 u8 8),Z333,Z333⟩,⟨(R u26 Z1327 26),Z6458,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2204,(R Z7435 u82 82),Z2204,Z2204⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z664 109),Z5037,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,Z6810,Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z7613,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨(R u28 Z1000 28),(R (R Z5401 u62 62) u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u107 Z1819 107),(R Z6968 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2614 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4624,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,(R (R Z6042 u70 70) u82 82),Z1173,Z1173⟩,⟨Z2048,Z7218,Z2048,Z2048⟩,Z2853⟩,⟨⟨Z398,(R Z4872 u8 8),Z398,Z398⟩,⟨(R u28 (R u26 Z1415 26) 28),Z6572,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2234 107),(R Z7468 u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z755 80),(R Z5226 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1591,Z6853,Z1591,Z1591⟩,⟨(R Z2456 u64 64),Z7661,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3543⟩,⟨⟨(R Z1038 u82 82),(R (R (R Z5549 u62 62) u87 87) u126 126),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1867,(R Z7005 u70 70),Z1867,Z1867⟩,Z2667,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4735 u8 8),Z184,Z184⟩,⟨(R Z1248 u87 87),Z6124,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2079,Z7279,Z2079,Z2079⟩,Z2879⟩,⟨⟨Z512,(R (R (R Z4901 u8 8) u62 62) u126 126),Z512,Z512⟩,⟨Z1489,(R Z6719 u70 70),Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z7496,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u80 Z820 80),Z5284,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u80 Z1654 80),(R Z6897 u70 70),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2513 113),Z7703,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨Z1098,(R (R Z5707 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z7049,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2714 113),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4240,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z5721,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z7074 u82 82),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z189,(R Z4743 u8 8),Z189,Z189⟩,⟨Z1254,Z6182,Z1254,Z1254⟩,⟨Z2085,(R Z7398 u82 82),Z2085,Z2085⟩,(R u128 Z2884 128)⟩,⟨⟨(R u107 Z547 107),(R (R Z4935 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1498,(R Z6727 u70 70),Z1498,Z1498⟩,⟨(R u107 Z2275 107),Z7533,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3307 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z6908 u70 70),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2518 113),Z7776,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4412 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u82 82),Z5779,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1990,Z7139,Z1990,Z1990⟩,(R Z2786 u126 126)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4794 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1316 26),(R Z6344 u82 82),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2155,(R Z7419 u82 82),Z2155,Z2155⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z618,Z5012,Z618,Z618⟩,⟨Z1519,(R Z6790 u82 82),Z1519,Z1519⟩,⟨(R u109 Z2320 109),Z7584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨Z989,Z5362,Z989,Z989⟩,⟨Z1774,(R Z6947 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z7810,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4576,Z88,Z88⟩,⟨Z1160,(R (R Z5858 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2026,(R Z7191 u82 82),Z2026,Z2026⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z350 u87 87),(R Z4859 u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1399,Z6470,Z1399,Z1399⟩,⟨(R u43 Z2221 43),(R Z7453 u82 82),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5052 u62 62) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1580,Z6820,Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7637,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3489⟩,⟨⟨Z1005,(R (R Z5413 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1837,(R Z6975 u70 70),Z1837,Z1837⟩,Z2645,Z3882⟩⟩,⟨⟨⟨Z161,(R (R Z4668 u62 62) u126 126),Z161,Z161⟩,⟨Z1210,(R Z6058 u70 70),Z1210,Z1210⟩,⟨Z2054,Z7232,Z2054,Z2054⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4879 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z6586,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2239 107),(R Z7474 u82 82),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5257,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1619 u87 87),Z6863,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7668,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3613⟩,⟨⟨Z1044,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1044,Z1044⟩,⟨Z1877,(R Z7013 u70 70),Z1877,Z1877⟩,Z2674,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z5756,Z1107,Z1107⟩,⟨Z1956,Z7086,Z1956,Z1956⟩,Z2763⟩,⟨⟨Z193,(R (R (R Z4749 u8 8) u62 62) u126 126),Z193,Z193⟩,⟨Z1296,(R Z6300 u82 82),Z1296,Z1296⟩,⟨Z2091,(R Z7404 u82 82),Z2091,Z2091⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z556 107),Z4949,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,Z6745,Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z7541,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z906,(R (R Z5325 u62 62) u126 126),Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6932 u70 70) u82 82),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z7783,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4476,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z5786 u62 62) u126 126),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z1994 u70 70),Z7149,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2797⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z4811 u8 8) u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z6404,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2178,(R Z7425 u82 82),Z2178,Z2178⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5019 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1530 26),Z6798,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2324 109),Z7600,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z993,Z5377,Z993,Z993⟩,⟨Z1780,(R Z6959 u70 70),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z7821,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,Z5974,Z1164,Z1164⟩,⟨Z2035,(R Z7196 u82 82),Z2035,Z2035⟩,Z2841⟩,⟨⟨Z385,(R Z4864 u8 8),Z385,Z385⟩,⟨(R Z1407 u92 92),Z6480,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),(R Z7457 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z724,Z5198,Z724,Z724⟩,⟨Z1584,Z6824,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7641,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩,⟨⟨(R u28 Z1009 28),(R Z5522 u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1856,(R Z6979 u70 70),Z1856,Z1856⟩,Z2651,Z3910⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4704 u62 62) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1222 u8 8),(R Z6074 u70 70),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2061,Z7242,Z2061,Z2061⟩,Z2870⟩,⟨⟨(R u26 Z475 26),(R Z4886 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z6620,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2243 43),(R Z7479 u82 82),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z811 80),Z5268,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1624 u87 87),Z6874,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2506 113),Z7675,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5579 u62 62) u87 87) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,(R Z7022 u70 70),Z1884,Z1884⟩,Z2679,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,Z5763,Z1111,Z1111⟩,⟨Z1964,Z7109,Z1964,Z1964⟩,Z2773⟩,⟨⟨(R u1 Z206 1),(R Z4779 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u90 90),(R Z6308 u82 82),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2099,(R Z7408 u82 82),Z2099,Z2099⟩,(R u113 Z2937 113)⟩,⟨⟨Z565,(R (R (R Z4977 u62 62) u87 87) u126 126),Z565,Z565⟩,⟨Z1509,(R Z6780 u82 82),Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z7552,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3322⟩,⟨⟨Z960,(R Z5333 u87 87),Z960,Z960⟩,⟨Z1742,(R (R Z6937 u70 70) u82 82),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z7788,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4516,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,(R (R Z5809 u62 62) u126 126),Z1152,Z1152⟩,⟨Z2012,Z7158,Z2012,Z2012⟩,Z2810⟩,⟨⟨Z320,(R (R Z4825 u8 8) u87 87),Z320,Z320⟩,⟨(R u26 Z1324 26),Z6436,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2201,(R Z7429 u82 82),Z2201,Z2201⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 Z659 109),Z5029,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z6803,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z7609,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨(R u28 Z997 28),(R (R Z5388 u62 62) u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u43 Z1789 43),(R Z6965 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z7837,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4604,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,Z5996,Z1168,Z1168⟩,⟨Z2044,(R Z7200 u82 82),Z2044,Z2044⟩,Z2847⟩,⟨⟨Z389,(R Z4868 u8 8),Z389,Z389⟩,⟨(R Z1411 u92 92),Z6520,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2230 107),(R Z7463 u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),(R Z5223 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,Z6850,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7656,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3506⟩,⟨⟨Z1034,(R Z5541 u87 87),Z1034,Z1034⟩,⟨Z1862,(R Z7002 u70 70),Z1862,Z1862⟩,Z2662,(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z179,(R (R Z4722 u62 62) u126 126),Z179,Z179⟩,⟨Z1241,(R Z6094 u70 70),Z1241,Z1241⟩,⟨Z2076,Z7261,Z2076,Z2076⟩,(R u128 Z2875 128)⟩,⟨⟨(R u78 Z498 78),(R Z4895 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,Z6658,Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z7484 u82 82),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3248⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z5278,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u28 Z1630 28),(R Z6888 u70 70),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2510 113),Z7680,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩,⟨⟨Z1095,(R (R Z5670 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1888,(R Z7031 u70 70),Z1888,Z1888⟩,(R u113 Z2708 113),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4388 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z5769,Z1115,Z1115⟩,⟨Z1980,Z7114,Z1980,Z1980⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z237 65),(R Z4789 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z6332 u82 82),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7415 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2975⟩,⟨⟨(R u80 Z596 80),Z4999,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1515,(R Z6786 u82 82),Z1515,Z1515⟩,⟨(R u109 Z2315 109),Z7569,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨(R Z983 u87 87),Z5352,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R (R Z6941 u70 70) u82 82),Z1768,Z1768⟩,⟨(R u113 Z2549 113),Z7798,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1156,(R (R Z5841 u62 62) u126 126),Z1156,Z1156⟩,⟨Z2020,Z7164,Z2020,Z2020⟩,Z2827⟩,⟨⟨Z335,(R (R (R Z4847 u8 8) u62 62) u126 126),Z335,Z335⟩,⟨Z1360,Z6460,Z1360,Z1360⟩,⟨Z2206,(R Z7436 u82 82),Z2206,Z2206⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5038,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1576,Z6811,Z1576,Z1576⟩,⟨(R u45 Z2334 45),Z7618,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨Z1001,Z5403,Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z6969 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2616 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R (R Z6044 u70 70) u82 82),Z1201,Z1201⟩,⟨Z2049,Z7219,Z2049,Z2049⟩,Z2856⟩,⟨⟨(R u80 Z399 80),(R Z4873 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z6574,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2235 107),(R Z7469 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 Z758 80),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1592,Z6856,Z1592,Z1592⟩,⟨(R Z2457 u16 16),Z7662,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3546⟩,⟨⟨(R (R Z1039 u82 82) u92 92),(R Z5550 u87 87),(R (R Z1039 u82 82) u92 92),(R (R Z1039 u82 82) u92 92)⟩,⟨Z1869,(R Z7006 u70 70),Z1869,Z1869⟩,Z2669,Z4056⟩⟩,⟨⟨⟨Z185,(R (R Z4737 u8 8) u87 87),Z185,Z185⟩,⟨(R Z1249 u87 87),Z6138,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2080,Z7281,Z2080,Z2080⟩,(R u128 Z2880 128)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1493,(R Z6722 u70 70),Z1493,Z1493⟩,⟨(R u107 Z2271 107),Z7504,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u80 Z828 80),(R (R Z5290 u62 62) u126 126),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1659 80),(R Z6898 u70 70),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2514 113),Z7709,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩,⟨⟨Z1099,Z5712,Z1099,Z1099⟩,⟨(R u109 Z1918 109),(R Z7068 u82 82),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4244,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1104,Z5734,Z1104,Z1104⟩,⟨Z1939,(R Z7075 u82 82),Z1939,Z1939⟩,Z2734⟩,⟨⟨Z190,(R Z4744 u8 8),Z190,Z190⟩,⟨(R u26 Z1255 26),Z6204,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2087,(R Z7399 u82 82),Z2087,Z2087⟩,Z2885⟩,⟨⟨(R u107 Z548 107),Z4940,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1499,(R Z6733 u82 82),Z1499,Z1499⟩,⟨(R u107 Z2276 107),Z7534,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u128 Z3308 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5305 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z6910 u70 70),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2521 113),Z7777,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R (R (R Z4414 u62 62) u87 87) u126 126),Z35,Z35⟩,⟨(R (R Z1144 u70 70) u82 82),(R (R Z5781 u62 62) u126 126),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R Z1991 u70 70),Z7140,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2787⟩,⟨⟨(R Z270 u8 8),(R Z4795 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1317 26),Z6354,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2175,(R Z7420 u82 82),Z2175,Z2175⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u45 Z631 45),Z5013,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1520 26),Z6793,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2321 109),Z7597,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨Z990,Z5372,Z990,Z990⟩,⟨Z1775,(R Z6950 u70 70),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7818,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4580,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R (R Z5860 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2028,(R Z7193 u82 82),Z2028,Z2028⟩,(R Z2838 u87 87)⟩,⟨⟨(R Z351 u87 87),(R Z4860 u8 8),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1400,Z6474,Z1400,Z1400⟩,⟨(R u43 Z2222 43),(R Z7454 u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5054 u62 62) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1581,Z6821,Z1581,Z1581⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7638,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3491⟩,⟨⟨(R u28 Z1006 28),(R (R Z5417 u62 62) u126 126),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1849,(R Z6976 u70 70),Z1849,Z1849⟩,Z2646,Z3884⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4680,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,(R Z6066 u70 70),Z1212,Z1212⟩,⟨Z2055,Z7236,Z2055,Z2055⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z6588,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2240 107),(R Z7475 u82 82),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5258,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1620 u87 87),Z6865,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7669,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3614⟩,⟨⟨Z1065,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1065,Z1065⟩,⟨Z1879,(R Z7016 u70 70),Z1879,Z1879⟩,Z2675,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5757,Z1108,Z1108⟩,⟨Z1959,Z7092,Z1959,Z1959⟩,Z2764⟩,⟨⟨Z194,(R (R Z4770 u8 8) u87 87),Z194,Z194⟩,⟨Z1299,(R Z6302 u82 82),Z1299,Z1299⟩,⟨Z2093,(R Z7405 u82 82),Z2093,Z2093⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4950 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1505,Z6746,Z1505,Z1505⟩,⟨(R u45 Z2300 45),Z7543,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z936,(R Z5328 u87 87),Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6933 u70 70) u82 82),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7784,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,(R (R Z5788 u62 62) u126 126),Z1149,Z1149⟩,⟨(R Z1995 u70 70),Z7154,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2801⟩,⟨⟨Z300,(R (R Z4816 u8 8) u87 87),Z300,Z300⟩,⟨(R u28 (R u26 Z1321 26) 28),Z6414,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2196,(R Z7426 u82 82),Z2196,Z2196⟩,(R u107 Z3028 107)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5022,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),Z6800,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2325 109),Z7601,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3384⟩,⟨⟨(R u28 Z994 28),Z5378,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1781,(R Z6960 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z7827,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4592,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,Z5982,Z1165,Z1165⟩,⟨Z2038,(R Z7197 u82 82),Z2038,Z2038⟩,Z2843⟩,⟨⟨Z386,(R Z4865 u8 8),Z386,Z386⟩,⟨(R Z1408 u92 92),Z6482,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2227 107),(R Z7458 u82 82),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨(R Z746 u16 16),Z5202,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1585,Z6825,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7653,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩,⟨⟨Z1021,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1021,Z1021⟩,⟨Z1858,(R Z6980 u70 70),Z1858,Z1858⟩,Z2652,(R Z3918 u87 87)⟩⟩,⟨⟨⟨Z173,Z4708,Z173,Z173⟩,⟨(R Z1224 u8 8),(R Z6078 u70 70),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2063,Z7244,Z2063,Z2063⟩,(R u128 Z2871 128)⟩,⟨⟨(R u26 Z479 26),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 Z1430 28),Z6624,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2244 43),(R Z7480 u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z5272,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1625,Z6875,Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7676,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z5586 u62 62) u87 87) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,(R Z7023 u70 70),Z1885,Z1885⟩,Z2680,(R (R Z4114 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4364 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z5764,Z1112,Z1112⟩,⟨Z1970,Z7111,Z1970,Z1970⟩,Z2776⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1305 u90 90),(R Z6314 u82 82),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2100,(R Z7411 u82 82),Z2100,Z2100⟩,Z2942⟩,⟨⟨(R u28 Z579 28),(R Z4978 u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1510,(R Z6781 u82 82),Z1510,Z1510⟩,⟨(R u45 Z2311 45),Z7557,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3325⟩,⟨⟨Z970,(R Z5335 u87 87),Z970,Z970⟩,⟨Z1743,(R (R Z6938 u70 70) u82 82),Z1743,Z1743⟩,⟨(R u49 Z2530 49),Z7791,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4520,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1153,(R (R Z5826 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2015,Z7159,Z2015,Z2015⟩,Z2816⟩,⟨⟨(R Z323 u8 8),(R Z4838 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1325 26),Z6440,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2202,(R Z7430 u82 82),Z2202,Z2202⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z660 109),Z5032,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,Z6806,Z1573,Z1573⟩,⟨Z2329,Z7610,Z2329,Z2329⟩,Z3434⟩,⟨⟨(R u28 Z998 28),Z5390,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u107 Z1815 107),(R Z6966 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z7843,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4616 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,Z6012,Z1171,Z1171⟩,⟨Z2046,Z7215,Z2046,Z2046⟩,Z2850⟩,⟨⟨(R u80 Z396 80),(R Z4869 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1412,Z6526,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z7464 u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z750,(R Z5224 u87 87),Z750,Z750⟩,⟨Z1589,Z6851,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7657,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3517⟩,⟨⟨(R (R Z1036 u82 82) u92 92),(R Z5542 u87 87),(R (R Z1036 u82 82) u92 92),(R (R Z1036 u82 82) u92 92)⟩,⟨Z1863,(R Z7003 u70 70),Z1863,Z1863⟩,Z2663,(R (R (R Z4042 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z180,(R (R Z4724 u62 62) u126 126),Z180,Z180⟩,⟨Z1243,Z6114,Z1243,Z1243⟩,⟨Z2077,Z7263,Z2077,Z2077⟩,(R u128 Z2877 128)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1468,(R (R Z6716 u70 70) u82 82),Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R Z7486 u82 82),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3252⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5280,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u28 Z1636 28),(R Z6889 u70 70),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2511 113),Z7682,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩,⟨⟨Z1096,(R (R Z5691 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1889,(R Z7032 u70 70),Z1889,Z1889⟩,(R u113 Z2712 113),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4392 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z5770,Z1125,Z1125⟩,⟨Z1981,Z7115,Z1981,Z1981⟩,Z2783⟩,⟨⟨(R u65 Z239 65),(R Z4790 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z6334 u82 82),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7416 u82 82),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2986⟩,⟨⟨(R u80 Z604 80),(R (R Z5000 u62 62) u126 126),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1516,(R Z6787 u82 82),Z1516,Z1516⟩,⟨(R u109 Z2316 109),Z7570,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨(R Z984 u87 87),Z5353,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,(R (R Z6942 u70 70) u82 82),Z1769,Z1769⟩,⟨(R u113 Z2550 113),Z7800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,(R (R Z5845 u62 62) u126 126),Z1157,Z1157⟩,⟨Z2021,Z7168,Z2021,Z2021⟩,Z2830⟩,⟨⟨(R Z347 u87 87),(R Z4848 u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 Z1365 28),Z6464,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2212 43),(R Z7438 u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5040 u62 62) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1577,Z6812,Z1577,Z1577⟩,⟨(R u109 Z2356 109),Z7619,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨Z1002,(R (R Z5406 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z6971 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2617 113),Z3875⟩⟩,⟨⟨⟨Z139,Z4640,Z139,Z139⟩,⟨Z1203,(R Z6052 u70 70),Z1203,Z1203⟩,⟨Z2050,Z7225,Z2050,Z2050⟩,Z2859⟩,⟨⟨(R Z402 u70 70),(R (R (R Z4874 u8 8) u62 62) u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z6576,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2236 107),(R Z7470 u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z764,(R Z5234 u87 87),Z764,Z764⟩,⟨Z1611,Z6857,Z1611,Z1611⟩,⟨(R (R Z2458 u16 16) u64 64),Z7664,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R Z1040 u92 92),(R Z5558 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1873,(R Z7010 u70 70),Z1873,Z1873⟩,Z2670,(R Z4068 u87 87)⟩⟩,⟨⟨⟨Z186,(R Z4740 u8 8),Z186,Z186⟩,⟨(R Z1251 u87 87),Z6140,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2081,Z7287,Z2081,Z2081⟩,(R u128 Z2881 128)⟩,⟨⟨(R u43 Z531 43),Z4921,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1494,(R Z6723 u70 70),Z1494,Z1494⟩,⟨(R u107 Z2272 107),Z7507,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5293,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 Z1660 128),(R (R Z6902 u70 70) u82 82),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2515 113),Z7721,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩,⟨⟨Z1100,(R (R Z5715 u62 62) u126 126),Z1100,Z1100⟩,⟨(R u109 Z1924 109),(R Z7069 u82 82),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4246 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5745 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1943,(R Z7078 u82 82),Z1943,Z1943⟩,Z2750⟩,⟨⟨Z191,(R Z4746 u8 8),Z191,Z191⟩,⟨Z1292,(R Z6296 u82 82),Z1292,Z1292⟩,⟨Z2088,(R Z7402 u82 82),Z2088,Z2088⟩,(R u128 Z2886 128)⟩,⟨⟨(R u107 Z551 107),Z4942,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1500,Z6736,Z1500,Z1500⟩,⟨(R u107 Z2277 107),Z7535,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5308 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1678,(R Z6913 u70 70),Z1678,Z1678⟩,⟨Z2522,Z7778,Z2522,Z2522⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u70 70),Z5782,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1992 u70 70),Z7141,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2795⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R Z4797 u8 8) u62 62) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z6356,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2176,(R Z7421 u82 82),Z2176,Z2176⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u45 Z634 45),Z5016,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,Z6794,Z1521,Z1521⟩,⟨(R u109 Z2322 109),Z7598,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨(R u28 Z991 28),Z5374,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1778,(R Z6951 u70 70),Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z7819,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4582 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1162,(R (R Z5864 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2032,(R Z7194 u82 82),Z2032,Z2032⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z352 u87 87),(R Z4861 u8 8),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1403,Z6476,Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z7455 u82 82),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u78 Z716 78),(R (R Z5056 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1582,Z6822,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7639,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3495⟩,⟨⟨(R u28 Z1007 28),(R (R Z5471 u62 62) u126 126),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1850,(R Z6977 u70 70),Z1850,Z1850⟩,Z2647,Z3885⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4688 u62 62) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1216,(R Z6068 u70 70),Z1216,Z1216⟩,⟨Z2057,Z7239,Z2057,Z2057⟩,Z2867⟩,⟨⟨Z455,(R Z4884 u8 8),Z455,Z455⟩,⟨(R u28 (R u26 Z1427 26) 28),Z6594,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2241 107),(R Z7476 u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5266 u62 62) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1622 u87 87),Z6869,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7673,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3618⟩,⟨⟨Z1076,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1076,Z1076⟩,⟨Z1880,(R Z7018 u70 70),Z1880,Z1880⟩,Z2676,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4284,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R (R Z5759 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1962,Z7098,Z1962,Z1962⟩,Z2770⟩,⟨⟨(R u1 Z195 1),(R Z4774 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u90 90),(R Z6304 u82 82),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2094,(R Z7406 u82 82),Z2094,Z2094⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z558 107),(R (R Z4964 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z6758,Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z7546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3315 128)⟩,⟨⟨Z958,(R Z5329 u87 87),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6934 u70 70) u82 82),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z7785,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4506 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1150,Z5792,Z1150,Z1150⟩,⟨Z1996,Z7155,Z1996,Z1996⟩,Z2804⟩,⟨⟨Z315,(R (R Z4823 u8 8) u87 87),Z315,Z315⟩,⟨(R u28 (R u26 Z1322 26) 28),Z6416,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2197,(R Z7427 u82 82),Z2197,Z2197⟩,(R u107 Z3031 107)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5025,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),Z6801,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2326 109),Z7602,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨Z995,Z5379,Z995,Z995⟩,⟨Z1782,(R Z6962 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z7833,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,Z5984,Z1166,Z1166⟩,⟨Z2041,(R Z7198 u82 82),Z2041,Z2041⟩,Z2844⟩,⟨⟨(R u80 Z387 80),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1409 u92 92),Z6484,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2228 107),(R Z7459 u82 82),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z747 u16 16),Z5203,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1586,Z6826,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7654,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3501⟩,⟨⟨Z1022,(R Z5531 u87 87),Z1022,Z1022⟩,⟨Z1859,(R Z6988 u70 70),Z1859,Z1859⟩,Z2659,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z174,(R (R Z4716 u62 62) u126 126),Z174,Z174⟩,⟨Z1239,(R Z6086 u70 70),Z1239,Z1239⟩,⟨Z2066,Z7246,Z2066,Z2066⟩,Z2873⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 Z1432 28),Z6630,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2246 43),(R Z7481 u82 82),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5275 u62 62) u126 126),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u28 Z1626 28),(R (R Z6886 u70 70) u82 82),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2508 113),Z7678,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨(R Z1091 u87 87),Z5653,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,(R Z7025 u70 70),Z1886,Z1886⟩,(R u49 Z2682 49),(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4380 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z5765,Z1113,Z1113⟩,⟨Z1972,Z7112,Z1972,Z1972⟩,Z2779⟩,⟨⟨(R u65 Z232 65),(R Z4783 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,(R Z6316 u82 82),Z1306,Z1306⟩,⟨Z2101,(R Z7412 u82 82),Z2101,Z2101⟩,Z2946⟩,⟨⟨(R Z587 u16 16),Z4992,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1513,(R Z6784 u82 82),Z1513,Z1513⟩,⟨(R u109 Z2313 109),Z7558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337⟩,⟨⟨Z971,(R (R (R Z5338 u62 62) u87 87) u126 126),Z971,Z971⟩,⟨Z1754,(R (R Z6939 u70 70) u82 82),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7792,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R (R Z5830 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2017,Z7160,Z2017,Z2017⟩,Z2819⟩,⟨⟨Z330,(R Z4839 u8 8),Z330,Z330⟩,⟨(R u26 Z1326 26),Z6452,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2203,(R Z7432 u82 82),Z2203,Z2203⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z663 109),(R (R Z5034 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1574,Z6809,Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z7612,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z999,Z5398,Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z6967 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z7849,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R Z6034 u70 70),Z1172,Z1172⟩,⟨Z2047,Z7216,Z2047,Z2047⟩,Z2852⟩,⟨⟨(R u80 Z397 80),(R Z4871 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z6528,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2233 107),(R Z7465 u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z752 80),(R Z5225 u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1590,Z6852,Z1590,Z1590⟩,⟨Z2435,Z7660,Z2435,Z2435⟩,Z3519⟩,⟨⟨(R (R Z1037 u82 82) u92 92),(R Z5546 u87 87),(R (R Z1037 u82 82) u92 92),(R (R Z1037 u82 82) u92 92)⟩,⟨Z1866,(R Z7004 u70 70),Z1866,Z1866⟩,Z2664,(R (R (R Z4044 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z4732 u62 62) u126 126),Z181,Z181⟩,⟨Z1246,Z6120,Z1246,Z1246⟩,⟨Z2078,Z7276,Z2078,Z2078⟩,Z2878⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4899 u8 8) u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1471,(R Z6718 u70 70),Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z7492,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3263⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5281,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6892 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z7701,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩,⟨⟨Z1097,(R (R Z5703 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1890,(R Z7034 u70 70),Z1890,Z1890⟩,(R u113 Z2713 113),(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4404 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R (R Z5772 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1983,Z7125,Z1983,Z1983⟩,(R Z2784 u126 126)⟩,⟨⟨(R Z244 u70 70),(R Z4791 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z6336 u82 82),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7417 u82 82),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u80 Z609 80),Z5002,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1517,(R Z6788 u82 82),Z1517,Z1517⟩,⟨(R u109 Z2317 109),Z7574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R Z985 u87 87),Z5356,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1770,(R (R Z6943 u70 70) u82 82),Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z7803,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1158,(R (R Z5852 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2022,(R Z7189 u82 82),Z2022,Z2022⟩,(R Z2835 u87 87)⟩,⟨⟨Z348,(R Z4849 u8 8),Z348,Z348⟩,⟨Z1397,Z6466,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7440 u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3052⟩,⟨⟨(R u78 Z703 78),(R (R Z5045 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1578,Z6813,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7623,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3467⟩,⟨⟨(R u28 Z1003 28),Z5408,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1830 107),(R Z6973 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2626,Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z4644 u62 62) u126 126),Z141,Z141⟩,⟨Z1206,(R Z6054 u70 70),Z1206,Z1206⟩,⟨Z2051,Z7227,Z2051,Z2051⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4876 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1419 28),Z6582,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2237 107),(R Z7471 u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨Z1614,Z6858,Z1614,Z1614⟩,⟨(R (R Z2459 u16 16) u64 64),Z7665,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R (R Z1041 u82 82) u92 92),(R Z5561 u87 87),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨Z1875,(R Z7011 u70 70),Z1875,Z1875⟩,Z2671,Z4080⟩⟩,⟨⟨⟨Z187,(R Z4741 u8 8),Z187,Z187⟩,⟨(R Z1252 u87 87),Z6160,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2082,Z7288,Z2082,Z2082⟩,Z2882⟩,⟨⟨(R u107 Z542 107),Z4932,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1496,(R Z6724 u70 70),Z1496,Z1496⟩,⟨(R u107 Z2273 107),Z7509,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5294,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6904 u70 70),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2516 113),Z7728,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3684⟩,⟨⟨Z1101,Z5716,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R Z7070 u82 82),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113),Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23056 ok23056)
