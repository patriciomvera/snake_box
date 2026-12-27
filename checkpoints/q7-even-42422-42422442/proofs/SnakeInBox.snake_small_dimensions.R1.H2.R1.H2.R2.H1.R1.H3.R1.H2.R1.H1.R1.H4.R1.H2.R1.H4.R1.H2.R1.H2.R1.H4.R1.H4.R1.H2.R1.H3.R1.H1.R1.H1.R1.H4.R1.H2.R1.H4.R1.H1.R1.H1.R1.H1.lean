import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s39023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 13690830888) (lf 88521357598865) (lf 88521357598865)) (node (lf 8254873651) (lf 950357387439915022) (lf 8254873651) (lf 8254873651)) (node (lf 1810587) (lf 87970325856268) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 138552290541646) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575585) (lf 1004403882979688484) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 6567806583544469602324) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 927851479636181032) (lf 4362477613) (lf 4362477613)) (node (lf 1044953874296242312) (lf 130856849883184) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986896947) (lf 104464342941758) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671562903) (lf 1134986279391297552) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 1004379691844468744) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 6789068426640514777096) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457101795695841518534718) (lf 855777391849898026) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 11543756844) (lf 319523) (lf 319523)) (node (lf 8389091381) (lf 950349691261059092) (lf 8389091381) (lf 8389091381)) (node (lf 8389369941) (lf 828739301008605196) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 6715425577628246376478) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 950357389050527782) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 90170691289124) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 927853686511222860) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 7600977387255553949740) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928820162573) (lf 116010825416760) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576213) (lf 765702099828031524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 810731499300388888) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 1004403881100640264) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 738665111048454152) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3293449) (lf 93465736773674) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 116560447045686) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738356211743) (lf 1071972719723921428) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 9002677718788222386190) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121270329483268) (lf 11544059948) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315234829) (lf 9298113863140357341214) (lf 7315234829) (lf 7315234829)) (node (lf 13490512007) (lf 1099000915765919782) (lf 13490512007) (lf 13490512007)) (node (lf 7047274537) (lf 1044926383753330726) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 1135006070600597556) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 1099000917376532542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523800631) (lf 828752498637864996) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822186296669536392) (lf 7379562404179991855128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655861) (lf 116009215295500) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 828737101985349640) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 1071961172301299760) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 122608701145156) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 882783597659455502) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600049) (lf 100064014286888) (lf 7449600049) (lf 7449600049)) (node (lf 99135754527527676485877828) (lf 1071972721200316458) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429645) (lf 127554087092272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108257235077) (lf 927820693310341136) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 900825487046672448) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 134155384815724) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599027) (lf 91266713255974) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960982613777399830) (lf 100066161770526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825541145) (lf 122604942622732) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 882780299124572168) (lf 14564270233) (lf 14564270233)) (node (lf 3162407) (lf 1044936275599687736) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 16912449576) (lf 123705863954577) (lf 123705863954577)) (node (lf 102816351084699) (lf 950363984509779982) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 87970326347788) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 89462576903014139050622984) (lf 14228111444) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 581699) (lf 116009483239460) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 828743699055116308) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 1008905283517022260) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 1008919572671741992) (lf 4362477585) (lf 4362477585)) (node (lf 13893214411) (lf 1004403883919212594) (lf 13893214411) (lf 13893214411)) (node (lf 16443662515) (lf 1071964474192019524) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 116009215262728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 747685508200841224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16913268928) (lf 93465736511530) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 109963242962996) (lf 1368227) (lf 1368227)) (node (lf 8389140525) (lf 1004396185324437524) (lf 8389140525) (lf 8389140525)) (node (lf 16980386013) (lf 1044912086343614476) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 8264961087021922041886) (lf 3020251173) (lf 3020251173)) (node (lf 117111747289221) (lf 950363986120392742) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 882795697656070180) (lf 16040927463) (lf 16040927463))) (node (node (lf 720655664502898824) (lf 116561319805012) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213615283) (lf 8265096202707324796972) (lf 133603213615283) (lf 133603213615283)) (node (lf 121509793800333) (lf 116010825646136) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 882795691481890852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88520954912905) (lf 1134990677302902808) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 116007604191240) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 747672308155727880) (lf 2023641) (lf 2023641)) (node (lf 3293453) (lf 828760191729549360) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 122606687879206) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 87970460073998) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743109) (lf 12215148598) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 819754091852234792) (lf 95119165653132) (lf 95119165653132)) (node (lf 8486430125394151096454) (lf 1004400584847409194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 93469226172458) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171315) (lf 7379562420672666271798) (lf 7852171315) (lf 7852171315)) (node (lf 131405532717199) (lf 1071972722945146948) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852597305) (lf 855774096402137124) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080595987) (lf 864774699795087384) (lf 2080595987) (lf 2080595987)) (node (lf 31339772715033) (lf 950352989259120652) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 1044909887320358920) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 107759387836464) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 113263120072776) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935583414) (lf 14161281132) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990887) (lf 1071934784022609934) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 16912449571) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 954865381221548072) (lf 7449436199) (lf 7449436199)) (node (lf 128106595147973) (lf 116010422517808) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944442740780) (lf 828760198708920370) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 954846693886673028) (lf 9297969740255699828752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 7822347334334842257472) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 6124949611188743929864) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250171) (lf 7231952430489609371686) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357615255) (lf 112160789856286) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115288719513) (lf 1099000914021089292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1071931485487497224) (lf 1007709) (lf 1007709)) (node (lf 3162411) (lf 8560172060188781084734) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 102266124582956) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126004372998078618) (lf 122605076611086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 738667310071709708) (lf 1663131) (lf 1663131))) (node (node (lf 684626317392527492) (lf 3391869) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431499) (lf 819741997224230942) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 116009483468836) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 801722102901522452) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 900822190994817082) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 116556688949288) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13893197963) (lf 1044957721042681906) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 1099005863165591656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 950350789967396872) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 828750301493657608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 9002812842170206535722) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1423205656265441324) (lf 950360686377500692) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 1135030266232471756) (lf 828739302619283468) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624270987) (lf 1134990677302861848) (lf 13624270987) (lf 13624270987)) (node (lf 3288703013) (lf 837756400565698590) (lf 3288703013) (lf 3288703013)) (node (lf 8412634141899923931268) (lf 122606687223846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1071946882005975076) (lf 16577847527) (lf 16577847527))) (node (node (lf 87970662170760) (lf 684626310882066448) (lf 87970662170760) (lf 87970662170760)) (node (lf 6863008549520194945170) (lf 7527136372163099492404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120960038027404) (lf 1099000916973879352) (lf 120960038027404) (lf 120960038027404)) (node (lf 1135041812513980596) (lf 1071946878650023972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007061) (lf 6715425574329711493144) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 1044957718224109576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 8560036922513145774088) (lf 1728663) (lf 1728663)) (node (lf 3522833) (lf 101160438923312) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 6912663591) (lf 116560715481146) (lf 6912663591) (lf 6912663591)) (node (lf 4228341791) (lf 14966587440) (lf 4228341791) (lf 4228341791)) (node (lf 15101272225) (lf 738668407435853838) (lf 15101272225) (lf 15101272225))) (node (node (lf 774698310208405636) (lf 12886237248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686631) (lf 1135006070465789992) (lf 3288686631) (lf 3288686631)) (node (lf 40136939708425) (lf 1004407181917274154) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1044928582776586282) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 711647908646338576) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639445) (lf 9298086854736732602422) (lf 3825639445) (lf 3825639445)) (node (lf 1071978770998050958) (lf 134154579509328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1693418338057388088) (lf 1044925280752042020) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10671579275) (lf 9298086838244058185752) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 1004403881369075724) (lf 35737953542169) (lf 35737953542169)) (node (lf 729161) (lf 801715505831755784) (lf 729161) (lf 729161)) (node (lf 3490079) (lf 127550597431344) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 13422805064) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015844192414) (lf 1004393987374891044) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925315) (lf 801728704534691860) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 1032227) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228177935) (lf 900825483422728232) (lf 4228177935) (lf 4228177935)) (node (lf 119310502109321) (lf 116011227922480) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 1098976176351641650) (lf 16040943823) (lf 16040943823))) (node (node (lf 954862087250813060) (lf 7527109330774125920272) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025317) (lf 9298113881832055013440) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728707) (lf 630578721870413832) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347548) (lf 9002839861568947552294) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282383) (lf 138549069316126) (lf 105014166282383) (lf 105014166282383)) (node (lf 864792845495992472) (lf 950349690858405902) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007691) (lf 6789041407241773760524) (lf 1007691) (lf 1007691)) (lf 3260721)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 113261241024556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362559541) (lf 122605076840462) (lf 4362559541) (lf 4362559541)) (node (lf 6510321749) (lf 6789149493632830849036) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803498022609030) (lf 3408255) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1053944578930204834) (lf 927828389891735582) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115941660810297348) (lf 950352991003951142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 1008913531800387648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92484965266054652776169490) (lf 6862999537914772619308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928551710789) (lf 1098994319501459506) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564565) (lf 7010510435711887654948) (lf 7852564565) (lf 7852564565))) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 116007603929096) (lf 105015777091751) (lf 105015777091751)) (node (lf 778263) (lf 1098966279136378888) (lf 778263) (lf 778263)) (node (lf 3318163) (lf 9002866885365735079978) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 105565330604086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 116008409497620) (lf 4362592315) (lf 4362592315)) (node (lf 778271) (lf 76973062357004) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 327715) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 7822284265248361283614) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302198343) (lf 122606687453222) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 801732003874881574) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 94567664025616) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 9298023803242437673012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806735) (lf 1044957721847988286) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041811574325428) (lf 9002812838871671652388) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007049) (lf 7822239225953552613400) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 1071979315988381704) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 7231889363602151653384) (lf 2023623) (lf 2023623)) (node (lf 3293461) (lf 1098979471933243440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 4764852231) (lf 4764852231)) (node (lf 126456052375714) (lf 109964048269376) (lf 126456052375714) (lf 126456052375714)) (node (lf 8523341879) (lf 122607895838776) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 78070694674446) (lf 942147) (lf 942147))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259879) (lf 927841584031383592) (lf 4228259879) (lf 4228259879)) (node (lf 57729796874309) (lf 122606955659306) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 101165807632432) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 837748699420753936) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 9298023806540972556346) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 1071984269629177960) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389615675) (lf 828753594659766310) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 9298167903037351002136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825639449) (lf 116007872626700) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 9002839845076273135624) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 9002839868166017318962) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 138552156323916) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362543153) (lf 122606552743972) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927820697673220230) (lf 105564055535656) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142112670088564097038) (lf 1008911876090232872) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 972888033719779464) (lf 14965932080) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949928) (lf 1044936279357980728) (lf 1949928) (lf 1949928))) (node (node (lf 2080563219) (lf 9298023783451228373008) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296319140) (lf 1135019264740130892) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 6789041405042750504968) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884496544902529118) (lf 1098969576328790054) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104918) (lf 12214255656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 950352989393338382) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 9002677717688710758412) (lf 1827037) (lf 1827037)) (lf 3309875))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 13825065000) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276715) (lf 1004400582968360974) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 828750301762093068) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 13825458254) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953526433) (lf 950363985986175012) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 6789167512429386874900) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 864790095440904244) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 1008916274136809512) (lf 3288702993) (lf 3288702993)) (node (lf 1663051) (lf 134154579509296) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 1071961175657136190) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893319) (lf 86871619387416) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930803) (lf 950337595827666952) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 666607517010395144) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072801) (lf 882798990016774186) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 100067638165556) (lf 352291) (lf 352291)) (node (lf 8389091373) (lf 950350790772703252) (lf 8389091373) (lf 8389091373)) (node (lf 8389369933) (lf 855760899175481356) (lf 8389369933) (lf 8389369933))) (node (node (lf 2885804043) (lf 10939924496) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 8264952079822667284510) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 1004400584578973734) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 801730904363253796) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417992845) (lf 954875284275494988) (lf 88520417992845) (lf 88520417992845)) (node (lf 100617462112403) (lf 7822338316140471222316) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132458639373) (lf 122607895183416) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664576181) (lf 765702103854563364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 819738698689347608) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322675) (lf 950363984107126792) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 8560027915313891016712) (lf 1777875) (lf 1777875)) (node (lf 3195149) (lf 1044928579286925354) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 123157516910646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 1098994317488193556) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 13087637548) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 9298167906335885885470) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503843527) (lf 116009885630506) (lf 15503843527) (lf 15503843527)) (node (lf 7047258185) (lf 91270203408422) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864371) (lf 7084387493895012302902) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644899552838074382) (lf 116011630723140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880247) (lf 8781478931584518651940) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822190145161576584) (lf 7600923333064909127704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558569) (lf 122606285062156) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 855758700152225800) (lf 6510288981) (lf 6510288981)) (node (lf 3473689) (lf 1098982770468175920) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 138551351017536) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 14161281104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 8560172033800502018062) (lf 1876163) (lf 1876163))) (node (node (lf 5301739535) (lf 15033720928) (lf 5301739535) (lf 5301739535)) (node (lf 7449485327) (lf 864793387331960872) (lf 7449485327) (lf 7449485327)) (node (lf 99135754527523827993837576) (lf 1071979318270083114) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68726792233005) (lf 10738303024) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 1008885487810969616) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 7600977398250670227520) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1099009165123027054) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980599019) (lf 1098969576328527910) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399822) (lf 102265185058846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94298575369917379513745432) (lf 1071972719187050508) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1008925627771322520) (lf 882780301003620360) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227943) (lf 101162318168120) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 1032232) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001260109995) (lf 1004407180038225934) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 1098966279404814348) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826477860678582280) (lf 138553498501216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 122606553006116) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 81371108605972) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 1135006073083625524) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605737) (lf 1135020364117164072) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772262603) (lf 950367285460631602) (lf 15772262603) (lf 15772262603)) (node (lf 16846348531) (lf 127554087092304) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546503) (lf 100065759117336) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855638) (lf 122606285029384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 765699906710355976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3162371) (lf 1098971775351783466) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 112162266251316) (lf 1400995) (lf 1400995)) (node (lf 8389042221) (lf 116008409235476) (lf 8389042221) (lf 8389042221)) (node (lf 14832804045) (lf 76973062094860) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 9297978755151535980574) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840311429) (lf 1004407181648838694) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 90170691551268) (lf 16577798375) (lf 16577798375))) (node (node (lf 720655664502898824) (lf 123158389571680) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 9298113870836938735660) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960038027460) (lf 1071972722139840568) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104664330421) (lf 90165322580004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715631349909) (lf 83571339755544) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 74773166686216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 6789149491433807593480) (lf 1777815) (lf 1777815)) (node (lf 3375377) (lf 855781789896425520) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 3691323431) (lf 109963645616186) (lf 3691323431) (lf 3691323431)) (node (lf 4228341815) (lf 116009886548010) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 855771899660582926) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787525) (lf 13087719478) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611226252) (lf 864790088797028392) (lf 11611226252) (lf 11611226252)) (node (lf 1646665) (lf 950360687853895722) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 801734202898137130) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7822284278442500816950) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 1098994320709419076) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693418338862825560) (lf 882795694166409252) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 2080595979) (lf 7822320290746845429784) (lf 2080595979) (lf 2080595979)) (node (lf 3825655849) (lf 116007872364556) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 74774038839304) (lf 6510288969) (lf 6510288969)) (node (lf 3408159) (lf 127550328799280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 864796144299327646) (lf 130856850292846) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 738678309751390228) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 16912769148) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210703) (lf 1008908577555300392) (lf 4228210703) (lf 4228210703)) (node (lf 110514274869385) (lf 122607492284464) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 855781796473192498) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 7084369458605781860368) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 8265069192104676802624) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 630578717843881992) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135045111048913082) (lf 828753596270444582) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 88521357615247) (lf 113260301500446) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115288703129) (lf 950340894765252622) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 1098953083654373384) (lf 761883) (lf 761883)) (node (lf 3457327) (lf 1044939574134571070) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 105564659515436) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1126004372998013082) (lf 1044951121556996110) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 8560027917512914272268) (lf 2056347) (lf 2056347))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 837756396002148382) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 122606553235492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 9002812830075578630164) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398541) (lf 927843788759089210) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 1135030259721961512) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 116010422992946) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 1099009161700474990) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 112160387203096) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957927) (lf 1004393985495842824) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 87970057682952) (lf 729159) (lf 729159)) (node (lf 3260675) (lf 828755797172748330) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205655862738988) (lf 950363984912433172) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 794719) (lf 828739304498331660) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 1134990677303123992) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 7379562407478526738462) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 1044951123167608870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1098968479770247204) (lf 16040911047) (lf 16040911047))) (node (node (lf 87970662154376) (lf 7084234350616960499728) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273753084066) (lf 7600923348458071916596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 990904631520952460) (lf 1004410481794383934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135041812513849524) (lf 1098968476816900132) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715631349897) (lf 7084360455804573614104) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 116007604420616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 9002758780282980319240) (lf 1827015) (lf 1827015)) (node (lf 3178773) (lf 1044936275599491120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 123157785346106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341883) (lf 116010423418930) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714764448) (lf 747675610717143054) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918813498284261508) (lf 13087801408) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259883) (lf 837769590141796392) (lf 4228259883) (lf 4228259883)) (node (lf 57729796874311) (lf 950367284923760682) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 93469226663978) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836929063844724740) (lf 7084261372214724771856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7852204085) (lf 927841587252805686) (lf 7852204085) (lf 7852204085)) (node (lf 1071978770998018190) (lf 127557509677160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1693417238545760312) (lf 6567806593440074252326) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12550660251) (lf 8265096191712208519192) (lf 12550660251) (lf 12550660251)) (node (lf 4362543157) (lf 950363984375562252) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 828737103596027912) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 134148204101680) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 113263388508236) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 950352990869733412) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1044923084413141012) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 1335422) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600039) (lf 918839882200645672) (lf 7449600039) (lf 7449600039)) (node (lf 128106595131529) (lf 122608297689136) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 855785095008075832) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 7379562399781945344016) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1135012667670364224) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990867) (lf 720654014831771656) (lf 1990867) (lf 1990867)) (node (lf 16980599029) (lf 8560145025396877279270) (lf 16980599029) (lf 16980599029))) (node (node (lf 105014032031887) (lf 10604232734) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717040857240) (lf 1004392886386851854) (lf 101717040857240) (lf 101717040857240)) (node (lf 614427) (lf 639588118269378572) (lf 614427) (lf 614427)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624741008) (lf 116559775957036) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362559533) (lf 1071979316391034894) (lf 4362559533) (lf 4362559533)) (node (lf 6510321741) (lf 8560036924712169029644) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803498022609028) (lf 3441023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053936882281627786) (lf 1008893184392364062) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 1004396186532397094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099005867796758692) (lf 1098959680724140052) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10035389090457605750796) (lf 107215269642304) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031319406406334308386) (lf 7527172396562072010796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 42336231399437) (lf 950363987328352312) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852433461) (lf 747687703466000420) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560988168) (lf 138548666662936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802505339063) (lf 122604673695752) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 6125057697579801018376) (lf 974919) (lf 974919)) (node (lf 3350935) (lf 882798990822244394) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 109963377180726) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356244511) (lf 1044951121959649300) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 1044912086612508684) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 1335336) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 9298023791147809767454) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 1071972720931880998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 828753601639153702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 98965710602256) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 864790092957876276) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 122608298065982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 7010591500505180471332) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 819738703521300504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 1098994316682887176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630359) (lf 765686708812726280) (lf 1630359) (lf 1630359)) (node (lf 3326229) (lf 104458973855792) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 126455045701766) (lf 112163071557696) (lf 126455045701766) (lf 126455045701766)) (node (lf 69823216672799) (lf 116011228725310) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 78072573722638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891648401540) (lf 13826023502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288653839) (lf 954863182198259752) (lf 3288653839) (lf 3288653839)) (node (lf 44535120437257) (lf 1044951123436044330) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 104464342564912) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 864770297587630096) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 864793391492759610) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 1099005866588143720) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523833459) (lf 855775192826642470) (lf 8523833459) (lf 8523833459))) (node (node (lf 1302559) (lf 10603528222) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 122604942393356) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 7231979435594699227144) (lf 14564368537) (lf 14564368537)) (node (lf 3260709) (lf 8560145035292481929272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 13691240524) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047669808) (lf 950357388916310052) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 738671708118220820) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394321764490) (lf 109964249595944) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328850567661961230) (lf 1135012667535654952) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1044945627757707400) (lf 127558314950704) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 101165808058424) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 864770301748576272) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296319124) (lf 8265096221399022469198) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400632900) (lf 7010402333927667777544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902398014) (lf 1071947978162143270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104910) (lf 12482723880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341811) (lf 1004396184921784334) (lf 4228341811) (lf 4228341811)) (node (lf 1810643) (lf 738678309214519308) (lf 1810643) (lf 1810643)) (lf 3326259))))) (node (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 123705863954585) (lf 14227767336) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 950360685974847502) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 87970326118412) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128457) (lf 123159530176596) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624272032) (lf 1004407181514620964) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693637) (lf 9002776801278559600660) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 878307492533633076) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477609) (lf 1135019264605519912) (lf 4362477609) (lf 4362477609)) (node (lf 5302231115) (lf 134155384815664) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 1098982773421408318) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 10200875032) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 1004380791356112904) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 9002677715489687502856) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072769) (lf 93463857463338) (lf 2072769) (lf 2072769)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 102266661453876) (lf 417827) (lf 417827)) (node (lf 4362510381) (lf 1004393986301149204) (lf 4362510381) (lf 4362510381)) (node (lf 15101305045) (lf 882782497342357516) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 3288703019) (lf 6863008537417445982238) (lf 3288703019) (lf 3288703019)) (node (lf 117111478853765) (lf 950360687585460262) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 828752502127525924) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992841) (lf 1135019269370642508) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945179827) (lf 8265060173910305767468) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928551661581) (lf 1044951124375568440) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706483601589) (lf 828752495148138532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88520954929289) (lf 864774695634141208) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 1004407179635572744) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 738665112927502344) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 1098971775352274986) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 138550679928886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592287) (lf 122606553661476) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 747685508603494414) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 12080930868) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 864785690750451752) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893165191) (lf 122606955397162) (lf 13893165191) (lf 13893165191)) (node (lf 7047028777) (lf 1071947981517602854) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 9297996782744185028662) (lf 3557187621) (lf 3557187621)) (node (lf 131405532717255) (lf 116011630952516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 9002839860469435924516) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161560200) (lf 7822284261949826400280) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558553) (lf 1004392886252634124) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 882780298319101960) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 107757508788272) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 12885934144) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 14966587472) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 1044913185855504398) (lf 1876131) (lf 1876131))) (node (node (lf 5301854223) (lf 15033172035) (lf 5301854223) (lf 5301854223)) (node (lf 4228210727) (lf 918836583665713192) (lf 4228210727) (lf 4228210727)) (node (lf 99135754527527676485877768) (lf 1098994318964588586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788191944845590572) (lf 130852622024752) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283269) (lf 1134986279256391696) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 9298077853035035983936) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 5239505895649074839560) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980598971) (lf 7010564480006927826982) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960982613777367054) (lf 105563719991326) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288719541) (lf 1071979316256817164) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1044909887320621064) (lf 761939) (lf 761939)) (node (lf 3424553) (lf 9003056044246666379320) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 98967589650476) (lf 106113677861009) (lf 106113677861009)) (node (lf 855786745484361882) (lf 950367283044712462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 6272631652368769122316) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 15033417824) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 1044951123033391140) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1098959680723877908) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 98966986276916) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055115281) (lf 113258154016808) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758980235) (lf 116010422763570) (lf 13758980235) (lf 13758980235)) (node (lf 16577880243) (lf 134151156957264) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (node (lf 93696104703966975552176150) (lf 950349690455752712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 87970057420808) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 6789203553321033809962) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 113261777895476) (lf 1466531) (lf 1466531)) (node (lf 1423172670513905708) (lf 122605479002132) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 16980353237) (lf 1098955282677366796) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403045515) (lf 107212584583192) (lf 10403045515) (lf 10403045515)) (node (lf 3020251149) (lf 819742002056183838) (lf 3020251149) (lf 3020251149)) (node (lf 125908377182341) (lf 950367284655325222) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 1044925284241702948) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724123619464) (lf 138551552360572) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213631667) (lf 7084369478396991160372) (lf 133603213631667) (lf 133603213631667)) (node (lf 990904631520952460) (lf 1071979319209607224) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 134705544077493) (lf 1044925280483147812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094446217) (lf 7822194189957278826520) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 122604673957896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 7010510420318724866056) (lf 1728711) (lf 1728711)) (node (lf 3440913) (lf 97863783039024) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 2751782919) (lf 112162668904506) (lf 2751782919) (lf 2751782919)) (node (lf 34638576148511) (lf 122606956314666) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305049) (lf 87970460336142) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552868493) (lf 12483584058) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 900818886352863272) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535120453701) (lf 1004403883382341674) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 855777398426681386) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46730922074131) (lf 138548129792016) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987412501) (lf 864791192469504054) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770998051014) (lf 127557509644368) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693418338862825528) (lf 1044925280483409956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3959676955) (lf 9298059816646293913624) (lf 3959676955) (lf 3959676955)) (node (lf 3825655833) (lf 122604942131212) (lf 3825655833) (lf 3825655833)) (node (lf 794713) (lf 1098953083654111240) (lf 794713) (lf 794713)) (node (lf 3440927) (lf 7248412720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935583390) (lf 134154579869812) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892515) (lf 747685509006147604) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600043) (lf 1135009369000722472) (lf 7449600043) (lf 7449600043)) (node (lf 128106595147913) (lf 116010825220144) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735143) (lf 97867272945714) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 9297978747454954586128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 9298086860234290741312) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 630578719991365640) (lf 696403) (lf 696403)) (node (lf 2072701) (lf 8560118003799113007142) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 116558836432926) (lf 105014166282395) (lf 105014166282395)) (node (lf 864792845495992472) (lf 116009215311886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007699) (lf 720654015100207116) (lf 1007699) (lf 1007699)) (node (lf 3211569) (lf 9003083069142965534782) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 109962706092076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1126002723126591642) (lf 1044957718626762766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 738667311950757900) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204227498123) (lf 864777994169024542) (lf 129204227498123) (lf 129204227498123)) (node (lf 46734412128261) (lf 1071972720797663268) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 828743700665794580) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 927847087293972544) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284441139) (lf 123153758814248) (lf 32439284441139) (lf 32439284441139)) (node (lf 8634004080183119200394) (lf 1071972721737187378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389566549) (lf 747687701318516772) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 113259898847256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957911) (lf 950352988990685192) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 1044923083607834632) (lf 974937) (lf 974937)) (node (lf 3285391) (lf 9002839863767970807850) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 12080627764) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1423205656265392172) (lf 1004407180440879124) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 778319) (lf 855760902262603788) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 107212585287704) (lf 13624500363) (lf 13624500363)) (node (lf 3288702989) (lf 7527136360068471586846) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 765703206855852070) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 7822284277342989189172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960037978252) (lf 122608297836606) (lf 120960037978252) (lf 120960037978252)) (node (lf 1103514964915290292) (lf 6789203550022498926628) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307817394313) (lf 7822230218754297856024) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651826838) (lf 122604674187272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 765686706665242632) (lf 2023647) (lf 2023647)) (node (lf 3227925) (lf 101162317971504) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 138550948364346) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705567) (lf 122607493185586) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 828740400520232974) (lf 942183) (lf 942183))) (node (node (lf 7527046280383705464964) (lf 13423108168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686607) (lf 864791188308672552) (lf 3288686607) (lf 3288686607)) (node (lf 44535120453641) (lf 1004410480452206634) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846282987) (lf 1071950180540858410) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981059645083369476) (lf 810727101253877776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 1008906380545622070) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092016033906830) (lf 127558314983528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 7010528451209908797478) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 9298113859841822457880) (lf 12550627475) (lf 12550627475)) (node (lf 31339638497305) (lf 1004407179904008204) (lf 31339638497305) (lf 31339638497305)) (node (lf 729113) (lf 8560117987306438590472) (lf 729113) (lf 729113)) (node (lf 3178789) (lf 1099009158747635760) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3195253) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339370061861) (lf 116561923440716) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 1004396186398179364) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 1071944682177413140) (lf 1990851) (lf 1990851))) (node (node (lf 711647915559436422) (lf 1032259) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 927847081589604392) (lf 7449403407) (lf 7449403407)) (node (lf 128107668906121) (lf 116011630624816) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407344877774) (lf 882806692772347960) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080579607) (lf 7527136352371890192400) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 8265096218100487585864) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 6272532570977943535624) (lf 1728659) (lf 1728659)) (node (lf 16980549853) (lf 882796791798988838) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014031999119) (lf 11543085096) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565532897432) (lf 950350790370050062) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007643) (lf 666609713886167052) (lf 1007643) (lf 1007643)) (lf 3227955)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1008911880453030032) (lf 123156845821996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8389140539) (lf 1098994317085540366) (lf 8389140539) (lf 8389140539)) (node (lf 8389402717) (lf 765688905688498188) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1134993975837786142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747322053) (lf 116009617195046) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 747687708834709540) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750792) (lf 918844288233209928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031301390908245950482) (lf 7600959372857044434988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162629) (lf 1004407182856798264) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329169461) (lf 8560036937906308562980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560971784) (lf 10201579544) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107859607) (lf 950357387037261832) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 738665108900970504) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 8560172049193664806954) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 116008409726996) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 1098955282677858316) (lf 1827023) (lf 1827023))) (node (node (lf 9887652990688889487364) (lf 548904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234853) (lf 864777998329970718) (lf 7315234853) (lf 7315234853)) (node (lf 13893181639) (lf 1071979318001647654) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 882796797167697958) (lf 1908841) (lf 1908841))) (node (node (lf 3422740499) (lf 100065222246416) (lf 3422740499) (lf 3422740499)) (node (lf 3825639475) (lf 9298059832039456702516) (lf 3825639475) (lf 3825639475)) (node (lf 100948774286038799349235726) (lf 1071979319612260414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1040503) (lf 828752496758816804) (lf 1040503) (lf 1040503))) (node (node (lf 7969714099905612644488) (lf 7822257240352062128152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 1004380791624548364) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023575) (lf 8560054936911655288840) (lf 2023575) (lf 2023575)) (node (lf 3375385) (lf 1044939574134423600) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 113262583201856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341855) (lf 122608298491966) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 7010591488410552565774) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 7449485351) (lf 1008906378532012072) (lf 7449485351) (lf 7449485351)) (node (lf 57729259970569) (lf 116009886122026) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 107762877497392) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 900799095143464976) (lf 117110136283283) (lf 117110136283283)) (node (lf 7852171301) (lf 9298113878533520130106) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 130856044576876) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523833451) (lf 91264834207782) (lf 8523833451) (lf 8523833451))) (node (node (lf 34636696870935) (lf 94568603549726) (lf 34636696870935) (lf 34636696870935)) (node (lf 4362543145) (lf 1044957718492545036) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 855758701360300040) (lf 15101272265) (lf 15101272265)) (node (lf 3309861) (lf 882806687403638840) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 116562057658446) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691389089) (lf 828752496960143396) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394321764486) (lf 138549404860456) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567661928462) (lf 105561572507688) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8560262138234951729288) (lf 14160855088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255348851) (lf 1098979474886524984) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691175943) (lf 7527172381168909221904) (lf 3691175943) (lf 3691175943)) (node (lf 1098977826827436180) (lf 9298167936022699835476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 7231763262812585050120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093884496544365527102) (lf 801734195516145706) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843072142) (lf 12885426216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341803) (lf 116008006582286) (lf 4228341803) (lf 4228341803)) (node (lf 1810635) (lf 747685508469276684) (lf 1810635) (lf 1810635)) (lf 3359031))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 15033172008) (lf 106113677910161) (lf 106113677910161)) (node (lf 138001528610987) (lf 1004403881503293454) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 1044923083876270092) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 950367284521107492) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 801722100888240148) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 954862082686615587) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 112158642372648) (lf 3288670225) (lf 3288670225)) (node (lf 7181279307) (lf 950360688390766642) (lf 7181279307) (lf 7181279307)) (node (lf 16846332147) (lf 1044942876427747396) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 94568200896536) (lf 10671546515) (lf 10671546515)) (node (lf 93694038668630720082395158) (lf 950340894362599432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 738678308946083848) (lf 134704470204565) (lf 134704470204565)) (node (lf 1843393) (lf 1044928579018031146) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 105565196386356) (lf 1351843) (lf 1351843)) (node (lf 8389140533) (lf 950352989795991572) (lf 8389140533) (lf 8389140533)) (node (lf 15101305037) (lf 76971183046668) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 107212047712272) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 7084369466302363254814) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 1004403883113906214) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 855774099891798052) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417976457) (lf 112163273293900) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816485367955) (lf 8265069181109560524844) (lf 102816485367955) (lf 102816485367955)) (node (lf 112713566560397) (lf 1044957721445335096) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461525) (lf 855774093315014692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462601) (lf 927825091356852248) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418983) (lf 74772361379848) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 6272640657369000624136) (lf 1777863) (lf 1777863)) (node (lf 3260685) (lf 9003083058147849257002) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 12214845494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 116009618112550) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 765699907113009166) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611226276) (lf 1135001672419213352) (lf 11611226276) (lf 11611226276)) (node (lf 15503777927) (lf 950357389318963242) (lf 15503777927) (lf 15503777927)) (node (lf 13282128667113555558440) (lf 1098969579281874982) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (node (lf 3557187605) (lf 837769594705231926) (lf 3557187605) (lf 3557187605)) (node (lf 113813078204559) (lf 122608700719172) (lf 113813078204559) (lf 113813078204559)) (node (lf 135805928259766) (lf 8560145024297365651492) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269787) (lf 9298023787849274884120) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 1004393985764278284) (lf 4362543159) (lf 4362543159)) (node (lf 729173) (lf 74772159791112) (lf 729173) (lf 729173)) (node (lf 3522841) (lf 1044942872669356080) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 127558315409512) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 1044913186124136462) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 15033983072) (lf 87420906365067) (lf 87420906365067)) (node (lf 2886000655) (lf 927843783054671912) (lf 2886000655) (lf 2886000655)) (node (lf 99135754527527676485861384) (lf 1099000916034355242) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 134151156957232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810731505810817156) (lf 79173293244432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 918839885556187200) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 720652915320127496) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315707) (lf 7010591501604692099110) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572064459407374) (lf 109961766567966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974297) (lf 1098994316951322636) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 74774039101448) (lf 761931) (lf 761931)) (node (lf 3457321) (lf 882809985938522174) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 100067101294636) (lf 123705863905425) (lf 123705863905425)) (node (lf 1126004372998078634) (lf 78070896263182) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 738667307924226060) (lf 2056395) (lf 2056395))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 16912466044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 1044957720103157796) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6789203541226405904404) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 107214598553654) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 1135023662652096552) (lf 35737416572945) (lf 35737416572945)) (node (lf 15772278987) (lf 1044951123972915250) (lf 15772278987) (lf 15772278987)) (node (lf 16846315699) (lf 127554087125096) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1004392885984198664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 801728703729385480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7010564482205951082538) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 11658900736126495391788) (lf 950357387842568212) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 16980353229) (lf 7231952416195958210572) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 7084387480700872769566) (lf 7315234859) (lf 7315234859)) (node (lf 7822338331541218279556) (lf 1004410480183771174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 90170691780644) (lf 15638257831) (lf 15638257831))) (node (node (lf 87970662170764) (lf 83572547584016) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213598867) (lf 8264961099116549947444) (lf 133603213598867) (lf 133603213598867)) (node (lf 112713499443340) (lf 1098994319904112696) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135041812513980628) (lf 90167201628196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307280490633) (lf 8264916047727113371672) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 1044951121154342920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 747672310303211528) (lf 2023635) (lf 2023635)) (node (lf 3457297) (lf 855785088431358000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691307015) (lf 113262180548666) (lf 3691307015) (lf 3691307015)) (node (lf 69823216705591) (lf 14161281072) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304993) (lf 1071944681774759950) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552835717) (lf 13087752250) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611177100) (lf 954862082686615592) (lf 11611177100) (lf 11611177100)) (node (lf 57729259987013) (lf 950363986388828202) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 93469226434602) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074117) (lf 9664708624) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825639461) (lf 9298059833138968330294) (lf 3825639461) (lf 3825639461)) (node (lf 999912930287337614) (lf 14160855120) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1693418338862694456) (lf 90167201890340) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671579283) (lf 918817895323631640) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 950360685840629772) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 6789203534629336137736) (lf 6510288921) (lf 6510288921)) (node (lf 3473695) (lf 130849266335792) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565935550622) (lf 950350791846445092) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 87970862727188) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 16913031292) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 102263037575208) (lf 7449436175) (lf 7449436175)) (node (lf 128107668906181) (lf 122607894986800) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735119) (lf 1044932980823097394) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 7084387473004291375120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 8265096213702441074752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (node (lf 8389566573) (lf 828753598149492774) (lf 8389566573) (lf 8389566573))) (node (node (lf 88521357582479) (lf 123155906297886) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565532897460) (lf 122606285078542) (lf 105565532897460) (lf 105565532897460)) (node (lf 679963) (lf 639588116121894924) (lf 679963) (lf 679963)) (node (lf 3244337) (lf 1071964470836330564) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 112161729380396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9224227823600260169882) (lf 116008007073806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 747674507178983436) (lf 1810525) (lf 1810525))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 837764100167843978) (lf 918821190502776862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681079912863791333380) (lf 1071979317867429924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8560117993903508357140) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 1008911880586788928) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 63225878470707) (lf 138546921832488) (lf 63225878470707) (lf 63225878470707)) (node (lf 1679437) (lf 1071979318806954034) (lf 1679437) (lf 1679437)) (node (lf 8389566517) (lf 6789149506826970382372) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330573028832560988180) (lf 116558433779736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 1004396184519131144) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 87970057912328) (lf 729111) (lf 729111)) (node (lf 3293443) (lf 855777394937020458) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 102266795671606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 950367283447365652) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 882782500026875916) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315267629) (lf 7600923336363444011038) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 116009617686566) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 91270202916902) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 9664004112) (lf 1543675923) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 8265006135112823734324) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1695823) (lf 1044951124778221630) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 801730898994544676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119309428072601) (lf 7084369463003828371480) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653868811560468630) (lf 1071972718918615048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 7010528434717234380808) (lf 1826967) (lf 1826967)) (node (lf 3277077) (lf 1071957873766367280) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (node (lf 100066766635142) (lf 12483280954) (lf 100066766635142) (lf 100066766635142)) (node (lf 4228309023) (lf 116010826072120) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 855761998687109134) (lf 942187) (lf 942187))) (node (node (lf 918828891648401546) (lf 13423370312) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485355) (lf 918834384642424872) (lf 7449485355) (lf 7449485355)) (node (lf 57729259986953) (lf 116009885892650) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 97867272699952) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645284720644) (lf 819734300642836496) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64325255864357) (lf 1135007170112225334) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 1071984268823871592) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523849851) (lf 801731996492890150) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627467) (lf 954846692342661144) (lf 12550627467) (lf 12550627467)) (node (lf 3825639465) (lf 950367282910494732) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 828737105475076104) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 828760193340211250) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3228021) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 123158993305676) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 116009482977316) (lf 4362592305) (lf 4362592305)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819))) (node (node (lf 7600770206283894702214) (lf 1597566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449600015) (lf 954868679756480552) (lf 7449600015) (lf 7449600015)) (node (lf 1044953874296258756) (lf 14160625712) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958121) (lf 101165807829048) (lf 1958121) (lf 1958121))) (node (node (lf 3691192343) (lf 7600923328666862616592) (lf 3691192343) (lf 3691192343)) (node (lf 828761849185206420) (lf 9298113888429124780108) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1744981) (lf 639585917098639368) (lf 1744981) (lf 1744981)) (node (lf 139105000128732) (lf 1044926379995037734) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8191075032088930599054) (lf 12080021544) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105565532881048) (lf 1004393985898496014) (lf 105565532881048) (lf 105565532881048)) (node (lf 104576584825608356753915930) (lf 666609717912698892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277107)))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 138550008840236) (lf 303139) (lf 303139)) (node (lf 3959857197) (lf 116009215361044) (lf 3959857197) (lf 3959857197)) (node (lf 6241820749) (lf 765688909715030028) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1053944578863022218) (lf 86869874638878) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125907840344261) (lf 122606686961702) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 765702107344224292) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605734408) (lf 927851487487967304) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031319405306755432466) (lf 8265042159511796252716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388872717) (lf 950367285863284792) (lf 44535388872717) (lf 44535388872717)) (node (lf 112434676543674628493180980) (lf 9002758795676143108132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520954929301) (lf 7084261376612771282968) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669479) (lf 950360685572194312) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 6789140484234552836104) (lf 974871) (lf 974871)) (node (lf 3227913) (lf 1044928579018293290) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 113261912113206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592311) (lf 122605479493652) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 6789068429939049660430) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017446539126980612) (lf 1597480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 9298086841542593069086) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 1098994318696153126) (lf 15503794375) (lf 15503794375)) (node (lf 7047274569) (lf 91270203179046) (lf 7047274569) (lf 7047274569))) (node (node (lf 10134659219) (lf 102264245534736) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 9298113875234985246772) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 1098994320306765886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974903) (lf 8560118002699601379364) (lf 974903) (lf 974903))) (node (node (lf 7969822190145161576596) (lf 9297996766251510611992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 950340894631034892) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 765686710691774472) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3408153) (lf 104460852903984) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 116561118134336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 116011631378500) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925349) (lf 828740402130911246) (lf 1925349) (lf 1925349))) (node (node (lf 2080514063) (lf 14228676692) (lf 2080514063) (lf 2080514063)) (node (lf 4228259855) (lf 1135007169977434152) (lf 4228259855) (lf 4228259855)) (node (lf 57729796874249) (lf 122606955888682) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498567338) (lf 10738073648) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 99516071190661) (lf 918813493921382416) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171285) (lf 9298059838636526469184) (lf 7852171285) (lf 7852171285)) (node (lf 44535523123217) (lf 134154579509356) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523833403) (lf 1044926379994775590) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960965571011592206) (lf 98966650126366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543129) (lf 116007872856076) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 8560145008904202862600) (lf 15101272217) (lf 15101272217)) (node (lf 3326245) (lf 882806689282687032) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 123159127523406) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 950360687451242532) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 6789149498030877360148) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394254614662) (lf 138551552344104) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 918844280247222312) (lf 3288703017) (lf 3288703017)) (node (lf 1044953874296258696) (lf 14966161456) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852679219) (lf 1044939577892864062) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 9298077826646756917264) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296204436) (lf 1135023662786642004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 639585919246123016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884494345342271550) (lf 828755793683021866) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140077751713934) (lf 13422362664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3959840811) (lf 122605076348942) (lf 3959840811) (lf 3959840811)) (node (lf 2056413) (lf 765699906978791436) (lf 2056413) (lf 2056413)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p39023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec25a878d0fe60c7c18e83f907f60e046ee847f08d121ce307853090cb1c7c0aa879910f512d68428deb1bce1dbc3418bad1b0641e443288730e3e15dc2bc8de109161a6425a851721314226368869f167b1b9442ac65b10ca223442a486da10a37ac6f3876f0d062eb46c18ac51ba641e4113886d1bca1a4c37b8243048a37a41b186d11ba21b9411286ff02762194433878d0f221fcc3da831f063a0ffc1fd83811b763774161847f1ada0fd4017819102a521b68428deb1bce1dbc6c18ac51ba641e46e38b3d06c6374411286ff027621b46ee83fb08ee0c7c840c42f21261fca436cac51ba611fc436908107f211a41cc908d1b5d420609d90851bd61bfc112876f20f20c7c833c7f30f1a201c2194b3d8d7a41e48418ad109f62cf25d6cac51ba642146f59079044e0dbc84182450d26379427d8de70ede2eb45688b3d8d8a2cf25d6cac51ba60dbc3c2908107ed2b1e24584b4958b2b146b68dc708f242146f59079044e2ea45d68de70d061dbc8338ac7212a122c02690830596426c28b84b520da15dc2ec909d06d2374437f871f10ee1e44404842f07f20fec8468ddd1b5e4224843825b07560ea484fc06d0b7d42762bb8deb0ede2ea46c1858d005e18b421a8a0910121e443da83e102ad426e6e38479210a37ac6f3876f20f242643cac8690f2a202c21a5099a10a37ac6f3876f0d061ba284ad0851bd6379c3b78683158a35b46f08525212a1e5443486e8a12b37842438ac51ada00cc6f38525210a37ac3418dc708f21dbc8338ac720f242546c18227009209141b48dd12132125c265852f101610bc1fd87491bba364c6f286cd09021abc57982691b5d42668428deb1bce1dbc3419097903e1e4443386e890f3121c24d871f104221bc43c50958a4a00cc243876f0d0615e421a849b20be2022833cac520b6419a562c045158a0b0c4365093911a201a848c51701a52b1e83c8dc70d2608f46f2828315961e145684ac59b8e11e48428deb044e090c3498de51bce0a0c3b78ac50f0a2b1a847c06704b51e8e3d1888f0fd942164368dc7044e42141fc908d1b5e422412d801300ce40546bf82e31bd142366e3822705ba0b6c845cde91afe02bc80a50899b8e089c33386b5053e37a405782e31afd421e12b82590026199c14f508590da42141618d6d0d2e41e46e38227210e09141ba837106d6360c6e98dd1005e11e4112813b085a201c404878d0f221fcc3da906f079a054a843cd6d1bce41e4026823b1bc214bc2928a2aa10b21b434b90791b8e089c120824306ea0dc41b5800b1b06374c6e88479044a421421688070f1a41c43f98daf070a41ba842c22707f20a5a436cdbb1b8e410416a886d00ce35fa436cdbb1b8e089c82082d704b61ad46f4479b8f3621b23f0c88d0fc141e619d8dc7044e41e4150823f008a379c15c8d6ca107089c0268699048941e68418deb0676371c113835306920d7c6e98dd11b06012412286611fe60e4c1c89078a107379c19d8dc7044e1a5c122800d004e011402680491ada37846c190830da636ec1a883471ba63744384905d066a100c1c99079a0f23772841cde70d0a149424386970dce219c3c8881f093615dc1a3904f1ba11f8e3c887e290bb196c3cd885ca10306ac6c9507f891a01a42a586b3099141f66dd8dc720820b4c1d08ddca0f719e401282550cf200943a2818f076941e616c8daea0ef006c1488336a0eb089c34b8709048e003419a50738e121cc2838c0090016096c333829aa0df04ec18c47f78f2a1fda836c48b009a1a64258506b8916013434c84b28f73100c80a47998f321ee2833cd6d20ce3782834c88d0fd1419e6f3852f0a4a0b0450b506580260a6a29ac5ab076914be29a85fd0a5d418e28685308f5321143d450618f4a417e43e881ea0bb1c2419b505b844e013434c8242a0b3219c82bc87d0fb1415634380350471215e3c888570cb5414e36c829aa0a318942eb865281fb225c3e440fb81f6004c07e504f8e120dac39a4db787ba0f1c1ef89a29b5b0f2c1f089b69b4f36b46d38db505b236da6d6d04f1b5a0b4c6d4504f85ca0b446e1504d816a18526bdc7090d1e1cba6bad04d1aea36dc16a8d7a9aeb0b7c1698d74a09b370c6bb82eb1b69412e0588614a0931cf43a8904788f6220c4428816a08b221c821c871105141066d78dc705a236ea81fc63b0bba194a81ec01900121a54259503b8c7615bc2eb85bea04709b41308da2a03f18ec81144ef8c7a407a274c4ef09d216fa5e9cbd317aa16fa81cc6db053540de20a90358ed21d9c33c5033a00e07fc280c1d1004913ee28085a709f540c624585870d2a12d236bc6d70daa1852817c5e1038540b6424902b912620d2814c5110aa9409e10889e48b33167c2cc877aa04b18f425e90238a12153a810c63b203f12f42a9501d897a18ec2a7501b8eca1dda80cc5090a55405e6d48dc104e2372280ac6d9053d404e31c85d502ea0f7c0f2819b20231f2444b87bca01f18e40e6875f03c640363bd900b8fa2214444f440f8e8a19e20e2c6dd0c2906ee0e285ab0375103620786130819402636986e4a00f061c0e781fea00b294c20d8a1ca007074c0fc5001862a0e2a7ffc5d5079a1d3a7fec4411fed3fee1f781be9ff318cc2e186190c8d3fde0bd81e08c87173c3214ff5814e02ac30a4ff382860cd27f8c04301a5) (ReplayFast.packedGroup 6 0xc1423d5163913a1fae43887eaa2c318bc3bb48918ade445a1d7c3af1121457e22a900d8c6e40328a2c5d522894576898874ea2b7225c44a9152a2b3455c1bd87250e5a19e28abc16502ba00928aac63f031a074c0ff515388a61dea8a8c5bb0b720ec28a7c62d0eed45362848614a297056c01251498b9a3fe438d90aaa23318cc30e87572231451e3e4889503c217d43bd5145832e21d43a743af912622021d6c3ad0b7a0eba806d00d03c1450e0c291418bb606fa89fc3e5090944f62ff8601082144ee2b687150afd430631f90c0a273078489bd0a708f544d62ed90f2a1a318042fc90d0a267023c8175131a0562202897c08901060092896c3d322571c6c3a7512987d2070c0df803d21411ff644b87fca24f22043a7479d8f3a1ff2892d0cb10fd20de44b88370b4142ce859847aa24717d4861458d8bb6163240dc81d10354486184847aa23f2274416c871105943fe31c845b21fd447638b874ea0031cfc1e09000a23718cc39f875f089e44663bd90cd0c8d445e0b1858ca22b0c841bd51138ae61852888cff50049443e3ab90c2a21b1a4c12051098c7e4422850c63f08c6428402e81fca14318fc23190d32142073c01250ff8eae43fc7fb510b8b6a16f4884c461200543764098819112e21443e4884f21ba0782846c56f2119441e85f817510a607843e9c81d0fa5441631386528fff22143ff51039096440644287c0a1d71d7c87590ffa016430a87ec8131032225c42887c9109e07842f58646a1f70d2444b87fd071542968528894a1ab43543e450f98086059c00d80d8a1ef18cc2b18644a1eb03bc2a750f38ade18ac2c650f18ade1632877c49d0b1143b67728ec905d23ada875c17b21713bce77984791db543a62b78588a1cf214442750e5a022065a871c1752171026e0c584c10b7d026604c8009013543861e2847aa1bf18e406f81e4a1bb165c32350db8642103286cc3210821435e1df838aa15f18dc85750d5912e211a869c63f08c643460c681f8a15f191c42388970f92225485750cf83a2039c0fb50b18b9215b48584803903a200a859c84f10a2206241ad0b31069433642390cb912e2252864c3210761431e31b874108861dea862c8471ff1430e31b874108b61dea860c465031a400a85fc5cf0c8d42f625e84fea177224c44850b98c7210ec0e681e0a16f15b42e1857f216b40b47fc50b391262262858c57f032e1efe41a88930f7d42be0f0859f0ef542b60c281be8fa321443e850ab8e9e42a642788511111429e3e490a5912e204a851c1812005144e2898614a0a318ec82850a183a207e211bc039046d4276315849d0b1542661ef85d50335422e288901ca10b02a4829507d8d721adc2df425d84521ae412e504184520fbc1cf85bf0d7242126f4c6730cce018412d4de78086036243ac8890fd321443e247c7815203423dcc69109d21b32051c7b9014608b43e38ddd07422b3c56287e9053e35fc6dd82ef1bd21ad412c47e980ce095a3e3cdc70f8e0b4c6dd47c78146371c11682e105be422a051cdc7045a028c6ee82d905c20b7c6d78de91afe1ad484740a387f2371c2018dbb01460b5c6f440a390ea374c0138da1069e371c6dd82a304ea42643ea888d0fd2028c3698de68147371c0138da11b760a8c116821f051e028c820907d0f8d036e059861481af035c00580daa0cb1ad436c906504bd0e8e355870d07461d1a849c22d2125426e34a8730a133009c6d0821f046a1a1c6f3509580ca16fa405c86f1015424e0a1836d20b9119e0f88466a11b18942c6508580da096a3ecc7d910fa219c3725079815e0a6a24dc4870a4a126a818c00901e9402611683670e120cd26f5c4bf09fd37960a18d838086059a6b6c5270c292eb6294861497571aac33c4ba78982009243acdc70f7221d41c9822d174e097c35a8de905ae36ec20182e11bb92e9e0338d7f05aa36ec20182df1bb921d63dc839310ea371a567c22d0cce19bc12f801506712b161168ac490eb08b443a8ac58026006c12f8669067121d61168ac504be005403383391afe19bc16a8874958b199c35a829f1bd20b5c6dd47b99b8e08b46d782db20820b7416c8d7f1bd2377405787b890f7087c345835d046921e636886e490ef027c08280bc90eb0a7c6dd486d8bb216fa42fc6870dc90976036825c8fe7012c818478d8fe61e34403842c9087075c0ea80248f8f35fc35a806704bd1e7644b887e8f171e2c003479183aa104237ec6db0c29148e43e88668a3721d4447885e896b121c3448579093504de2ec858c804f009c6e382b71bcd009e8428deb158a12d40068027008a01340248d6d1bc2360c09b876f1bcd055e44687f2826f15e43448dd320f2371c1138bab174e04dc21a843308ee0fe46ee815710ca04ec6e8836307220cc20abc2270df61bfc6e8836307220cd209bc5790d12121c40487910f6a207c43b815502ae126424d871f026e04e42e985230a361bf42fb88430cb3066c3ce87c6896b42146f58de70ede1a0c5d68d83158a374c83c8227175221b425a86570cb21bfc6e88363210609146f086930af200dc6f286e510ce1e4440f84990d8a2b3c3168590896b42146f58de70ede1a0c5d68d83158a374c83c8227096a37441b19083047e37842bc803710f21c7c29288771ada1e441618867201236ea25acbad1b062b146e99079044a)) (q (ReplayFast.packedGroup 6 0x428619083aca10f012c258507781de41c6284854e8f1f1e3c3d2506f897a13da321c3c90c85419601e80410b15415603185bea0671c4c0a5858ea04f01242c7502383120092807c5db219d36b60c690a0912f18cc87e48938c664372447c63f206522362f091e0910b07348d848838e82460a43ec619216d21e622a900e846f1a3411b409b8c7e026a438c22b210d21be33d887889371a1424d48638456419242dc3dd1b592166135902290a3007483b4845844a41ba420c22b20e120fe10f90548c97081481341e38c72078a18fc6330c950c76112831c8637089418d4319844a0c7a147c2250631088e111828e892f121c24b4499890e126211ac21f046908e610f82388a7b18d429e457f8ada15fa2bdc56d0af5192631986488ef718dc3bd41e78c72079a0efc63903bd079631c81e48efb18dc3be47798c6e1de23c0c6370f01150e31a85428a8318d42a0453b8c6a14ea29fc6350a7d08ce10f8232904b2144412478f90fa1e3a3dac87d0f691e7e43e879e900b21f440247d7911e1f5a3d7c8710f5d1f9e43887e68b4322142d047e5910a1f9241ec885110520e644988388bef225c2fb48119022218a411c811104512ee42284ba9063211441847a1908a1e823dbc86f0f6d1e2e446878a8cb7216432d483b90b6196a2fbc83f0bed20e642085f68b4320ec2d04825907a16823c9c8390b4112ee41284ba800f1e4c003478f8f1e001a8ffc73d22bf1d7c0e6915e84a7088412951fd82f6078631c81e0a3f7173c322c6330c8947e600d8336a1df176431590eea37f06040fc477f8c6e1dfa7ffc73f1ffd3ff631c8ffca2ef18b48bb508f8bc246fa25ac037096941e61159078a10b08a4847507584564212827c697209d4176116905ca0730dac83a5029845640e280ac63d205137461159014848f089c1234245844e0912259c48b09651c462b98710829315d40a44241844e0902121c227048508fe113823e84bf08a412f429784560a5a329c63b0ca5096e114825a84b308a412c42578452095a2c8c56f0b21162e2b7858a8b1f15bc2c74515891e1452257c48b095d12c624584b08a9f18f42a744c9891a132214fc22b053d0a661158298853b08ac14e429b84560a6a2a8c63d0aa1153631e854c8aa718f42a945558c7a15526d0c0271b41028e0518dd0866f08b419b4339845a0ce219ac22d06690cc61168330866708b41994ff3845a3fca0fec63f03f907de31f81f6a00718fc80141f98c7e07e20fdc63f03f547de2ee87c2a2ab11948aa50078c7e401a8fac17f037947ce020809083ff18fc0ff51f1897e16fa321c1770b9e18cc0cd91030c8547be28485308cb3196442951eda17e00928f5d1250e9d47a601d8090a3cf05dc1c751778ade1c9c8bb51a982a246a22c4c6c50b11477635586cca34f18f425e85bea20b116488c50cf837e070c0ad912ea17f18fc867484f80e2124427c482988ca06341d8481f8af2340a3e2c6bd09ed1f0e31d91048a47148c40f47c18c6642fc427884b10a2221444487c1234d16262b7807d0baa0f848ee859f0b36066c3e187c510e22144414888909c61d4c24887130b11479607380eb0049478e190913ca34f17541f0807d0d8a469a323c6330c8d478604781bd0b7613fa8efc3cb0e7e1d3a8eec56f0baa0f8436291db0ea21674443888910e2214441487c509c60654248814b0b15476e2ea83e100fa1b140cd88750ea1476610281bea3af189c29551d5840a43028e9c3e706420dda851c63b040a428a8e8c3e702c6450a8e7c63902ea07828d0c55d23414436113910ca39b429423d51cb829643c28e4c14b037d471e3b187610cf145d68ba8ff8a38b18043098776904f221441351c3a20606528e0c0e52025469e8d3819aa37f0604100808f037946f621f847a964b155c59251bb8ea221fc44ac8970c6e22543bd47f590fa1fd28dcd0a90ea146de3af8637089e1d043bd50afa15e46d62cb8595201946ce0e78500a2b718dc3af873d0ea2456c43f51b18b9a1d7c22a90aea1eb18fc25e90f4a35f0f2c8d6c73f0ea1445e2ed9116a2a71d7c31b9152a357032c012457d8ada15f28d4c71b216144e631c91388f9318e423d8813102e225c44287c9110607848d3c59f0ea1469637584eea3470f7423d51a1897213928cfc82b0f55463e1138378a2d70de48c7837aa28f112439e83dd0c7205d42ea916b228d1e5e00388450f2d441e31c9106a22f1cac88b50538456414a8cec175032d466e1308ed88b1b15bc316858ca32f213c4288819232d46660478130a32f0f748b9519580ee066a8c9c32106f13fde31c845b1fed46462b6814b0afd463e0248242a31b06ec0de818507dd462e2f0808f026604c405280d9008e010c8c4c4f9103b16ec0de47b1903a1ec2415c8971055461e3b290d8a30b00ec068419d88ca43620cac19d0b2e06528c1c45922cd46063fe8812a2ff165c2ca838ea1df15bc877509d8ade42728bec6c50ba201ec25c855f09c945ee02380d0a2f309946e0517789461622255c4ab009d04de2b7862d0e5604da8bac84f10a220648b9c305088e11ea8b8cdc31eb60994793516f8ffa211a88bc56f0c5a445a8b6c1810c7e08040fb81c3037e039c8b650179ebe0a1c80b516d82b244ba8b2c3dd22c945ae44b881310fe1ef423d8751050a066a8b4c81b08f5459e125838ea2cb) (q (ReplayFast.packedGroup 6 0x43c487481432717012c0b353898eae44963a791250ef14e1e83e825ea70b401c9c181ff111e1844262854ea70716ec0c5854f27031444012537f8e8e1aac27f537d8bb242729bdc6bd0ea14de602180470b15487637784b90a0a48743c051e5a6ce4794280d36703fa07ec0c58500a6ef029407c53758b9e191a199c66106654dce3af9336a6e33b5c1ff8ec8a6df183c295536d83a607ea9b5c4c501da153a999c66f0e6939c639e93329cd739c41a38e6a9ce339c41ad8ea2a62746dc4019312a6d31d0488c5367839e061c0fc471d8e3a21f2901c1cf24054d960c39108a6c71b1c04087a110c14d86054935f8076034a9aec55926b7141429f53598e264512800d001269a4a529abc4cf0af543ee87d87bca6ab1c3c19a52178316485a4e5c5c70ba2272a9a9c73f0e7a291a9a8ce110ea14d3e38a915da2ba15ea800c17b20014d363e888009cd70d147355001889a4002872c17b21ca47f29a5c73f262d4d2682b87a4a68f1cfc39e8b569c1b383415882a905763872706ce0d1c1e0ab47904e0d854a0ad470653458cd21cd29a1c04926831a5c1234aa5a67e11742298aa4a67f115c22584591561274e2e689d2a67b012c563533b8efe44943a853398bd2191a4e9c5c70baa274a98fc6ad0d5616fa98ed31d263d4cde9858644a63b0d2498e53358c7e11c2999c61925114cc60bb8196a63f4c7c778532fa206191a996c73d262d4cae38d861f25114ca6249857c92d31c6c4b453278e2e47ae3ab91eb0ef542a63a790a90c8926ee39e873f13752d5639e873f16a94c963868ff2a6471044814840ca643002c14d531f868a3aca98ec35d1d454c6e2f585e920194c6614986789007200c45053178b8e1c543109288a62b05dc8a25313889e4002988cfff224a46da987cded1ae6043c72452f7a5ee13da986c79b0dcd478e22f91e2a1bf05ec86f530b912a211a984c3e1032b01dc0ca41718c5e14aa0b5c171001a05aa983c7150e9d4c1606f8878a60701140685301815e009297fc45322314bf62319256935b284c3c38a130f0a26b28cac3e123294bee8918846a5f31ff43de52f780822b1a97ac48f0c2926b64d68a1b143a287c51087571ff2211c42590cb107a1c54979c73d24554bc637586f8a51b1c5c94652ef8d2e1cba8d8d1b125db42a47fc52eb8c321912974c1750eae1cf492751058e824412973c0fd25294b96354868f0cf1437e22b90dea5c73fe422681cd108e03f48fe52e18c2a104c96fc6dd016a0a6a864c5ab0b52117c86452dd88a2078a7fbc8010ffe1f4444d8ff6a30f074c8c352db808a091a96cc73d0e9d4b5e8548ffea527418424b4b2981c24a4c29f49af8012097a4d6c9af135a173c59449af8b92170c4d752d580ee190a411c8230fbd4b4e0e880f103ed4b46415853ca59f13242df520982f64822966c57b226344c43a552bb87724aea708c82511110d5e71883571c214b2e06f81e2a59319a439852c791124b168738646a5871c1c39852c1814a034295fc3c10e9d4af641e874ea57701c40e152b9897a153295bd0bf201d4ad602384aea56716f40df52b18c2214c2957c047255b1a5425952ab897242da90cc6190b86158c2499218a55303b401252a780ce097a952c6c5235d4a8e071853ca4f749ec3bb52a1865a1c4294fc5a70b760702909c74124254a7634c8ac6a5373c2c75f82671d554a66416884ca52f06040e15295889a07348fe52938be6077a948c4910af94a3e248871321d14a361ec874ea517183c3bb5289a2ba15fa943c0470961495692a889ca50b14ec88f8778a507029406a5281a05615fa93fc62102a21c742bf527d9016001a93dc60f0a6548260e69208a4f3024c93bc01502cd49d63ab9224a4e7471c30a51918e264642938c3d9032e49be2cf874ea4db010401d852ea4d714ac02384b2a2f714ac052917aa4d3010c06847bf8f7e0652933c50b0cf1498641590cb24c14996285852aa4c71d0c1928710a4c314ec92fc5f10ef149762fa877aa24703f48658ff7a2463fda92dc67924b3143c378854ca4af074c1909155082210343b49078a4ab20b429f52538e7a1d5c2d088251136222491552518eae1cf43bc524f81be11740f2900b0ef5493686191251ffd1e4e2b684ff09f612dc2488793205615ea925c1d303fd492600d8166a48f19a4397520d83124832922c0af20a5490e91a88751ffd489622d9225218549063af923f8e7a1dea8e5c713239548f636b85490a2946b61e691aca47712f42a752398926488291bc50d0a5948d60bb83cd033548ce39e9118a46312e429e522f808212ba916c50b0c29408e05280d8831f063c811522b8ef21d2c914c6eb244f1af437c5225913e488e3e881e4a443186438a8ff9205b40b42bd521fa19a191a90ed11f0a75486e2a0911f0ef948662be902b1092191290bc1870049485639e92138eae1dea908c1fd241f07dc0e98468a41b0c8c0a4520b8d2a12c26d0c0a3067e3682893d1310af51ce6284854c8e671ce43308732a163172438a86210afe42c4815859f224d48263af844d2019134639f85c90ada1c543108fff10fe220441b902b09a215ea903c5050a7948162f9853ca407061c0a4483b897620ea900c4d7106d47862ec90f08f171e2c3d951b18e2a3ffa8c1c04d0d32091a87ec0fd21bb211c18f50cf8baa0c7a85bc5050a75) (ReplayFast.packedGroup 6 0x17e45ed853115c9256631e863b0c7e085c10c81b3011e2f445ed8bcd08f22be457a855d15e1020604082ca92af070410b4081989a181c302863b0102255c4ac895f15ae105467583ff15d5257e31f863b153618f4584812712c603845ff80a512bd25664ab8cff0102313431e86050c7e17e4583895906d62b5c3bb8d05024e1dbc54e896501c22c2a4acc63d0c0e181420a8ceb07fe30a45738959019a33e4572c55915c92b5e5cd8cff0c0a16dc2fc85a506d20dac1b18c2d0eee341467781c10ede2b5a583c957189a18f431f8bff15b7048c07d4ad98c920c7c2f38b0695af064c4d44957989a18f46648adb16262b5c56c8cd512ae1cf443c927512b203340918ae51822156457352758c0e1814a034ce781f6304266acad9262a2b5a583c5930a792b6631e8b0d12ce03340918cd5160d2b5e31e863f15322544066812319aa2a5a4abc63d12ae2b64066812315ae33562ac8c10962718ec5034adb9992020466a8adb16261cf443c4b13839a18f431d8b15161a1584589884701fa0ff40f14b138c762c54588c5cd063d2ba62e192ea95b718f430386050c7617e42d28adb162a2c345778561082a104c190836906d610dc57090f102f6339c5884adb8c0e181431d85f915b62bac20a832106d62b743bb817b24ea2c4a56dc2d30c7a181c3028adb0b3e1d040f280fd108e2ba45738ad9280f0c8420a4ae98b2a158418f4adb8c7a2b6c573856115d22bb4985c61d0eae4c2c3244ae98c7a2b9c2b086050bf21ddc3958ae90b9a186474a85f5266d2b6e31e86070c0a17e42d2841506420da41b5877721e22b6c5858adf161e15840bd8ce78b864bac66cd0d503c92b6e3ab91190b2e170c9128ada99ab18fc4ed4cc985aa0202614c63d0c7e2a4c0708ae68f3f1ad437a4081989a18f431d863f280a02043cf8b9719922fec0848cd5043230a40668ccd19b211e457c8af50ab22bca66accdf0c0a16dc2fc85a507d608340e0837519ce1ddc3b789649993337c31e86050b6a18ec2db863f0bf2169409180a501ee019c10c8c9b07d633340e0837506d2339c3bb8cc907661dbc1c28ade8f3f18f431f81270f3e031c66a895f17f5335631e863f19aa2544072896099ab043466c479f824e0d545fd8cd9021a1e7a614ccdf0c0e181431f85f906c60dc41f3841519ce1ddc235876f19a211dc57d4081a80e0204614495f80ba03da3cfc63d0c76258c4b0855912bd0206150863b0c7e085c10a84730202049c0668123172e33645fd805300560c443f7879f0102132c26d906d19a9501e66f863d0c0a18ec31f85f906ea08546738777019a1dbc66c8b13161615645825405998a500e1618bcc9fdb1dbc5044c4d97860b0c6268c5105ae31ac62882d505a22fbc6248fc38d6a42127d3c03104653e6631e863f1f31338e31e863f05a60b7c6718c1b1f3302bc03380fe87130e246938cef04f232021c4c38919f609f463c438984ea0a0c64742ed87123f0c7c582ed1fa90e261c48fed05ae3e621c4c2d305c23e9a1c3c3890b3e0e1aa00c27904fe37029ffc3790b0e0dda87ec06d00ce153a7ebd0590dcd3a3e7eb8e8f06b63cd27ebc347068a39e279bc5df041e1f0a74ac0e10ac243f40f14e918dde1df273dc4b90aba14f21a5c70906690cfe19f8e951e7a0d2c7eb4355807604849d2433f867e3a441aa8f36867f0cfc1a08e7aa7fb1bcc261854ca7f718ac28493f9894e14aa939c62f24e54fde2798691008212ca9fac5cb0aba1912056c141015a00929f9c2e305ea3d729f8c5cb272d42262e5831e8cf719ec84452618b9612e42ae86ef063e498442353ef8b26167432290d503c14fb60c68463040e07f29f5d2990a754fa644e889f105a439c29d85930c894f9e2ed808902c206f29f2c299053e02a416753e380821a4427984b0a7c30b0c02280d8a7bf092c22c8f66a24b1cf489253dd8d8a27d27c7cf8f1e7e3c741378da29f1f3e3c131827b1b613e3e6ea82651ed93d5e316862f158d3d4e1158229045a3d5c7c78f5305b23df29edc1ad02cd4ee6007801d01a1366e9dc827904da0a146cd53b9a77209fc1338da8a7734ee46ce5031a062034a9ecc69706e21cd29ebcd951d82099475653d586fe050c19c53d381f601ba9e8c00b003605a29e7c009002a05a29e6c615279707ac05680f4a793007c00880d8a78f06a40484f49a78e0ac415b8f48a78f3c9c15e8fbea78b099c1368f26a7871ec442953c18d2e09029dfc93d017628f29dec045047d4eee36c8298a77309cc78a53b784963aea7b2c26113e93d5e7b282d305ca3d5a7b2cfab05a23d929dacff526f203429d9c04302dd4a9e35a92a6a7631aac3a353af8b9a191a9d6c53f0bce19129d5c61b0c8943de30d90f6a75303cc0788024a74f011c9d2c0a501a54e8e38990eea74302a4069539f8b9e15a403c831f220648d29cec4890d4212ec430c8610d8d4e6e024859095431cfc5505399809201342c551b9a372191298dc8110d8d4c560bd873f0b9a116c98d92fba5f6191a3c5c02b239e07942f781cb0392014c2d0815509121e2a8e5c83d2202472a84ec5d921de4274389814b26290e36110822507194e5e30e8644a72b17540cb51cb8baa3ffc8e58196a71f175c312938d0e123fcc9c753158e7e4c529c9c5d70c4a4e2e874938b21e14e460e98214a71f1cc434a858aa71b)))) (q (q (ReplayFast.packedGroup 6 0x16941b4836b21e12f8631e8a0290f721ec0008bdd81720b3a5edc47708ea33ba5eac63f080611b2581cbd50fb71f6c1708b028fb71f6c6794bd5983634f416f8d00978f2c3462e4b81a7d21df25a9c61d11092c5e16d8caa96274d2405e4b0d8c7618fc10c4b0b8c7e11ba584c7770f112bd6628847918b12b9e31d85b70c7e169410b82190106070254ac6070c0a16d42db863f08220ecc237487b8c0a17e443d8a94957b096c00c8678952f18142fc8a958eee2b9243dc9fd10f60fe400082a10676181c30285b50b6e18fc1b8836b06ea1054208846f07020ecc7cc8ad712ce18ec31f8a9519d631446168bff02760a3c10c802f013e1fe408087a901792a5623c82e3180d259e68084791a59258e12a83b290f727f42da85b70c7e27ec43d808113b6258c1b783690761258e31d85a5140e282c442861d0c3618645048a01140a1cac879495d8c32221243dc9fb0c7e276c50590eb13f11fb622d844f155d1f8623683b08fb70b8c16e8c0b1f3232aa3ebc65f053d1f56228845315791e86030868b8d6a096a040c63f08d900b631f8447088a10e455840038c7a18fc66882d505a2302c3d08caa800302041678001000600b40848a94805b0a84000800306762a5c01682330fae1fb404082c70d160c4423987db0db218f437a869d0cd625640548dd115ae0cec150802d04661f7c40887d50fc201c430285b30c7617e42d284ff0f121ddc43d8d3b1a7234d434384df0d8d21ee054822b0c7a181c2da863b0b6e18fc237840307020ecc1f38373241a21ec4b1896712c2257456dc73d24c121ee31d863f0192009410b805104a631223edc63f088e111454f468b85420004345800306762a5c01682330fae1fb4188863b0c7e11cc23b847918d634f46968b0108dd000e0408003058d01fe31e863f00fd08d608080fa80071a2c0008a9701020a8419d82cf015208d43ea87db0fbe1f5c3f0815710161e6c40887ed00062ee43818c1b05b60b7c65e8d3d10f60b7c69e863d0c7e0c4406f80e3156e1204635487b8c7e11cc23c846f073234b2001c0a90c7a18fc56b800317260b6c5c280fb02462e2a001cdd107f21b6431e86f50d3a2b5c4ac833b0e06000c5fb8cb905be1a1c6558403194621ec422831b184a195c37f86e71982145c3f98caf0a3a32c243dc63f070211bc239842c80070fe419d82db05b230646058c150d0e100c3638c03099621ec1298003051d21ee31f8381070a11bc603847307d60c443f7c10101311c0e31e863f0e03017407f468b80022a5c150833b0e021a2c3f78ae715b508d610f8237046608d443d80350d021c0a56dc0a906760b7417182e115b62bd45c28c1900761a1c3688311046a04043ef879b21221b9a57ac63d0c7e03ec7cc812117252b9e19d868b05420b7417182e115b62a541884adb8c7e11cc56d8bf7181611e42378399180d2b6e31e863f01f6048c7cc8c48952b18f431f8101022a339a3f7c0010e0218f431f82d705ba0b8c64d8bfb0f43019c05280fe8d17087c15087ef20ae08dc1198235005a00d4340868b0e071a1c5738d548e03000404082c505ba0b8c5e38f99177904f631f8af508dd00060408001058d01fe09080fa80032b6c5e68a9705420cec67f8687046a1f743d087d502ae33cc09e8001160e01fa32ac061004901fe31f8a9480030cec31d863f08e611bc236838107f2100c675828f0002000c6288219042e0404093819100fe2e6a09ec33b19fe1a1c11a87d502ae1f84679863d0c7e2c24239846f08da0e041fc840319d60c6c14786550e021c0c001813d0392094c64f8f9917fe40340728b0c96130cec67f8687046a1f6c4058cf30c7e2c2c1fc8b0896170cec2164b0988da2c1e2408c5095f31c0c09e81c920192b6e3038605086e2be42088321179a18fc56d845908ae2a7a56dc63f152218f431f845d16a603945ff8adb18a12be657c8bcd015237446808b0385e6327c7cc82f717fd2be604082c695cf2ed461f8d611a8e161c9fb4a9781022a5c57c8ae696030f9c10b4af998ea31e437b8af895ff0f9c0e14af985ae325a57ad27508d92b9e0408a9718ea2f1431e863f15ce2bfc57a80fb15f12bd61f585b70b4a08340e18c7902422bd257fcc750c7618fc622821902462be663c8af585aa2fca552c63f15492b9e647863d0b6618ec31f85a5188a08540668127191613fc5c784df16062c042ac8afe952f02045e28c79152e3e645f98ad705c6325a56bc63d0f3d2a5e31e863f152e2fcc07d812318892a5e63882db18f11e7e36c879e92b318f436c86a90de9020604082c3280625641fc8a9715ad2b7e1f283b495af18f4586863f153e03945de80af1f3237445e382dd17c92a5e04082c312b22b5c1fc8c4d0b6616d42db863f0b4a2a5c22a8bd3090211b254bc63d0c7e2a6430185f9152d2b5e1fc863f0c762a6c31e8b09162a1bbc0728be5177a257e0578dd092b302041618c4d0c7a16cc31d863f0b4a256458a8b0915362bac14986ef01ca2f945de86f501f61aa40928bdd170213fc5ed84df1605256604082c3189a25644af4a9797b614c42ac8a9692b318143038ad7082218ec2db863f0bf2169456f845f15ca1ddc1b8837512b2255a572c63b0f112b7e31f848108dd2b5e5f086050c7e17e41b5840306422fa43bb8bd50ede2c5c54e845b15bd257e31e8ae70c06) (q (ReplayFast.packedGroup 6 0x9a41308c80827b1bfc09d831c826b1abc014c06104bd000e99f8aa5005a2d32000c0010c7e00a4001813505a6096412b82550d5e018409e8cb885a711f409a8363000600a4000863f027a181c302841105a632ac13682dd05a234e469e895919a10b4e31f82d9267e2a9465183fb168d04d60018029000204d464582e105b20b4c12a8ca7197a326c14189591969095617082f519c504d60008029000618fc2378135000618fc237800115be00a209ec47f08dd000e014800100060f9409e8135970a0b8c16a813515ae1ad4666825b050201845cb41359a5a04d41408b92827b0004014800307ca2b7c38141359ab20a0c696400380520004182800307ce21ea001c7d9070211f411e823b044e00a4001800105420cec31f8ae708da04f45ea83f905220a4c56b842f10121fd409a8255157a1bec175831b0e462db468b413584b619ac3578025026a0a3c68482831a212b9e2da85b718520ec457283251a3a0a0c1408d39174a37a461f487b8fb211f4303860506c60e642088c7517691f663ec886f8b6a16dc1da83b317aa04f23ecc47d0c0a18ec2fc8371161111f6014800110f61f6423e8261162d11f60008029184a11f41f383e50fb22c0c31d863f1892086c09382ce88fb000401487d910f618fc4378261197a11f42378ae688fb00a400087d910de098443d8cbd08fa2b9e1708caa90df000401487d910f62c5a23ec47d18491f663ec825904ae1abc030886f191e0a145c7486f84f209dc60c47d9984a0f941cc8c2915ca321413c8277189900a60148c15027a30b42db85b50fb22f541d98ad7045618fc236829305220fe400182a10676325c11d823d19d6340467f886f04b62af4175837515ce3142437c3810cd61abc12a802519f604d4437828f0fea219a64bc7d9184a0002626cd3912a22e92616c0290c7e11bc60ac7d90052000c00086070c0a17e46128cef19e611d4572841106d61ddc53147d98052000c00082a10676181431d85f90f121ddc67f837106e621ec63c8c2d1a021a1c41f86d10fb12ed65728c5c96db18f45b986ef16d92b9631f802d0faa32ba17ac6b504b100a617a80288f2b0dc463c42f589063142014c47300060a8419d8bb51a0200a467d8cff0f2a21ba014cbb51a0200046128ae517fe0bd4239800305420cec357825b00c22e6c1779405013e00a40818bf7886a02f45dcc7a910192ed667782f500021ad412d806117360a1c37b8cfa976305649064b9392a22ee217acae500022ffc6778c9f04e233ec17a82e71a0225646624ae5800218f431f80dd01f633bc5c28c9f04de305256fc481189209a462c47038b6a16dc56f42df80ce095a001c2df00022b945c28c9700062fdc1348c0708fe0b646054003992e000416f8ae5170a000c3818bb108fe32e416c8b93050a32d2175c6050b6a18fc9318711065211c2001c7030c7e18f407d8c9700020b7c5728b8500061bdc1758cb1189a1dbc1358bb485d70004581863f0c7a03ec2da85b706d60ecc66082c30266120417582d905c232f2660c63f0c7a03ec3038605059610540919335090932c669882691981000e00082df15ca2e1464b8b0306e211fc2418c4d02660b0c16c8002992f000416f8ae5170a327c64b8b9b04ca09bc63c8cef06e234143b78cfe992f0b7c5ff870380fe25843814b858c7a18fc5c28bff01f6019c84282570d5e0f9467d8cef050e30565cd812518a12e1664b8cb1182a1abc12c825b07ca01846038281170932c61418285180e2e141f28a90992f18f431f80fb00ce421412b86af07ca2ec40928c67050631625d8ccb1192e2ec265ccba5050a34e2658c2850502349a657c02d0c7e2abc5adc45d16b52c1e5818c9f1736099463c4b03960609841358b8e96072e4c13b8c7085e31b4437342df960e0bc416f42eb8b6a16dc1b8836b0762322a16fc2eb05be0b5466842eb99e60bac66242f1960e03745818ad705e232ac16f8c9e85e30bc416d8cf2992f0a0c1428ba0991733cc68e826905020a0c60c8caa98eb18ec31f82169853181c30290d8960f2c1c572c76d15c92c1e23f8b0709023162583c001160e0a0c1408269090230a46244c4d99721dbc6604c3f8d5e2af2614cb8b12a2319a612c389187e30a4677826304f6309261fc38918f23204134828118e225445c74c2984c209d413b8ca712a22e82612c389193e25445cd4c1b80c2096a23ec47d18a23114130827904ee312460cc25904ae1abc0308bb09523018412b495180c21abc12d487b858e256456b87db8fb621ec6388279196921ee1368261191d1f6e63c8cfb04ce327a000c00110f61f6c60c89511522120405c812e9523000405c87db10f6120460c895112c21c0c0994961815e0b2a4a8c63d0c7e03ec4a8896101ca2a4260cc63d0c7e040460d80fb15212c5e63882dd192d2bbe0828310952312045f747db8c0a181c3ed841106422a441fc887b08e60004150833b0bf210b440490571f4e32141b58d3b0eee3fb46a04a93a62a276a548c63f152218fc5494a9995222a4e54f845715c12a4622e845915211f6e60c8a930c7a18fc3ed8c0b15de2a6454f86ef1a7a33cc56b8b1695df03945f047db815e37443ed8d3c95272a4c22e845115dd2a4e31f8a9f08a62a4a60dc63d0c7e038c06f8a9898330004601c0b905952fee1c289f897d31d049044be58bf2) (ReplayFast.packedGroup 6 0x329a675c17b24491fb622187ec99cf00f49e34ce384fa500266fc5c3244133562ea91ac8977175491a4489891212ea668c757218d333605493e0939717544e54cc9815e0a5a662c3e5219117262329186846f172493f421f843e08da24dc033093532be0c08cae9617175c5854cc186ea4d0a65ec5d922ed32e63af843d247d32d63ab8449215d32c62a98551098a4e02657c203221121b62b7886c8a77157425c853a99571854653c0b124792a5e54b837e9947074c31f87650c5e1852649c1d303ed323e1008181038642fc8974c818a0a39ea63ccef308ea11dc76c4c759f420a947e64c7187d61212635c89921761dc2633c48b091e475a626c437090930d62eb862521d1302e24586750cc6176c2c590e902c61cc25ffc76b0c292fce0d085be97431d5c30e85cd0e7a4cda42ccd9b1742216478e82771b612f8622a8bdb8ef62f4e2cf81e0979b101430a4921a7ca0b1a48fc7650c29247648e85590ac6247a48ec9210aba24725e3c48b091e05c25e1c48b091a2ef60478bb58bc213e25d0cd9b1b923cb41328f5e97270f7c9ca4b6d81d22cae288854e961718942c54af78c7618fc10a4a958bd217d4883400180022a54559c96713e92a966288bef05c631aa54bc3770e121cba54aca9510be2a942418c4516da314254ac85f184a0f942418ab292cf259c1588a9692cf2a5463c485f8002000c509885f12ce31e454bc2bd19fd259e00080031426217c4b38a95856e324a4b3c00100060ac45094957990a0ac4679485f92ae0004001885f1425255e000800314262c2c1218045009200fc4ab8c51056a2f0a2dacaf70e2a2bea1c4c3690821020614b829900162d0a016c0df01c62afa001c08115ea11cc58680010006049c0408b2b024616d401689670a7211cc5f08aa510de0e22016c081172600b4001847300022a5437b840307122a5c4fa836b1742320423c8c78974b08b4115841497430aa415e8cde971f1b7c33c4b6d84ee2e2a040c081005a11cc3ca836716d92ace5598c5096db11cc54b47958c0e181431f8c9f082102060018473000218ec040803b008a2c1c4fa87950f112d1e23d90a50efd2c0e18089f481030204239885f8c761e245a387958f2a0adc1588c92810300044fa802d07f2000c239833b0c0e1814301863b0bf21e243b68b470fb610cc3bb880f06ce1cac3cd841510be02a458193f701012d1e1b88b4690bf1f6c63c86f71a0233fc368885e805b11cc31f846d00592d1e30285f90eed2cae67c84791a450e261c4804504862c2e34b8a9690f721ec5858c8f04c632d2585c27104fa31c243dcca71a4e099c640402d97262c2c0018473000200b45a38c5d18ea06cc0d58ba5186a21ec5b68c8490f7000430285f90b4a416c1b890e91a6635042bc877710f62caa5a3cd3b055e0af46688c8501520a740228b438cbe090a3cac6050bf233fc3bb82bd0f292c2e00089f5083627ea580c0a9052d21be3498703808a090a235c1270431086e2398bc6810314ac06c400388d6000c2da8b0110de086c001847301022f6c63340818c0e181431f8bc50e0602044ab4b0180062c2a437c00315e9086e0018af50436000c23584730b6a1c0c4ab8b8f0c0e181431f8b0101030da404084151f3221bc2374b018e0600045d045b5980e11e45ff421b97b6000e2358b43176a000c6058bf3177a2fbc10d85b5000218fc5a345b585662ffa10dc4730c7618fc580400388e600045a18bb50006086c614802c843716cc2da85b70b4a086a5b6c27719e5000e5da8b430c0e181400184131f32000431f8bd308ee2f345b68b4697a716cc2da85b70b4a2f4c6428cab19e62db47b24003976a2d0c23980010b6616d42db85a50006086e62e8bd3190a086c15d8ba519e609dc4fa4bb5968611cc00086070c0a0d8c2088c4d08e62d0c302860706c6104431d863f07ce085c5da4b4388e618fc23784730c7618fc1f382171786314415a8b42993f0e642374c9b8d5e096264bc6ff0631086e31d863f0366049410d4c8b88de10425e2cb6d179a0ac45e24b1384f20acc4fa446b88d62c4c23980dd0c7618fc10c8217036604b2626c5b30b6a16dc2d2800317a63134633c2b519e5313631f8a1113ba28845f48a0e987f004c14d4c2d8d1e1b325e8c1cd239d2b5e3498c1488d72c4c5c980dd08d5255e31d85b70c7e16944ab446b961611cc2358ad696172f4423c8bcc88d72c340008b0b185a16d42db863f152e0dac1d9846b152a1be2585cb0d00022c2c1d08c2d0df218fc54a846c985b1a4c60cc12d182b00fc1214ad796da000461289f4952b1814303841515ae2a525d0caa513e92db615d8b6c972f0c842374b9397b62e3e67984791a392e162908a1696db0b046494b4793ba11045074b43800218fc1f389f5130e27748a38a20962f15e45434b1381ba04bc5e18b13056a3142589cbc300023144082893895cf2904528844f15112b7e0178876956731141308279189204d46334aa5954a2acc63c827b17352ace1408275171d2a966778c8104ee2e824acc935127a253c98a894a88fb11f46778c9f04e233ea43dcd410ede34ea3eccb1304711c0e0928b0c8df70da41d9447d88fa329c1368d2688fb09a41418cb4863b1abc12f42eb9572124c55940038c7e000a169c4551685095612a8cef18f2098c64f425584aa31c413a8ca684ab))) (q (ReplayFast.packedGroup 6 0x171c39e844926563c141a383911de1533e1f88efc93630f1c1e983df136153361ee830f08f55226220817b2911532e1f79132a40f156490354c98c821e22169c45b05a5531e24994c2a98b1124a5d549b8a0a526aa61c5c70c3e15eaa60c18328a152fe6908ced021a3012a5ec41b13e952ee39e88950b2e411a8f8c74523e12b761ee83c715b9035616180d4a973037c22e9208a96f41940e054b58e2a2182597c185165d52ce39487230cf152c62e8861f092615ec3a484e0a59b171c96654af8e7a11543af946f247e226c41e94ad86a61d2a02cc73d2196482402c877ea957402c91f52bd8e7a32e48af889b0b2e4af2a54c4490612037c23d92091025411e823874ea94f038428284492942227444f882d0fa2526c2ce81e48a2b1b7428a54a5a06a1852a51c309078e05ec89b54a188924852a4fc3092399527638a8c6aa937156c29e5499872a16fa846c5d72119525e2ee84bd09f1525611e82c6974f12345d3549389ae1682a48c3d9079a2cb2708c7ab0239213e2b685d5109e1d3c25b8e10a23b1cf488e52f78bae4de4a2b528f897a177497b9242909f17543a78881111240ac3f4857b109e066a3a9c83d104e1d4c94784e0a91f205c23d48758ea621d484c546787be175439e844928cd016606e86eb2041001e02c81c90396001c3db8152a91b1cfc1e3874e972f10545cb8412a917117490a548983ca4bae1c782db08f5222e224873d10fe222c07e90cb10361dfc91f847b05c64baa3c5c3df02ea175431c873d08921d5c3bd92211136227c43f87bd0fa21d3c84c81970e2a1e2a910c0fd21964882a43c7270eed521639f85d51026205c3fe883d22020e2c7ff834d032d520e262806ea9030114a0e52c98cba4b22a3fc35b1e8951f633186750e61475e33586750e8e475a5ffc6750ce2123c5ff547b8cd6096aa3cc5c7251151de052947580ba03d2a39c3b5075a1d0c19b5471811e04ca94ec04d253951be39e875f08aa46eaa36c36f28d7012412254699fee116c1c554678e9e21fc07e90cb24ba473aa32c0dd09dd4f569ea8378a8c7029407a54618cbe19843b5545f82860cdaa2ec7050e6219743a3545b8e1a1d1aa2cc25704b201ac83e54578bae42349058b0aa8ab096c03583b0a8a702d414f5451898221b2a27c22704560b12a26c22d065641eaa25d0cb247d512639e9304a88f0d1c7d4544588060b1aa21c143082144ee2e3913aa88316a42d583b0a87f0f348a2543d8e0e1daaa1dc175228950e632f866f0e6150de02e809098d71d5c6354ae18e7e1cf457054358cbe19bc39754338dde3412a18c695008e2b1a635cc6b242916962d28614a85f1c24a01542d8b8e17445ba542ba19244baa14c5050ab21bbc9f4877ea6b71bbc071935a90771c6441d54278ab24eaaa12c3c1264d439622d90e4a84703b409840d581520352954c0e925514d2639e845d269150861488412a83f1174993541d8d2e0912993c73d264d506e1e6873f107a1ffc7ff838b0e260c4c1bd54198e7a49faa0bc63d097a21b2699c3d91a652186362861f0926351a244c48910c142ae38b90aaa82b0f5c3a754138b9a186c38d902ca1571cf485554058e8619dca02541188a64cdaa07c23b059d14d62d485349f273e4c7d1540d88aa4902a05c75f0ace4cda938c5cd0c8e212c41e910124e150263ab9336a80f12f45b652bf897a4242779c73f257d146685d902b0c46171c38a857b0a323bca816c563092640b43225405897a469c5b6818ea8071a5c39851a987b246a228cc5190ee150069618731065a10428a9d0cb22a54f862b19336a667197c99953c78e3615fa9c4c75127031af427f5349952a1dea9a1c61b26e94cfe34b8776a65311549b95103a33a440c9ba52eb8bea078a959d065037949fe0ba915ea39b111c8e69214a35334cc2cf91a8a4eb002400580f4a487177485e513781be111489b81e4a093112444a8597209148f623d9181071548d60ba873d246a489607e90cb244943960bb819721ca1ef42fa90cb218546a630f91a8a4731d14261903aa46b0f7c2ea887f0f7a1d3c1af8b92912b1cf4224847b2272204c2fa8894a44b1124910d23f0bea473a808c43d239a32e25e8c43b02ea2f448089098a41303f486581e30bea48fa8fac5d507be1d421d7c3af0ee10aa679782a91f112d3639f873d16993e967d287170e2a2cd27d2cb390e362dc27c9cf930e923e928ebc48d0ae216fa8d6d1770ab229a28cac0c3019200928c3c5db02b647d28bbc5570ac629fa6a3c5c71a8d38b6193912a9beb38b42bc8df49f6f3ec472a85391f6d457632f86670d9944ae0bf81489e533ca415e8fc8a24f168c2d881bea1d716a495950d9830601ba864c22d04520eca40ec5a7103942be260806ea12313fc27c8fa18d222b1a7ccc5e11ff53d962e3912a980f301c60285be9de715b430f88389ce3237446f80249b37232c464802495ff061457f474d8e9a16543a94d618efe356688f935a9a8f449c3a94d4186fe0ddc38483389a7b060c04381bc9a77174430f84930e36457269ac62309264d3a699c5d502a24caa698c1fd03f616ac30086529a5b169c3294d278c6e432c41b8d238bda48fa68bc6530b4e16ac2a78d118c2207da684c61f26512af61148abc9a0b1cf49c44d018b9a39c267fc5d5232933ee2ea924299f3172c91c4ca78bfa) (q (ReplayFast.packedGroup 6 0x1ff48b34793a31234d43119415000e4a9452f87150b8e1e4c52c84930af620cc810d0cb1472443c53247938bbe188c04785c70e2a2d3431c8a3914ca05ec887879311361af481052a5a31234d42ef8623282a001c0c29503254a543452c52a5811e44cc0de83b902964a9452f550d94be27f453284930d8a541e39e92ccaa075054003871514bd50568289189a85650540038d352a06296c52f91891472023c84ac73f212a0f2c4fe55039a6a50540038a5b000e061452f9189011e44cc2f081bd0772052c952d2a5262d34d669a8007131d459e0bd845722cd532638b8ef2a82b34d4003942b131e1734a6f884b107a17344468a270e2e27f49529414911b47440b189fd147246bc45986bd111a29623e9c04302d1077e41787d303bd34d669a800714c54edea2c93b6a6af4df41b990ee9a6b53242ea8175000e18e4a1590511a6a47dc532873d14be29642b686210e2a494c22e922110fe20cc9ab874a9a6b001c5328007260e34d2a7dc8330af534d600394c928561cf48288a5b0baa05d431c862314be1c5469a950314b150ae0038a60a60f0f844fe52a58e7a29928c4ca5f19f22962883c27f1d41440e22689cc92271b144fe4911922215744894be997d2222284ac5e10c3a173498b934f029612448c450499136408641e874a9de30f5ca7d4e2d87ce06140dd90eb285526d690a883513692fa68738ad0969f12a42964b43893a14b24ecc069212927463929262939b187488349a98c3a440a4b2c05d0049241e2e3930691fb174469a48b38ba24a92458ca5517d2291232dcff9150d01665438a6f092629e2003c0070cb62d0c0038a091de2196ca8384490e7a001c182847b112a4124409817b0d8a432c5a7877f00b21bbc5a847f7a67248fa34fc1d51c59196e0038179aa1223f4a8384490e7a001c483847b20222254a629049102620642cb817502f219f4865920921ce48fc3bf85e90eba1d6c323865b07ce3b6232dc69f0dd603741c0833b13b226a44df88b111661b14190865b139a1fdc810828f1dda14e44e848fd88f223f247fd0cb24120b8c3bf48fd9de2541c00389072a1a177c57f88fd23fe165c504946f061e1b144a6808f14dd23f6a8389072a1a3bc42ef88f102b22bfc0038301060a23f447f8aed13ea0c84a548965225e075c148950f8ca617fc20a550daa0e001ca86914714112be61478af90635543618289a8aa170c145764b43878e291238fc04501520b0c5a1829a8a371c7c28d86c6aa130f745045507800e2a3aa53c305141152260419195025d4bae20e8a52a2771734a6f8853103644e642387fd01fa522289bc3dd078e27e2856c3dd13f521d633180248d030c14503438d8e4a1c42003c0071de105363408238800f241c19d814d0322177c1c6873d2942226444d902b107a1f0c43a85c70c421c5489d80070e9e052c1ee88f113f121d639e94a11142206c44d87ff0eae112443a905114820f1c0bd92eb19d521d62ef91d115fe23c453a815f02b210a450d865310ea23d620e8a5090eb18042ff85fd11ba237c0ed8321082a0a448978e71129251d403194a70a9e29f21c6c14d0bbe0644483833b10ea001c52387c30e2a18842ef8aff11e2052c89d902b11020e340478a0b129e0f74187926f226d0e3653d85772a0e0f7450540078e2a18842e3856d0c721cfc1e3844102f652349a7931710fe121c01b80fd0ffa20dc7fe81e5071a001a478c3e7215921d68288a888f1710744c6414d829a241c19d88750f16451c45c4875829a21d4828899690eb528444d883d0e7a171c38a874f07ba2612427c41d14ad05360a691f720a2272c4ce817515121c545388a0b0f2f0f7c03e86c510e9093606e8130829b29ec48386390c4641444ce83df02ea107454487152162053c0a695070bba213c329873f0bfe180452b8a47064223d4478833b082210dc50583051db244e476b83990396211475b87f9049a1e5aa83ca892a0b1c5453888611415540e2ee884eaa03019c07a54ffa6f2034a027c4a520ca4de49cc804ea557155c95554fd8b9a112439e8175244a2a544bfc84729ca4032483c97f146611cc483878895a31734a6f4907a9fa25fc56889070bbe1f0c51549b58c4244ea483c97f20a2241c38a94671311241e483878b136953f651a897f88e625fc3c454fb8d8a1d325bcc49d011e13ea4bfc97f0c4e53bc21394fc92ff109ca7d83d315a225fca548b78a9f7109ca7d8f3729fb266c91a8a8ea9f7109c5688a78a9f316b430a54f7819a14baa7ac49d0bb22e9c04284f8a9e7033409954f1883a2892696c6271a5a1ce2a77c5df0ca553b64218614a9d7129c61a54e78e7e05ec1c5880121ce1f44a7354e9a91a21fc44480fd21ce539e7fe94e58bd6191a961c7330c1e17fc9fc92c2a9c7183c2ff94e1893a14aaa6fc61d0c8d4fae2f884b90aba4faaa6ec61d2153173485454db907a1d32a6cc151216149be2cb926ea9a7109ca69509b8b16426c8784ad188e62b448288788a9131cfc1e39488a9af111489054d58dee1542a69c41914a953462138a2ea9770c148244ad195a228bc2138ad1150d4cae0a58f9895a32b4499584450e2a27dc51a830507ba52ea995c42715a13bc6239878895a31ccc5688b418e3628ca568cad1146611cc1e983ef1df92b467788ad116820f74224830529753bc654783d31dfa) (ReplayFast.packedGroup 6 0x1ffc412889b1a4521763a7824d90fe093444447c9a62a262a361c433101621a235fc5750c291a062c5920b21e1016e3c987c90f06016c50389f9262a282a02dc79300b61a043e484450f0617441c0888b07f2282c39e8a0711c20f4c4729089108e212442590cb205620f4413923f0bea17a43ae875b27de22f445c89f7222e0c8450294b1140218bc80d8eed0e262be43a587fb0d861afc42e48e58eca132c2ae856313ee280c50091170a1218bc298852b0eee032c95648e1941611143c18a07062e1cf4470847b211223fc42348e1862e15742b1847b14062804284862f0a620334581488b8d021e4c3c187c900b6222c1e98a0b140e27ec4fb8885222e1864502488b8f06281c4459089108e432c5058cb913f5222e3c1844511161af42e8856314161cf4500862f0df21bac3bf889b107a1d3c38987770c1e14c44fd80cd2979222e2e8888b15d651bc58a488b8ba220ec50547c98f26016c3c183dd0d8a1f24a5d8a8c8f9311141ee86c50ba20c143e48d3508f520ee39e88390ea217a496348398e7a46ea3e5c62f019a47ba340c7930f061a023cbc3df02ea174431c873d244a1124806887f0f7a473c2f687512132524c3e6468183c21a044c28999133a112418b91728d03016c3c98681140e53f45054681a28e01f45e88a57151a17440ba87970e261f0430b901a879f0f4c1ee83df134107861ee83df1309016e3c987830d020f3c0f087cb00b51fde01288431fea1854058812a8f97023c2f087cb231a052c597879303b62a34518873d08921fdc54285c70e363d94944887f0bd2512a3fbca8d140e2cbc2f0856f0fee0fbc521846f27be3474a2c47f791c617840478185037a18b420091870eca51c48cc80a5174e13e42c387768f9717840478793222e2bfc56e808f0bc22bfc5aa8639151a281c5428a430ada171c0bd888310021ff441286a790fe12dc9c091ae8d3f056434f41e1879e1a042e6808f03c21a9c3e587f7262a288c2128a0f29e628f430d8647108e482406e91988fef28d4a8a8a468f9711042248a468d4f07842e685e1011e061489981bd0772052c35387cb0e7a112444583170e9e45cc502871b13ed0c5e2e683168f9717348f08a351512212430c871b25011a9e0c291330772173422286a708f606149f3808f230e44cc1dc85e128e246640528305141622ec39e8ba711164e22353c5cd1026205c40c8897219620f4873859f0e9e191c38985e90c3643bc91f8a7a83c317840478793222e2bfc35383b9078e44cc5238a4102e611247fc884701fa432c0f046a7811e178457f8793222e1a9c5238a4122ea27e2353c5cd02f6110498a889722724782283c73b0b7d10062f08161009d0f3e53686810f260f3c5358a7113fe465c7fc43cfa22e173453889ff145211241e79173062f204c40c824da196439c3fb405b8d021e4c4ae824d14a61784047805b15fe26aa02dc43b039a023c31c88e111ca290c0bd873f078e4a5480087cb0f9a28c4802883d0ffe445ca79838b071e2a1453b8401062e15b42e3861f10721684a4685070a0a1a9c02d883a849b1a044ae8793049a2de42e6808f257a186430d92c5222e4b8c1e991a4a57b191c442884725ce291a5bcc5e1011e061457f913307722de430c861b234b106451a8a2f14564e8c95e4b79910a106451a424d849a295c98a8a36849b173404791a507a6295c39e84492292294412685e90c3648fc526889b16f220f49bd424d889217343238847049a4822971c5cd25c6186430d8a2f144628ac9d194e8a5c7191c42380fd252a288a962d2c525c64a5420d80fd108e53cc7fc8a1aa5c7106ca798a0ea58b28f49718a74a34b023c2f08aff14492cbe1dc83c707a62cbc8994d35903217ac962495d9a6a1a043c99117149625745364d3594961064514495d94e2257453546818f261e0c34049a78e264232340c9a71332269c1ef81750d02225454649cf8e424a824d5c4191461269e69a9511134e11144d589cf07a626224d5c8131356546406e80e5204a26524e7c47b060a26124d5c5cd1026206486590e70c8e17a430d923f139d269ea8885cd1a6a1e4ca8988471096214c865883d10361114a8c951707ba03744d589a70e7a46943bf5519a4122672a8bc44508f6545c18289aaaa2f1cf43bf92290ea154561e985cd088253a41a494e6934f03944d355138b9a3fe432389970c361cac877899283c348fc2fa81e0aa2317340ba83df29fa111444b847b060a282aa15ca3502a22a22a0ac22d045610328f0cff91511462631691e0a12b1cac8a74d3594da2644a7e8a70911b1cfc8c488b2909b410c4264793800e298c3c98d351e6e50ac4468007212a505452c550d8b8e15b43a592cd10fe222441b90e7099a1912a0ac5c70e2a244c532873d25da1d2a84ac7931a6a3cdca158007111a1c5404785e1212a28e40c29133037a0ee40a58d0114c940861dc8750911b001c69a8a5f0f26505479b8007285628e42e6888d144e1c5c779902110fd223651c873f0b9a22344fe918990fe0f2c8c45415830a4f9c8e887930c56302c2b78f37000e50ac4688a2713fa187438b941514b23bc444490e708424fd45248a5d2a0718f428493fb27fa40d430a94e3a6d6210aa0ac5db0c5615bc9be849d011e538c0ad84f90b662e9c7fa850d16854a9622e81e28f27001c3c98a5aa313))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc19f81a10ea50cfe02d88ff09c21e4c31786a7099a135420783ef0d7e176c04481bf21e6162c0bf941d0696122c2bf85090a1a0cfa35fc7e103421afa3f0c089019a08fc09080c50bb606fc879858b0b7605fc1a5848b0a4e153c19fd12f120624542ae833e881f23fc26a84cd0d4e1e4c270805b030a103c0d686bf0ea7132c2bf8bc70a5e1424286900f094e19b448188f9122a1b3436283d70aba3f8235fc0c511a62344807440f8f26016c47f84e10d4e13542ed80710c5e450c879858b07721c4c207857d0aff18bc298440f8922103c48985d10e9a4114271440f8a161424301848b0ade12dc25c8915081d1356270805b11fe3cdc53084e1099a1a9c02d857f02660fbc2e88639019a032c513875313fa284c11f8a3904620f5c43f817b0e7e367c79e8c7d09aa20da2bfc79309c22f1c26686a7099618bc47f805b03b615f4095852f0a62420c30486030a12143428580ff0012005c0348067081e12cc34889fd0d8a4f5a207c1850bb6129c2df8743081d15f63c984e1178e133435385d10c5e016c06680c50196289c46889fd142608fc53286c5046252bc52487650afa297431e850926d6009442186be8afb157475544cd91fe13342bf879309c21a9c02d862f0fc214c4286857c8fc303142becbc7147223443a9912f10fe1a7c8658a49236e2992266c05b11fe138479b8a610afe1e4c47f91170d4e174402d8639169a28e452f87e10ea605ec0a586190ada21fc4408889106e40ac873857d099a2ba23f0c05b11fe1e4c88b84e114be18642bf8a3902f629945a686a70ba218bc31c81bb13fa0ee4362946f2a1a2924389901a8aff1e4c47f84e11e6e016c0ed857f1116246448b83e7030a18bc5988afd018a16a43f0912e966314c424786110a1a2bf489781af2419222e02d88ff0f26445c2708a5f0c322344469857f0d4e17443178afd0b4e06bc532873d111614c4308850d241a38b2445c8d3018a0484716869f241a292430893290a9e157452e457f80b61e4c47f84e11e6e298488b8a5f0c320f9c0dd814b0d4e1744317891314ca1cf42bf87132036292422a93290ebe157491f8a5d1132406481592908aff44c42bf46a79116138447f8b3120421a9c2f0808f07de463489985bb02fe13e4250816e8d4f23fc81085e1011e1e4c598805b0c722f4451c85c702f6115c53286a713f92cc644588ff09c23cdc02d81852042023c2f0913315fe06f41dc814b1a02298257ecaff11e202240418159004a241628680c50a61222e47f85db0f26445c270888b2042023c24e84f90b76532a445c05b11fe13843c9862f030a4f9c2ed9021011e12748c384f90a5614344688ba68fef16c40c1911089cb130c2df44e18f26016c270878314c1138602d8a5b00b623fc320888b0fee1394270941314bd139e36283d70ea113862e68b31166a158c30d9219092619140a5884b107a209c56586c509c2401427344e580b6296c272805b0c36173453292fb14711d4e8008a3889cb016c52d861b0b9a016c47f86410fee1e4c31681850bb6222c3a984e50e7a158c99493e7120a0f5c4fe49058b9a1914425883d0c5a132c3a890a90d8a1c4c57190e90eca45d2272c5cd0c36158c322884b107a2bf43628b790b3613923a9c5cd0c36158c322884b107a1e4c31688ff00b62cec481890515961cf4362875109ca0ee425b84b9201e2db459944e58b9a158c30d86451096209c2ed8753257613923fbc05b14c2408447f888b0fee34d404785e107de46340e185bb2122012c27c4d358fee222c47f808f0bc206140de814b22660ee402d8d0194be2994513871b1a011fde02d8a5b2082222c47f808f0bc20fbc0e185b70b76060c27f86c911fe2f0c3c9862d080232f404791870ade178402d8a65144e234469a91c70fee2922820c05b14b6222c3c988ff0c5a10045e181852266023c8c3856f0bc2016c5328a2711a21cf469a8a490eca11748c48a5d0c7a1fdc82080ed215d462630d94289a6b1cf430d85cd265234d4a575175a90e12c2810c05b14b1347694c86448fc30c8c34f87e09117016c5308d1d00b6296c47f87931116016c2e8861b0ac61914425882700e2445c52f84931226139a445c05b1116296a5a5c6c50ebe20e2445c5d100b6158c30d8645109620f480085d10c36158c322884b107a23fc3c9911700b6222c90c814b03760ee41f38b4d0ea21b1456a488b96960f9c44581baa00b01c42cd90210375400645989fc9117052c52d921914bd1a9e1e588830ffa1a9c4454eed8e7e0f2c8b34d2382fe05640de4d1d8f26016c47f8bd10b8e299452d8a6114b2023c2f08aff147205ec691887f108e34749d58d358d7a156485e8a5c9a47117439e80fd21961dfc91f86eb0dde17d452e946503cd34768d789fc97a3445c52f4b79a95a1d425aacff501b12cbe3899188960743c42c885d920d92be62548590935718640a8871b24e123fe47f805b15d61e4c4c78a2713fa29940ba87830e7a29848ed914914b2297c4d58a5b26fa43bc0a5871328752bae57589a507ae26ca575c3d907c22b2a47fc7930f06016c4c78a6111fe29940ba85d50e7a47fc52487651356296c31787770e261cac3a792ed14bd26ae02d87930f0629849a1884721964d224aec3cd15a923fe983898e91cb050c470c04902dd22f638988b98c5e406a445c73d1002) (ReplayFast.packedGroup 6 0x11fc9b380fe80432a84106808f29e61784332800f00422b1c6d783eb1a7a05bc0de4d3d811e178469e4daf811e17848178d3d8b7613e2550caa1177b08ac11382c695432f0c106808f230e53cc2f0946f0192030c8ca8ba71a7a058ca358aa10c5a2ef43f98ac3858e1ddc80d8763053d2a86047820d230e51bc8ca9423030644cc1f483b91a7a058c06480c3174e4144a7985e115422b0c6d78a43151628c450387170496466427c80670fe63de26d7cdaf0c36173478f8a45147e288c07285050e2e1914a6e88470b364b4278fc61b011e178439f84ff0d7a36ce2e691b89b5f29e45158a3d0e2e1cfca6e4ac39542023c106918728de4654a1185e10192030c5d3818322660fa41dc905129e613fc35e8ac30b9a36bc39f875110fe1ff46d985591dda28026d9ceed140536be51f855914792b0e5458a0714863bb4551c7ff1136522c5464aa1811e08348c3946f232a508c2f08d3d02c603240618ba7030644cca3583e920a215bca7990d9154204c427c80670fe636bc5548aa315862a6c12587171ec63c7c13b8db29b5f27ac2ac89e89543023c0c19133077234f42f0919909fe13e403386bd0fe652445508aab153a092c6d74aa18b9a1874322884b107a1d443a68717154152465548aa315862a6c38b824b1ef1436631f80eb28b243626d7cdaf1e3609dc7ae546f841a51c2a35d083048a1a4c27e53c38e2e537299cc209207d046e2b380bb25c64f0c08d5329a6524ce2056c1c3037e017401e80ac90eb089c43a8244a8cb00fca2ac6930489514e2ba856f02dd4ace2ed8161256551360c090bf03ee04c40e7912ea8770c248de542d86ea51aaa14c0af053d4fbe8ab908c9c2b002c07c4e0f9c2a383a9efc07b0aca009a448c5db1121013e2ec804ea7af1b6c14e4fd9a7ae3ce41a78fd8a7af0cf41a28f44a78f318c6328614a76b2c449d6d0cd197114fe41590cb0a7d4e8e2ea83df0e9d269e0a589a69657491436c86b520a62cac37a42fd84960bf29c4c54d0aa2131407a5383a0a64e06009825aa6f7491c61640bd805e02f29acc37128394d0e7928f3f04da3c5a99ccea11d4a0a0c7564e1585620af415d8e2a9c1f385415b82c11c1d385679782b51c294ca6994827904ea3be2994cee104fa3b62983d07d259d4bd63a0838ea5df1b6c14c52e78302080c81752e38c36159c32452dd8282059a3f0c5690fc14b1e250852a8a7f150429f859b24bd345e0778d17041217f4300854f258b16ec0fb52bd87d244ca2a1c77f223e150a5a3c6ef088e0c245a34903908e432c429881b0ffa0f7c39e817708860e3c3bf81df85ba11ea070c5611206211c0ef80e0a57707940f1859d0b3e17cc2fa8543223e1e028b6c4031ba13a6674c835d1cf1323e8b681cf191d4a5694a90d515a117962f2837a9b5b080c0c283e9205e02346d652a1875a19a43a19454a523112490451b5839a1d7c8da831e89c307940f1859709c1240e41580fd120513563e784d5105a164c2a040e18c920c7c2f380e09a2f082468b4ca78c22329a269c1d509a52ca62e18b28a5131d0c9504d098b9a50b22e2c5c51a1134f62f08d3c959f1b74a294ac58742100c5628acf053d494e31b9252a3970f348e552818ade4ed2268c17709a132d630e8cb4a13b0f3484e521d8aae4872912c1872705488e28586de8e6f0dac3848736a43352e44234be1839a432c07e875f17c144462848765174a444480c87770d2a1d4a89cc17b22714816057950081c3165c07041df8bd61922070c0e103be14fa822c5692111374e2b08649208a211a6d0c6030b7d2f4e6d08dd2912f03f4865877d0efe17d45e945998892204c40c88972196439c99c8598a3ff211c32451e18092091a8ddc4831e494696247848b0a65465e196944c9be737cc0878e58a31b0f0c23d4d0181ca34028bace91113e0394911453da53214f28a6c3c9110544c603b9130a287439c3e893750bd6473a89dc5cf02ea116c3a092fb152a17ac80651398e8240324d4c5cf135144c61e4819aa227117474851118ed21bc48025045905603f407081e503c61674902504182ea0792810c5cf29bd401631e850929f21ce2800c0df06120bea599c5cd16653ff6a4889b3078226da126c5cd049925fe54a81750b9a1cf4910897e9c5b457437c4d358d621d1a5a6c6cb1699035602280d49a0311140f24441aa2a110263ec5ab076d2f46222916496f30c2406f8e56969b1b2433c4b358a1a02da57ec57125e918e657e889e8bcb4bbc1bb451b8ae61cd2269c32b225511062e694e9078e1104a7386ff02f6225c23d913b0e7e18e489c86471ff20c7c2f585e51ffa1f3441e87ff0b421d441c784d30cfa1a84136851a966718649e34b3182ea2e4a594c6190af52bf6873831e923314242a846bf8ade18f428493fd0d7d245e31e914c922b12a42c54913a6fa43bc0a5935892070384594859d0a8123e622889cc899b0734266488b8a124ae23f0c07902391e4e38d94c68ea718f49fe857c8d7f4feca5246a78a124ff431e84bd24b215f424f90188afb19e481a911289c317ac32244d58f9e03f441688472759133606f92dc867f130c2a9405b80b623fc270833f1e6e298219fc57d067e23fc26a86a709961e4c27080890c5e15fc297860f09661a543bb440f8656052219fc8ff09aa1334353879309c218bc02d840f07de)) (q (ReplayFast.packedGroup 6 0x3fe42f48a1b247e472c44d43158e820c548db55958e8211648c4521fa33a487c50e8a0f1442285c2e6818d21821cf430d8a110ebe114c5c093371432158c0778a152b2707dc30890f4a43f467439f8a1d1442285c2e6861b2b26284422c9189143203bc64985bb0aa61bac90f8e60ab27285c30d85cd0e7e46dc3af844f11364cdc3ff85590ac6286450a80ef21ea18444fa81f70796092c0b9838eab2305dc03c85d3078a523ea47819aab1f13fc27d84a1174d56362819230a4c7098c7d947238e46498aac5d00b2a5146763c18a1e934f17548ce89a70e9d2cc60a58b30a4031844295431590060c5286bc1770e7e335490084ba862b05dc18a90d6ab131d0c19683b0ab0f058c2c750c590464312ac2c5df040a1f0aac1c787142556060bb85cf063e211c42587fd22020e2c1a39330a1a31e1c868958114261e0c003558194265604a7786292afe287aac0c9dd214647545108437141e1e0c50f9051078e54ec50d551b87a6546aabfc41d142155f60c0846903f143468688a14aaf71d043bf50d18bba1e1c509878320a2194c4c38a1f14420f7c2ea8a1b000e47ac4ee843708864344507530787ca54822f7c5ef0b411efe1e887bea13f4e649a04417a13e4c1a0e2c1c5082d55e60529388aaef18bc80c4f6b9d8209f474e4f3daaee3ec47b582611e7955deabb8f2b04d23c6aabbc26304ea3d728a6c177229955d66e08dab04c2367aab9c6690e8a0cdc1d85279807a49e2ab8c0a51fe1467e1068938963f15dc58f454180f212e4071855f023a467c2a0556f9eda09e47ac556d9d3a09e4760556b84ee3a727aac24b08960ffc7aa4f1984f23c62ab4c39905e9012e02584ae8f7f05443df4b1f963e28329a6c5cf226305dc89846bf8c561afa0d8d167269a437a0d1c1b1034616faab3c25905be095c33580090a014dee347937aaacb19a4366539b8ace4b52592d3c1273608fa58fc15114352c6e58d855d16492c6e58f85591635558e9c480faaac3153c37a555f8bb643a2aaec2af056e3b2274fc01301a1325e09d8c9692fb147c088897c9bff264c05d892e9bf724ec38b894c85473a7c6ff82a31bf53a7e15982a71d3d556e15080d6aab315e401b886582761bfc1a68864aaaf0c3c8c65555841e016aa42c1772909554e82d858eaaa30824860554f82c64232aa6c1772395208e224889689331bac3bf421f8d1a1264411821eaa97176404c554987be40429cdc04d2735046603c855f0231551e90b85beaa8b12e42af8540a4371bbc90d55438ebe1df292ec6ef24ba2ba273dc6190c3a2cfa2f8c5cd0aba17c473d882b105a211c44e86450bd248fa68ec561276917c62e6873d0be2179c99b4c818ab234746405541861254fe1e3953d862e11eaa9dc5c723d71c5439e91eaaa7333f4a9bc76f1a05498e3b09262a5af4b5c9d7525fa7ea1bbc423882b2196497c29d48ff842e23fa8a9d3af22a6211aa25d44b108d42de88f90b6aa6b081c242553382ca013aa98c01301a554be2af9230aa5b18b430a552b83020804649552981be4a92a93c17324de0ee40df52cb888a4b2aa7ac447231122560ba83df1129523e880948e939b07344e64b818c3615645c04b43aa4e1844300937d16863de40a092dd018a53d48ab55278c22180425080cb0a591e0622986ef0ebe1e0293dc62f24f550b634b942c9f3708b411483ac9ccb27ec505845d08b2276c86089f89aff35fc7324e618e7a1dfa6bfcd7f09ba39826ddcf9b09ba36eaa92c3dd0d8a1cf46d9533b888e1bbc39e933aa9c318aca70547987a61cf438d9478a387470c32355238e360f64a3c552188be1212a8fc0a701a554760c081f6816302c407c53c59c02040c6c647d9a78a3d6a155c2ab1d410afe15f86870fb10aae76482ab1c0125a64b489488fef05fc3fb49698e2a25a2a8dc73d1ec9347630d8d1ca7db03bc9f6547f83a207da74cce9906be51fa79ac35d1e6954661a48fd8aa2f021c0469421804a210ca1055158de24ae2967c083011e069c96755138302081464952558dde038c92a8778aa2320ac86590b70b361de2a86c5cf2231540622e9232a9f311744bf54f3842a1212a74c3bd22cd4bfe2e6873d25fd23e60e688f897031bbc2828b80a4671734919522da45a19e2a73c06d04b5532e2b985bea4bb14fc42348938b9a487c65c45999026166444990cb0b2a4972817c183010e40ba0cbc177079a065a8dad1b517c2211a832d0650d0152f6312906528ad52ee06380cf004952c63579084971f15c42b986090c162e3a62ec6910965316e62e8c5b0b7d52be1fd83ff1d9952b63b78a32a94b097412f806b0b7d416682c8238a92713cca11520fa41e11ba79cc01300160252749cf3906b60d741a28e929e73524c1a3835f1e71524e73b83491cf952460838e00a8df004c0058090a8d34e9c1aa84f8a6630f14998544d841a00848c554238d221b329bbc5e1174e009404384f8a5a303bca26523780ba4dda8dcc1cf03ed1ade1f2832121420ec435b90848f7f1efc2e2519982a21efc11b50d98306080407581f69ef3023c2f0862b093a4df420084f902b62e9c06292369e3f1d04a344daf8276054a550c015003603e2010c20d00422f0c550818302fe4654a384d3d8c32186c53a4aa195420324a374aa1841a44cc1f5808f29e617840de8aa102de006c00a92bf2332) (q (ReplayFast.packedGroup 6 0xd963e288cf06ca236c45b88a7115e074c48f88db091600443388675004619ac33186f520a21cbc0b488f70dde3c247898e750af2237a457c209115e22ac47b873d07be2d1c45248af8416234a453c8b70c7e0604ae083650bbe47548eb436591ce22dc3e2836527d119161dc91c886cb0d9465788ce86cb1f141b288ce86e71cfc0bb883686cb191446d836506e6235c56d8785124d0dce1b28373040e5714455436586e6081c00f801912562bf41b9820708c2074c32288db0916007c00c80f9249616aca3e892306ca43a42c58713243e22bc4dd926111690d9600880190126122c011862b227a247418980a3114e40241b2858e914f0064335825f1e7a229a491c90f0bfe44f41c4836b0b1d243e87483750b1523ee1b4836b0b210dce230801f00324db41b980f891530fcc24243738c8a00640088461012e198c33586cd26da03741b987852182097c24588a929ee090c42c88be9153173432088db123a243c47d88470dde14fa1b9d1090b564304230848b00462bf41b9947c8c8b236cae084612b861c4c3228207221216ac49195c91151248e230820726da44242d5892d0d7a1734245848d09f2121409083b90f0a14bc493873d0ea22224873942712461c54492492d8916123427b48a995fa1764a3e46459156570c38995c10b9a236c24580110046007c00c8b11125a176487790e90c2e22a4322884b107a44048198d9a915315842ac88a8925b570c0088023003e006473887151259570eae095c315fa1764a3e88ab0bb2118424580232b8e43041b9d5c906e6162c89e900909090dce1b98484ab93122c2c790e9227a0d9424255c78bb2173424580110046007c00c82071622487cae3858aa43f052c465921f11ed571e30b8647109620f47ff8d9aa8fb122c008802302ce51f42c755c3ab82236c45595c3040e571646f8ff910962c4441e8fff1195570e86088df0c32570c46588a50e7e0f342b090a8ab8744242d5846126da4304245848d0c32232c39f83cd2152156427c88d9024214baae0c7c5119d4fa645b87c527d2233aaddc84721961cf4a884afd8c5a2bf2ad7c44724654fa632093e90f1156b642390cb2a231bbc223877ea7d3234c2478571194623dc46c873d29ea236a955c73d29e940ce7ff9033032d22b619083e50bc9229e45688a6923f18ec24785710c52247a942d55d1dc547fe29f91fea3d70a0c13e8d9c9fb3172c955882b1fb1165630d850527d254443bc88470b2a19128adc30921c310fc87044d581ca1bbc22e84d525753a5607292a4978711648c74b11803e0064495c0f922a924a64238b108f8b24a447387c512561874496c78511dd24ae46d892b125a1cf447b492d9156122c74a88d7117e0f842e6848d11ee50448ad84530ab21af446c84f7178e176447791eb11bd24ae46d892b178624b446b8e958972157447b873d0ebe504437785e72509393e1f48e4788c61212496c92911cd24ae49488e711b62294495892d08a222da496d5ad0b9a3a5445b492b914a24ac3e2820307f2236c338801f0cd6006423180e304be0a7c07c86f51c8a391c1748e4e925756bc3e249298f0e1f12493c9290e2a24b2487c92d121e24ac45a892712521cfc1e685590e2a537268ec3c708f523ee9d58ae912451f1647d88d311b63474add87c50bb20044011801f003239c430c889311ed1f1645583df0b9a122c24688f7087a1f1441d4d1d97863474addd5bb11cd34764528d1d11ed56fe10095bd830244ca47dc8d311f656ee20e878311dd23eeadd88d6915b23ec45655bb91b6234c473855d276a23da605c62b18154a8e2ab850509724a8aadcc5db0c5a162aadbc73d28231d7c2e69410ab6b082482855b39616330461a48fb80f201dc47d502d8b8640b2ad8d4af1dd53f6642394269e6b3f6479a83531fb156be00f80190406060407c81fcab5b073445b4afd8eca2bf2ad5c7572b53111c91f55a788864da2ad2c5db0b152bf631f81d315f9568e3128c0aa2a71cf48a955878bb6561aad0cbc31239567e30586050b7d46862e591a0ab3b032c045c08b02651b8e3718e2aab3718b487447378d2e1cdaa1fc1051acd4f766c583ff1b1d38560048e14a283058c8a052ed8ebe48fc86693aea43f05dc3a0943ea31f173c9b4516ba31e45aa8e5c6c510710cce1998244a2974c8c14d866f0669401601f80969ff7283c8608453142126ae90f919d143e287451091cb25da28347fd89870f0a284c80289ab143540162b783d90e7a18bc20c8a110eca43040e99003141e245c21b9581213a28642ae8a149ff74bb42e68a21239642fc46088c3200a286c7bc900f142a0ee43c28ffb14224f748ad4ffba7ce176c85f90c103a63fec86c914aa00b4bb45068a210c5e4014accc7851425401638d86190e7a17341e9844728f21d3c0a5887f211e432c50a8cb90efe48fc92f8a110dd61d5450c81d320094bb651091cb0c5e1e1450992ed2036284465c889f21ce18bc9da8ff914361ddc8778613142a07dc2ae959781de2862976c78514261cf48e587130e56286cacb898725da4e8aacbc6190e261cf42e6959707720f9c1b9874f2152283c4fa908f1102221c1258305142a40ac3f386c50af6136c14555979182230c64791330b4e285492f907714310c562278314a39706345078181130e05cc2d5862f0f0a284c2218903275e) (ReplayFast.packedGroup 6 0x334c407929d0f36145c37440b7868e04d4639860d0c1618242b785fb016e0c644d7816d06c60dc46138cc7082a3394470856f0af229441fd847f199d26be18c8cc3199626bc5e4826912a232625e4c3190ade26bc9fb8cd319960d1c09a8c730b5e16c45fd8c27140a15e4672836b1792331a5fdc13518e60c6401f91c89793254464c83b317f526be6618ccb19b60a0c05b8347026a31cc306860b189626bc1b58cc7082a27ec1fd9342935f4a34665431997922e5466180b7056a0d1c1658cc3026a31cc4fa828504d60a0466d8c9919961a4c35783e5135e090a05bccc317920ad41a3813518e602dc004823b007e27d45098b95050a09ac23c847719b632646658ccf07320c7205bc56f0aea0c640b480b6a4c7332c6638cc30b5e16c464c83b319c309a41c28ad4959b0494a1b40b78632330c09a8c73044e183430485710aea309c5668ccb08f2263c0c989fd172a312c1348c9900c200940488125016d2b36613860d0bf60d1c09a8c730c1618242b7836306e2331c20a8ce508ce238666987a78a624a72233c5790d12294420e8a5e8633330c5e482b5068e0cec09a8c730c1a182c2d885a303222384613802f159a0d8c1b883e7198e1054672813b1b5e1bfc3d987b702ae1e9c18c887707f62fe46678ce108ce06f2566cbc919860ad466584790596284a470d263026a31cc1a38cc306de332c23c8b95050227f21a3c13518e615bc2ba88e10aea15cc305860d068e105419a84130722117c6618ccb08f2309c1a88a26868f15cc2ba8337198e04d4639856f068e0cf41a4947319950d1e2b98575066e331ca3b8bc9068e2e5409a8c73008a330ca2a8cdb050a2b3259fc5ad0b4613fa1a3c13518e60114a328347167e332c09a8c73283a4a3259fccdd026a31cc305856f0bf63c740b6908319ca1ddc6138cd30ede15e459f54778ae615d419b8cc7068e330c15a80b905962832a39d3d919c92b3666d8071026a31cc2d685a32106334c27e84dd15990d1e09a8c73068e0d24613942d19c908be09a8c73009233944d3824319961a4c944416d807e15bc2ba836f035a05b209ac135045e0b1aa0dc4cb013150162bc852516454fa61cc8a90a69f55fc8ce4ce18366312a09ac13519852c6613c89f4826b04d466d8279056227d209ac13519321bdc16e8ce0826b0ac49a78ccb0c1a182c4fa8277172a04d41cc8393199e104c6638477068a0fec50983e516314e6e0868cd6a69f330c13a82b1045e0b1c4fa53438902333a97bc4df19ad4a3667292898e92336a931c1a91895487e3b78a1ea393472462551d7a7ee2e524b2c03b0ae215d40528964a39315bc2ba81a902d146d62b785750fa546b66198193174516962d185a49c3b18ac29842ad855a0b041578e1c855b38ac1568f88a2eb0acc15c8c90a23f41b4a1690e8a2230f4c23d50d587ba27da866c23d06f1425e2928d42a0f714846a250798032007c07a45c582961712819d2191ff1133686a84cc92fb136c4be502d8c7a16b42a38614a02f02bc07a4de18aca378279ac47b214a1df2717ce311c5e38ca5b8cb5f09262dc2717c51d1c5d3a66a8c8f349cfb3a641a8834f06a639f25e6c40717992eae3a18baa9beb050c0b442ab9bea3892151c2a30555384618494b901be38427bdd0cd24a13dde38a94c68b3311242cc42bf80620afa0aac02f02a925860528960887710ec8da4e758c5e39d241dc5cd1075394e3108e52832f17540cb46898d1255627b6c61b2735087e01c821e9ebf175ca5e4f4d8c3640b264bc34d192d3cf609094769e3f143ca8a49cf8ece273a003c76d000d329e3048ca69e3b00fc9ac4515816a145278dc3090606284a78ad0850cce41e2789c17728353c267cd907a9dab15cca024e75978e4442734c3c12909349e39e8d269ca7171c9a744e78ba2139a6e9c5d5251936c60bd8f1e97ff15c45ff4dab8c8246b2588c0cd059d273e3a189ce95d70f3c5754adb8c4a4bda169c44905a52ae63bc89bba23e551233fc7672511126e33f8525212e126a4d3c04906de08fa496c26b04d255d248ac62b122924ae495892d1e5609b47a6492d84ce09847e5492b9eee3d7413c8f1a924f249c495901705060a046d8492b924e36ac7ac82851ed9249e493892b04d609b46ea492b924e37041398fb2924f09a4138826f1b9109f613e8927268609a41388f2c84fb24acab7827504fa3d7a495cf171e2a0a0c78e492784c2099c93149258456002c00f80af0a01248e2f0808d0379247e48f8f7b05c6394a48fc2dd05b639a248ec18d28e5236e46d8ec505ae3ad246dc2dd05a23b5245ac9f70496288a457cabb0e2a2ae2453c46101de4db22fcc14b211d0d9606694f70df24fdc09641c788ba45d2001c00311de071c473836515a2211c865948b11ed071e3c388d3038e000c1b288ef11ce23dc39e94a1113617e41ee88be8f8b1cbc1bc45f991de20f4880890711be568c4d388aa838f000c1b285cd11a623bca6f88472196528447b400380061e1446940038f0657043b2836511b6123c2b888e70b9a17e400188f70e7a1124a7e87c5038e17ac2fa86151ba64cdc45588a50c5e56823e2c8db06ca23dc39e87c48bf3239c47b8449049a1cf42e687650bf2229c30b95ad0c8d229e39e848f0ae218540e387c48bf31cf43b285f90eee1c4c3a783d3118d1f1674a900b2a21)))) (q (q (ReplayFast.packedGroup 6 0x30720aac22b0db204d405c833b0c1618242fd895f07f21ddc0aa8d5f1ab609b42988d510a4228020aac1551a1e344c1368fec82ab0ad405c86090ade17ec09d8c970ff2055c3cc880702aa10cc2bc876f0f4e3512129c2b500a20a9cab480a1016e0dc41b1833b197e308c650825312be0fe465b8c970ede419a129c2b504a60fe40178cbf19422fd464b88770f521fe2129c02f056a0cec30585fb04a6374465f8bf5013a04143bb8cb70ede28241828bf6854f01441b180a1016e0cec306860b0822257c12982b511c232a46118ca117ea11dc01783fb086a21da129c6d9045615cc2b886b50cf208f49dd405180a2094c68d80a1016e15bc15a8477054e49145098c05090a04148cf89ac854f08ac36c85730ae208f433c86b505b23292129c0a1016e08ac36c813500a23494306860b0ae615c42ba85af0b62094c11e823b0cf21ad4652826d05b63014057895f004a45b402e83b3173e043c49b80eb18ae120464542538db208ac2b98571248a4eec602840305b60dec65286970631014615a8050826b15cc2b886a90d2619e2028c2a70772028405b86d9045615cc2b880510d6a19e411e869705ea44549dd4051854e028405b86d9045615cc2b880510cf208f4349886913e9014615380a1016e08ac19d85710aea1aa4434813507f20144611884508f200bc406880b0f521fc443b8bf5015e491411d802500ba0c440878b9080a304d435488690d3a0a9c4fa8869014202dc115833b0ae215d411d8291004a0144129805d0b460ee42d881c10b5e261416c91ad08060ecc4fc8385185e064c5ce425387f22114404880d0fc61ea416c825310c60e0420189ae826b1aa443482a70772028405b85af0b62257c1c184370f4611e416d8c13026a0dac1d989af93f20e1416d8c008f4721a46118bf508f200bc43b87a315dd0e0e05080b712be1aa4434838311c30b6416d8c08870715cc2ba85af077216c41da8339194232a41c183fb15a521a613482831965218e6198adf18110a9e05c82cf054d211623c842c86cf30f42928c36854f0ee405080b70db208ac1bb837f27760c84431822f056a0532117c5730ae24b920a6c27d13e904d614189fd0e9234fc2408c6c806300c40178c208143028461c80b90bf60a9c14686090596211461e40a1854e02e42fd828d059618242988a17045e0cec2b7814d01420d8c1b5929d046635346a881351a8508ce28f907a814300bc15380a10ade0d9c089851f0a4202f46488d451aa61e949fb9057176609dc11943678ade35346a78c89057e14940878d4327ee2ea20a6c33b054e02e42fd828d059618242988a17045e182c43488e1135e0d9c3bb8a1f029a353c3b78d50829b00bc15380a10226148405e8c910f4a415c0a649af9a52148469048e1854e0a0c4fa48698d7a285c2b78a1b0b5a168c1b1836b253a13dc4028a150e92124c6a5422f845e0a9c1468d0d017218242fd8d13059621162988b84900b34bc2bc8d1e845f0ffc306860b051a0c4c20a822f054e028419d89fb060e0c1405e8435977210b2117c2d7188208bc1688c22845f3f0c117442f83e2085a1a3c26d19190c6635a8678845f0b545f54135826a124405c8693016e18242b785fb054e14cc1178bb30a4a300c1218b23009215e45c3422f817202dc15382cb017217ec24886090a6615bc12189f500920a0461894051a5105b60c88acc826b300c56b40b7998604d4639860d0c1615bc2ba85b10bf6168c1a380b7008a05b41ba836906de339420a8ccb08f208bc66e87770ede0c6421a842f0902070c0b4442f816e04d4639816d008a4722117c13518e60d1c0b68375045d05b61a38cc3026a31cc217816d08f2332c1b8884482db10bc3b6816d026a31cc1a38cc30ae615bc66e82b70ede284c672823d0e5d10be0b680b7068e330c09a8c73044e182c2fd8cdd056e10bc6658479142608f421a877706d6498c3748cdb0506201459f8b9525ee2bc2402c13518e6011411385710ade15d42d685a300c200948ca8095018e50c427b46e98dee1abc5c74435998604d463982270ae215d457d8269050232645ca806112ca46545fc939b12f110be6618c27026a31cc05b8045068e182c2b785fb06c60dc46638ce50eee10bc62586890366049c669809127ee018466d8c9904da2822217cc2719ba330c15b8347026a31cc1b18cc70c160dc467285fb0eee287c05b8b95026a31cc661856f0d12334c94e80cd19ae04544a643e388ee0fec5ac416d984e04d46398347086a0dac672847302da332c42288e107c6334c2bc80b7044e182c2b785b10bf6168c3bb89d50382449c101820d12ca2b044a480df17f10f8e09a8c73068e0dac672833b198615cc2b78575253a145c66e82b70d061ba44338869100a202c21783f906720e041f182830502475c66d48e199ca332c2b78193172a238466993f72511238662580b703262e54093819119ca04d463980451986182c2b785fb0af21ddc0488b0f00c209a464c484599ca1dbc66e478d8f1a211221acc2702da0d1c2b9856f086a1db42f24435989604d46398c2702da0d1c1bd8697198e332c23980b7008a0cec12182a10902333c1c183fb2102211218cccc7199616bc2d88ccf07620e0c1fd8b4482db11cc1a3813518e60d8c1b88cc719ca330c09a8c7319ba0adc3b78683068e0cec2b78689086a) (q (ReplayFast.packedGroup 6 0xd0c74283411f210d0e1ac83431d012bbe84f90e892ff25fc4c44147828e076256fd31f0d992b4e1408f40809f18b40274ac5835200f40b3429da3f20a72560c27b1e4d275634b92da935f16c42d783b092bb00fc11f491d822a04246f948e18cba491a43bc371278121a64348f6b1d7521a64348ef904c63ab2434c26704e23a92433d07d183521963a0875702f6493a078c0f12029218e206935508250d76431835d06a63a92431cefd069e3aca42aca9b08ba2c52422c04928be1984122483fab6252bc1fe8eca901b4d9c0c681fd123a55cc842480b8c5a406a402c20d011206ea3fcc7f904f60a0479647f99f6609dc79f47f581c6486a3f8c45924651f8e4ed89fb140e4a544fc47df8bc242f23eec45f07d2083424247b5a9ee033458882cb20d62b3c70e452d8c22180406580ef0a5a010409547a9838206ec0c082188f4f0c2421f923c8f4b4404789814b032d1e8e0b58df506f11e6e8ab937c8f330daca0e478f8d0a00cc24b478d815e03e237fc6ff021a04546b946ff9b1a042c72446a59dbe364c0878e048d3b1a746db89a48d3b36dc4ae468d8c56245a343c62b23dd19ee421818f081d14ce39690f0899b170484d89d2896b183c2ff93f885af3c0c16b82e31d9a50a472544879cfa517c74c4477801249da233c0cd0a6110d6005924887c743648f64385a0fa0eda1b3c3671d310e0e2e6871717d23bca1c0c4cd15a10d9e0d58e92868f054452f4339839a440a18cc0e315010c46348868f21d10b860068094857f08340c292bc856744bc0de42a78bae426a129c9db040a281a11cc5db213508ce0548e0e845f019c9c3422580562192110c30f129905b6284926b23dd04f61a9835110f904ee11990971a9d02fe34390590dcd02863438fd7107d014e1f381c080a30e4419c40318062014402980b9059e27d204ec6672109014e8ba8051817202f402882331a8602e405e82330a4a353a028c0b90bf6182405e8533140200c615a803104d6098405c86090ade17ec02882a7171a32449fb8533190e14941678a1680a300c4134805100a60b746954053856a00c4028836306e202e42fd8609017a14cc30587770ade014c61e8d5f1a8a15e453a82331a9d014e02982dd1ac5014e110876f0d0623b453c85251a92342c35286d10dfe2cf2018c2b5013a02e4304856f0bf61e9c0188cb7013a308c0178051197602e419d86090bf632b429986850a4a014c433886b20be1ed43d484b5197e0dac43b80c1142e32845fa810f047636bc5c8816d188d02760188c23005e014465d833b0ade31bc159827904ee32cc5c893f7195a1a3411c87df0f3632dc029c6d10a4a1b9a018c05300620cec15a809d0d5e02845488381027632341418c7f07260e6463d80bf190504ee1c0827504f234941c983991a1e34dc05fc3fb08ee1e32050c0a104f209dc5d740a1971a0a14646409d80a6014405080b71836096405f809d07322b141bb40bf817e0b8464a40bf84ee0b845db409d990609dc5d14053814202dc04e803100a2014c1159381017e2edc84282e3170502fe2b88575007e195204fc76f1ab5014e11585730ae20a041428053013e19e434986f880a70ad401780b906d60dc46838d25044a04eca5880bd180a014c68f409f856a00bc05c80bf1a5e356c1b194b1017a346460e8d4b044a04ec029c09f00a621dc243878e817f17ec3058777017218242b786f9296202f429980bf1a3e34a4402876f0a4a2dda05fc56f06c602fc6898d0b0ede2c5a05fc10f00e20ad401780b90ade089409d80bf0af2252450d81290526120c23340bf856a3514606876f013e014c43b88ed0f1d02f6304856f0bf61e9a04ec0510d3a1abc04e8281050a34946ab836306e2343c6ad82250dfe0ad46ad860b0bf61ddc6a986d10ede1a0c37288ed10a9027635780510c1617ec04e8bb7175e0a0c5cf82b506c60dc45ce8bbb044a1bfc5d987770ede23b433d409d80a2028405b822b0ae215d401f8061004a02bc04e8d5d05c6305a04ec0a1016e197401f82430ae215d41158061004a0a4443880af0d5e182c2fd809d18260a0c602836306e20e641f28c010eee3074604876f07c502763578051013a0b8c6ab409d814202dc32e803f048615c42ba822b00c200941488871013a0a840188051050602f41718d2a817b0e0419d836306e2041405e87a50fea0b8c68a813d1ac500c602880a1016e08ac19d85710aea3104018822f0d5e30ec1428b87007e018401280af017d08be0288c4118362e1c1428c3b296202fe1718bea806315bc0188c21056609e413b8c3b170e52c49fb8beb186e027c082868d04721f743d48367017d014605080b700a2094c11742a784c20d1a129cbdd248908be028822f04a60a9c5f88bf504ee1ad460d8b82854f014405080b701720cec04f8105059e04d463782bf196d094e11782b500a200c405080b701720cec15388770f4a415c7d3825318dd0a9e5fa8253859e04d2117c2b500a2028405b86d9045602e430585fb05b6094c11782cf0eee305c90f8c1c84a7014412982db182602e41678b1284a70b6c5f8415580160a7a09ac6b5270501462fd805106e2028405b822b0db204d4305825302aa30ec621826d187a1ddc7f6415586e20d8c11586d9026a0554153860b0bf61ddc188826d05b6304a188ca0905b61dbc60b42a785b6) (ReplayFast.packedGroup 6 0x4c223c0c78111bb1bbc07189ba919b54a4805948a85931e1c164444188c644fa164c517150a29d422088cd14be2a2421e8cb91142206c164887996722522164c87913da233452f82c911b921e6544873d10f2242c4668a5f151232e40e68cb5150e227c3e881cd1d2a106c53e87cb143523764668a5f151210f44cb85cf083a2a1c31783df049a1cf4808841b0e9e286c38987770c1e15fc066830912910b261fc82c90836286a466ca8916762fcc4f68ba511be23743c28a871b5a29ac30e873d121223325f9ca890f0a2d4c5434b3b974a1e1454387590c3a0fe45208bf313da173439f8421145e0fac101818115122b9c99b8b3b129215842b48a7d14d64b4c2f092e7205e06fc01e81591ce12cee10188dd11be56fc9688b3a97e729043c29295150d2fc60e690fe974b2a243c28a87132e1cf4229950c9213118c46e88df27da242459dca7d24be29aa164c0cd04022cec09981ad29ee080484782c896770604a7b80cd040244cc164cb3b05912e0e3488ade967704cc09793f7165b257c37c42c9a0d60b2245ec10f1db117c601d8092888329d445e8a51165a297c22085f112920c2459d89ed1512111c18b923308f62a1c1e985c9145d2cee52f8949088a2a2418b8b39a99a28122f8c4410be227b459bc201218117c65448b2d14be111418b9165140911065968a5f14822a2421f954108811266865849888831d0421f88dd11be25242e683c7088227b40e98181040242fca9590d901ba03bc53e95110dde17c499d889b14d61af441e85e1011e13ec27f84a1096e16b401285430d3e140c5178ca329922a1a596ccaf0f0a27b4543950115112b56067940e958b10fc12685cd2919275e21f824b0786555c40988190ffa439c8bf8646938b53dc8418b10937b0d441af92d8937341ac5884901a92a19e245eca75120229444cb89b914be2a241ef85cf088e093491992d9117a2a1a4dcc9970b9e1e1454389b929be212c41e8a8922aa063422f873d1ba61adc51749b9951226de5c189ec9217037c4a449019202242a486c0c52355242e5208997150e173c8828a889213081cace91e4914f081c453490194ea1e1448089b9137a271431786412036274c4eb8713078e110c5c2490194be29445208a890c5e1d04221901b0e2609349d148cd929215a4a0847df811e1f7a43ac6ef15710f2640683c885770aec15e82c11c250aee71d82bb1ea1105e5808e0e87530ea41d58416901b41b448747bfa1822032398c45d01ca486a1e4d399223e507458143538bbe08140c081bc8683189c48b40b180d216b430a902d01610cfe46688eb083a2342044c6f3067d005e00b808906820d4c10380ef170e04b41de86f70aa213bc2a985fd0b4e13142618c2d07ee4e2c0b58e7d079208ac8ca92de87930aa41638a0c877b0114a2a4353840e049c56294651c1e0b3c37b80ef28ca13bc2a984c3185a0fdc73e8a0c8257089c115812a8683005c103808901de2e1c39886f90de22404113908329ee0ef46e882cb024e0324a40919507924e140b3936b2ad22fec2fe860f07422c0c3bb83ed167a0d04a69834705aa38fc1a98e4087db289c1dfd4f114650ef604480170e621be43788901210653dc113820701de2e1c68b915517f60f240388127158a00fc165938510ea507421b916d080e4dac04285fd16061ddc3df83bd16722cb44d98b37231e2cea1dec3ed167a0d1c48483bd077d242673f82db1c7d1efe4848427150e266c53787bf14f124264c48a331462288c8c78a34920303bc5c382cf058e2484093822b22aa2fec1e44731840e1cc4093895d0df2383c37989f518360fdc13e47318e622fdc37c86f320ea096c9de8859055227d2398c0ef02590d1e1a3898e899b158c844401781de26dc00b41fb8ac6264200bc08901de2e1c68b8bf1002e16ec0c6854f0bfa183c30881fb174a10dc234878502ce199433b8731044e08b42668e931212240448693691215005e0778b8717e202240fb861121ea005c04b8130811303bc5c38201030254ac5f981f70c22153c0448bf10c22153c044936b1ba221d4095c2c705522302044c08927ce04ac9d9881c936f04c401d812e934734f432343bf877e0f441dd89a2877f2b541df89a4879303bc09680c9232a4894a4143bd87920f541de89b687932cb41e489b297f70bd412e855297f314847174bf7a6d614243514bf58b9e470a5f9c0ef0aa2154c30892c497e303bc01292251a224daa5f5c73f1b650e1e125838697bb176c0d6906497931c143a34bb983724b3a5dbc6612ac91a8e004801301b1015602a86a326c52ebe3b28414970f123c5c34ba9891a123c2a6800285530aa45d482a5056e3c8a5d4cf2f055e3c82154c2b1057a0aa25cecb9d1c420adc7194b9d85820ad47da4b9586520fca3c8c3270f212e363b292ee964f1534590d24525be153a58ed32104852c6e58d8b271642158c58e4b87891a153c0014b85849a4b625c1d4f9132d2dde5bb826d04d635ba5bbcd69050a386a5a2cd6b1c2e09cc7144b3d968a2cf47444b45a88e2cf61a8833d1d0d2c8e30793fd238d0ab615682a5056e0ad470f4b178ade54b20d7c1af28a62fca1acc5db06b12c56aae8ed296270a5c6648b0f816607da2c8c50927f90d663169183213e566a1a6c62d0b210d0e0c281c10b520ec21a0c3411d063e541a68f8c8683))) (q (ReplayFast.packedGroup 6 0x558284bc18f07651f8e3f18a08a1034f64adc83f6a0f72f345805067899612c2830c10101e9417e1619074a0b3285c2ac8a18a0af019c3c6502d8a3a299a813c51d140103061cf85be806700cc089851f2526030215cc033057214943c79061018101e649b898500f227fa7d3cfa7132d405601d94369fdb038c52e4f8d9f1a2ade21c844714ad269636d942892ef24cc4e0807b1349254e4a980df01ca25da4a9c95301c62ada7ebd53b14113ecea9d8a789f4f2674a9d899a9f2b29ec2498a709f2350644cc4f8d9492114c5324f6b8e2a297a37ecacf0df93d0602d8aba85d70bac55a4f3f8bbe06048ec4f278542406c3bb93d705513c8e0b392dd28853c864ae823f009206ea64bd3c1192e08fa781c4632a6930966128c369dfb081c8604ed582fe403a769c5db2306427caaf4ecd8a12538c48b454388ba03942a14ecb82864eca759c0c5201e05fc0c1890c999f329c6674e958406060489440ad815a07f23cec785143d139e3ce84e68473176c11c90f09d0f03340974e8588b644e22f6c56f0bd93a0e741895b00fa25ca741c07900ee2bc2740c50929c1393e24190c09c97200c8a64d45a06a3512720c463040e1efa71fc461090938ce230953490531d0c19688289c3f553444d4d0f9a1e505a6b0c6ef0ab6038c6b045438dde150a70ec18f282d386e395880a9c2f1cfc1e387509c270b8c9044dad811e13fa6b7c62f2aee222c8f792af0eed35a600180ef170d358e9e0823f0bb6325a6aec0d70c564a02434c1a910d1356e3158890849f43cc836417d849e05f41c74af982ca18ac57c4353ab1648fa025d22f00960d4a6acc73f078e411a6abd4890261353644d95109a934a7c27c4d45a632104a6a1d2791ebd16562ac85948ceb19d476a4cb1975232c21dfd4d3077d34fe09192c0900b0fac402484586d221123c7c5250f1d32ce1b5942e94bf0b2452f4ca78bb632ca301c603194d34ae2ea90d687a30f44ac04d25a82a545a68dc4472a811fde2db87f68d6f117c35b43738baa0dca24dc2b909353456114956682a30544a914d11a61e4f14084943e904b18942eb82cf058e1fa605494fe8ddb1d1468742398e1208e22f6cff529fd122640b889b00af431c2f6873d08861dfc1ef847b02ee18dc2ea91652a221bb416e92f510021ff43f4882510fe12ec02b91f52746135c33e8488838b074c31285d70c7615bc190818d08ca50540e289d18ece2742687c5b90e86496a1c2c6cd04f907160e287450709014e0c2805299cb1cb4a754cdd864e480a66dc15b09a5335e1a084c51085334e1908828999f330ca7042b3a4060aca287c6f10526143a272c63d0e8a1392665c5610dde47fa663c6ef0c91330e286937d093a056c9bb45578a0a155a159c181040242fc15941c5a06a071433c4cbb841e414263dcc7b2521155e2ab92309967058448a4cada06a48b2324c5590c924d72654cb6d002d32968c0917e99430c147d84649a532192264cc04d09f5325e8c1902697e32fc43294c89a1b232224dcd4f723ee26e264ac6270a6132361f384689913083c0c090bf1a2e000c897802502be0d4a643d1b9002d30e661c8378957b0c8486d83ad288226bc149907d1579258e14982910cf200943a2896299071ca48664c7f82be08ec1bb4c7b85c6208a639c0ef2a5531be1258c6d99da51647ac4c4b986e0eca620c53f0f5530f62978531093e499a0b6c62702d930ee28490fd04b6130c35a8738987346441bb4c378b7e41f4a734c33a64a16fa618c039017d30be21f83052319309e31391ee9847401c19a4c21831642ba606ceb71dc209cc6c64c0980763ce40694b0f9ba2257c5874bed988e313c16d8bec980b0b1c1de82ca98070b1ca4082ca97f718340fb4bf18c0207da573c7e315391fee96980f300491e9e077915484a30c242ea83df087e05dc39f959108f61e9c8238813102e1ff441e9101071e47d4998913104a219f43fd8c96937701e42af811c91f31bbc2ad88f88ff74c6c3fd48f99ab24942432c1db0426001a164c9bb11f221944f68caf14a2080c1648a750c461d645f88a410e7e1e1c54285cd084228bc1f58a8915ce4cdc2b38563129256f45354bf191f221945be89ec90cb1e14432450f8a1e1b7a432cbf112922a1c5fd8a4110ca2a225fdcbfb11f20fa422f848515122a1c22e8c0297f729445438a8908aa1e1c5fd4bf191f21e1c5428a87059229d4a268bf114d629442b193f1108e432c6028a41221e2a22602c7dd11f12fc65438c0514822fc45444c05950e1d6447c82c914ea188c15f8a8914d6115439e85d10f0e4f845424c0391f208445fdd23315092fce14291ae974b117c19088ad0e860ec25bfd3a1058d20160af880496fb080c7274b5da4324b8a47cc78711f12cee25f86f4936f0024a9849a38e7a114c90e48f98f0a2a1c4cb8a850b9e23e44db8a891346441452049a38b9e0b2459c8a2f1676268a4dbca89136e2a1259dc84b107a2a1c6e9873d151106561ea8194967306348aa84610d6d29f630786110821242689892f9229923e647c89090f0a2d724ddc785150d242648488f90f0a0b2453a861b22a62dfa485c2070881242647c878516f923e65288a8513a623e4520873f15ce446454448f9932e0b2453a862311f22a244f6873d121225242b3941092130b2453a93ed14fa114c8c448df8296) (q (ReplayFast.packedGroup 6 0x260c4ef89f117d31cf45f45145a28a2a3c8ccd4f91335451630e8ad1108e432c5abd48b133a45144a74b4195a2212c41e85cd05921ccc5a087151dce0a1496c8a3523322672551c3b907d60fa45518a93940e282c54989f8954706c44c0c9ef15162a8ca01496d96ae260497d896c836317349a992a1036237ee4f989e1220a27c20d8d3530b9a3a14425883d0e9e37ec38b81b114893a162e6864715a217ac2f48a451d0a2a3a878c36f06e20d8c89e90f0a81f007ca07541184da3622a07c0130016006c9f35407917a09e413b8d94a80b281c4fb89f907062822a01ca431dda27ba950ca2313be06c449d4b4185923fe4425883d16821d328a2c0770cb12fa65f48dd2a1f705dc0cb90fb228943f619692a08f3f1e7c87e868aa7f30cd474c53f187d6058c2ed832123c6014c1bb853318294f161bf93c506f54f9ea0a94208cb3173c0ba865926e9093e1b4824f0b1d4f161b49552a7430f844d44f0988be0f941d6c321075a3c2400c947a9e13436c14982910642274455e837706f205940ae872d1e112af686d82911852505411d823d031e2af29cdc3e508be0c8453e91e308ce14ac82d93fea71b374437c42e1802a0b825abc647108e03f486f94b916ad19ee06480c30cf646529c2c215260d4e0e60d901b06ea014a6facdf506fd46ce34684c5236512ae93684aa98df0c1c637538188ca50521f1c18104020f8a9bbc56327e1332e0718cca9987330ca704d419a8206ea5bfcb7f059d452e100957ca1db03bcac9500f860e0f2c76c4677989a48ca0d7c0830bb6403c0df866d0cee13243a381ae91b7236c8764d41837e178404a800d007e35023e2c22d0cca089c33b87c49953080c220468d8ade1a32643d38d0819061e64385bb030e32a2643c0ef217e321a48bc5ad122d218e8a58862a6c70fd41bd535da9ee12743da5355824a08729a2d06d059d495e232925685fb0bfc17e53438cbe08f449048fba0b623ea5f9c4bb00e2335435e8bf3124e120c6064bf397e612ea162c0a505894cc6389814b06fd41962ed9064a5a30f64a6c4cc3891e330a912cbc7199d479e5c392249ffb0f348f349b193623ff21e4c6250791499e1508f1a83eb01940fa450f8ed2143a6d6c5e11b5946963c3955497ef2fdc74f44ad8e4e12b286ac20524cd4056090901486b3445c1ac4be597ca00024b1c22b12c5335e2468cd6987b469461e4cc3994e330a663c61b198d01561398054835f00f40d74b7787a643525a2c20125a1192630d8648937341444dc48f981c623e2432c47310c902c62d980b0925b2ddc5a242a78c4a0a9a124c24912590e1e1e58386a64b0b7c12b818b249545ee284902522f647ba6d5cdab14014c861e38a0ea52b178494a44ad895a0d322a0c6ef0a8116662248598844b4e5425d8ff904494c6e066913e815b060405691bea3f703240454b638ac22d8a8d0c6f50df121362ae91a1109a47ea5edd42727ea29ecace8a708b33204c2cc80fd219617ac2f48bdaa61f266c97cd41913e14bde10691d0a5cf170c88252e58302450296ece8b1f9215e47e952cf8af23b72962c22b2602223a3fdc1812406248c3fd52bd879622cc362807b110e1f9c145411b861a046a47fc1db11fd356e38987151ab54ac62f09471011e40bc691890c9ab7356c1644af98e261c5457c82c883fb03bc83b85bb03f94abe4198f76a53319749a2529587ce06140af808d03814a4e949807900f62642611d15518454a4e0c8807700f14a363ab875f14a941960d49064a51335845404b418e2a2d02940c99b04a229123c0c73d0f0148b6031901ea19318849164655a192195484b527982b244aa7afc0df1c9121b631d8b0b1ebe13ac4365277838e297242dc19110b549ae02d899e8957033c25552678bbe4a5a883c9df0782278270eca33078229124d1c75f134522f66c691071dc11fb66c888bd1c050b4e16987ec954f501c70e47ed8fda2a9a853d0a72081479e39f91e6a43311cc90c5263a14e340292dc93b046e25221a0c34114f149262518d0ea48f14340638c94a47b116ca1252379b1a3b7426e8ee0a4633c3477381151b3148b63118a74a43f26d4517521d884e28d26b2c10d0226359290dc1111bdd1a7642d869ca433266c4328982a41f1c4c38a954f129147e68fc8552a3ff1b1452c51f98aa2169c2fe8652a3db467400389dca21f132c36640c1873a030209bc15d026d2dae2ad856716d514060909236866308ac280920f221e11a20a2c145066146e60c391b8a3b30034198421f89b6087a8ebc5b1038147263829402a3870b0c5804c3f8cba197c61f825aa1034d640268371285a420274fc0091d3d46be150829aa35b049c9af51ab81520b0c981505580be41528cfc2a101a146464bc807b16bd46363009200a2ff420c395929ca2eb090411f865f264121ce2ff8872a27f18049584bad8a4e2eb289cc50921f944ce12c82570cba002412143c98bae0f22894d129141144c63139018a253092c52251278e161d1a0aad41d02aa300a88fc1b5034a16fa388c3630e214456009800b012d1a1e836868720d508861108a62a1ff43fc1848305126d443e1489216a20718ac18850ff93fa0c1c4a050f59ed6298a14cc2a10531436631f9546a1af485c0ff50cd8d621bd20fac0af03ea03fa863c65d0de9427e35486930d99426e4af86d9159e) (ReplayFast.packedGroup 6 0xc1c95e444f8c3656da0a8c7870f0a0542199c9852832276a0cad1d9066505460a8844f118a0fac1f28dab067206544cd8a09148a2a3c7259240867322fc503419582a2113c46283e5032a0ce46d58207077218743ac859f22de22ec5058ae1059217549b9918f26ba28048c4856314063f044ff4759889e1d640a888c507ca065419c8dab040e0fac1dc8f531316232452385d526a620e4a9d86c5059228ec9ae918f147a434e8c48fc1147d3d4e46283e5089e065419c82071ad2463c23f8f529faf2a0c7e0c0ef1eab479c8764f539a2a47945a5c22b1eaa3d4a441c5cd133a3e9c920883926ba226c36289930ffe26448c48883132a05cc8764339918a0f941f5844f02a21f8c19c899b15162914547913b13e10ce61f283eb117e0f9430e8b4b067227844428a4686730ce455189f296970fac4ce950113052316227819507722d2c1f98fc1040e118c9f690d3118a2a2c5188a8d133229fc38b85d5286523164628a8f15021cf42299189263629e2462c0030c3a10844628a35145a479439e925f23f628a27e0cb4b089e3f045458a31151a26644f78dd317c221fa7e0cfc113364be45474fc18c3a108451a888513bd2d2e227819502a20fa40108b4b144610845224b4b87d236ac89283b916962a2c5188fc115192d2e2e68fd7151e2d2c5374fd78b9a1d642108a35239628a2227c15113f6113c1f583e51fad463e11d80c9059d113e0a88a5302a229546cd8151144a06541dc83e9004228dc525873f2786158c4e28a4c832b1e1c227819502a227e44fd83e513ee10843c28a08889f06545039199032a1e140a889fb1412282c227918ea3331e140ca815122df44941f58984a28b2534210893ea24b27ec504842113ed44661838dc8832b1e140ca442d929e267421689f2a217092c52350f1aa76253a0cac78703293f5e4c68a5514ae2a8c51b4fc1889e4c4c2cb93269b572fcc2298a469b37263452b8be914490c565478a4514660c544cd4925933a173c997934c832b36ac1f28151124a0fa41f2819508c645120cac3e50772065473283071f822a3c2298d9a9f8318742109153146939964a784531cc906561f483e5131a24fc52a8a57032a2892438c307049621c26d5c1511b56252c521896104960c1c23f88719eb621c417a82df1f023f041778e569b5711fc0a88dab1fae0fac183875b8eb624ba7ebd0c317e63f5a861c30712793f5e1dc83071ccb25344a79167127536ae0a88dab1c9f291451b92ff148d36ae5f98d9b89063b6a5f9c44b08b2295a4b0ca430896294a492ca8b14a6108451848bf951a2a2c5218aa3133122f645e94071b0e0a14756485793ee281c500941313fd203e1b78b02901339b41368e7282a31e140a8442d80ee10b23f2c45d2a751d76505893713b64ba4504442d860e037c6c6842d1c911d6e4a6893d1546253a360ca332a7628d22cfcfd7141505463c381508863258407a442da8de51d2144c25904ae19a40c5c015066905460a8818b195e26645468a8b140e2a8c7278a42832b173ca6f884b22021f9442390cb0eae0ee41838077032a066c1ad859f05121de417991188317054465783f907720a842398bf321860f940c588e91412266c4768a45268e173422c914d0ffa1ffc218887f113620247ff8751247e19f4360875d0eb6215a0c5c48317e6054486183e5085a173ca6f884b22020fe4884942502e633fc0c5442d995e0b163f8898a831744242d5846126da0f9419d83f907720a84239842d059243c40c589250589062e39e85cf221216ec2d885ab22161d5c30e8461282a0fe40c588bf1cca24dc86c9337114e2c448fd8daa83171cf4884818b26ca1874551893d1b36229c8fd8a3f24be28ea216c73d0b9e187438a83af1ca610b468294dd0da21474342930d101d374e39e8dd2a15718744c485cd21564eba5f9c15108c2282c86183e5264a291c657899d0b9e2a3c568884b107a44045f950c3995e393c1f943af8e7a1d5c1d74b41951e27c44cd913b14890ebe38a83af120d2a9e52383831469139e4c08a06836306c454c941e836306c401089c509cd19ee2e6923c82a3430c0a88a07077226041f292a082a3120c1fc9425218619640a883e50cf627cc4c189e11547453422c87ff1136485233dc61d2a0219ea4d4d48b10063bb233dca47133a4dd48b78eec8cb32a3c8cc89f082a32a8c4e290c307e611fca0a84830772187432c89f31306277c45b89e90b9a1cf43ab81510e2e4f0c89282c90ac6156437589e713d64ae48fd8aa7072e29f232cc61d2a0226743e08a710c3a23dc4ce8a3513524dd432c87171682052c42580710bb220f409881330e9a19ec35e806909fd430e55183eb004227148618a0707d22a641f583b9283f282c50489f722cf173499350c387d226041f483eb0772139e27389df13e2279c4f493532861139e8618a33148a4d1c53784e729d1430ea1f87572186288c2e6941ea187430c3a0889b0ffe459aa1fca47146a29c453d873f2863158c9e1542f941626144ed913b13f12a8e5518a071546120c1fc9425941639945abd23314112a8e551914507ca2d5c4c049098baa24225abcaa3228a0f941dc85cd28062b4442390cb16ae27cca10d10513c1500e522894d151e24244cd4b578c3a2d5a8a2c3b9228a4a864cc8a3113de2a2c54685d5283d45161dc914513e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c470e89a913ee27e433d8a0a955b117422989e288a327cc2288a56869f2ab41a74cf3815a054471941d783ae0a445d74cef82ea2a5480647c98f92260a1e0c3c107ae27e211bc9df046e260a4e6c99d046e28d2191c57503120c8c625497f879a291a3e6ca57133a27344f947a588ae0d462e687a50f9a212ca7291fc869f277c518897f14690cf6747834f06a20cf473b4ce781be038c4f54ccf9b9e0d146cf400f803a003c069944e98db176c8419399283a557a62cd39926f20b3a5e1c1852b120c8486d869f190631fc4b140ad8f0a02b25aec5d516b92dd61f0926f19fd2d761ec932696a70f2c459953b16e92ce681982c8862b0c5452a46fd8dfa0a7a573d06b0a552af653e852a955b288c22d89de955740d4421802508220cbc6a24aa982b60522553c48d091e000c83c854e8cef085433b4a9b8b9a48cc22e942093032a9c4b6d23312da1164511496d95a20e0c425898b107a374a492ca57084228d235bd10722cd112e1bf814306f10e061c08a5708ba2a6a08ed25b125d02b608e8a090f0e04742258a0b015a281c35b8203130a173ca6f884b107a18748a98dd313f62ce44fb46b7823a281c505950113b5112e3c3811d141627e422c81e682ab055449044318f7e080c497442d82b20c8c2f2411d8f0e04720bdd331261104760bd80ad02a210b410a846308621adc225811d133601dc18383e11b823ebc2298fb114aa159c8aa8a790fc349b4566444b842a118c4cc8077060e0f846e08faf08a6294c8aa8b3900ba2b345188ce7007e3a241ad8f24823b10c4056842d02a205ec10a84630c3a3e6c08e86b7031a332c30e844b0b9e537c425883d0e7a454c1f087c1120e233c6cd8a4f14960b249a186ed282d112e8a9898c823b085435b91551672037422585cf29be214c3d8884b107a211c86580770c3a0c1c66587e1023a159c9288dd30dd628b4514888b14551ade4a6894b125e18745689153109624fc41e8b391ba624ea218c42d02a226744a78a8f151a173c18394df109620f488083e119fe49bc3b78fb4885b05ec2168bbd015a080c21889ef116e27c430e8ad10b9a454c424884b13c640ac41e838f10e2277a218c0ad040610c40c286b711de2a2ca5c8b5d108e29e48228ff914de333c16446b78d6e117439e930515351ade0a8845f2a02117418380df1f5e395c1eb86b7146121c61eb911c8ebb33cc6788c368eb733bc6768c36886324d44a69501129510b654680ad040627cc4a780df060e2a3c30e88f702f605441c08ad10b9a295c424884b205620f41c78a3507ae1c5c6778e551de23ee43a7843114e21ccc39d94c0871f054422f90fd075a0c8455e8c39059105ee3c380ad02f6085419c842d071e291c861898b1c9e173ca6f884721960544230932524660f8492882f31eb10e3e0bd8339085a1fc41c7442d9336173ca01438f929e2a3c30e892482f702b410189810b9a37ec0bd845d08ae291a056c151071e10b4056848508c61d744c2442d8f0e0e3c0a88e47085a1d6c0a887bf07c225b23dfc93f126a25344a58b53129d10b6216838e8eb70e3c056899b133a266430e842d131a22144c18441089726241eb90aa885b0544a90438f8f0e0e3c503838f015a261450489f91786282a1c7c38f085a393c521442d815a0544807875a871f05440568339090a10dc2308659246610b2056c0ad02a2121421b878703cf281c5049233141502b63c380ad02a2079c2318ca90f7d079e056838f089610dc54d8a9d086e2a6c0c2815110e227bc4a58a8d039a485406f889f0fa2079c2cb8a9f1462474416489b51c96052c36281bf0bc229b254fc3d7264d21c60a8861d10e20e044f995b70ace15842b489e913d6279c7e08f1f204a50a416548718b9a10dc0c2894f10e2474416489b51c96052c36281bf0bc2250a54dca5714a648cc52a444b88962a6c54ec9f1129a51245474a9b953627bc97f89f29537073454d894b119a2a3254dc61d18e210844428a3490e324ec1eb8e6488970e3c52989e314aa2b4442390cb2916295a056c78715360e3c0a880ad15ce06045038a09126e27ec210861d13ee4b9463882c9086e282cadb89b50ad2052c4ff902f1a8102b654d838f02a2112c51b8a4313c20604522861d0b9a232449e88cb10e202b40df843702964d4c523940b2b6e26d451e85690592330c51d48718c3a178451d85692b6e291a225c3cb1536054422589f1129a44a431f8307257a2a74537444b82a20e3c54d8a9f07962aa42258437266a0c1c1258c6d257a176c2f082c92a7629c2225c44b10e12aa649a91451276112c97290f105912a7e1e5893f13c60c1c125863f257a292c54ec5e118d92a6e1c7815103b611c424249a987ae0f2c511496d860e3b621c7c1512a4232bc0a88787090a10dc1c7896d153e2a749198a9a92db05446578787071e121421b896d15562aa49198aac92db05444b685db0ade0f2c62c93b6871f2a4c0a88485086e05ee2738e85108e1ff4865817b148a522c523417ba6a605ec1e5931522160e3a4b6c1512a4225b41648caf02a2121421b878713e627c4549953b079627824b6ccaf02a21e1c242843715260b242e384e712da26a4919900f148d26a64a789a912793f06817946320493d4e845935e92db18644b64e4b8e7a1c54824921495c351141bc48c58c364bb245fc24b0eb3) (ReplayFast.packedGroup 6 0x46e05d82c902363fe44238849205608dc08e94b91399046e1f480bb05921db47fc8849205642ec399871510fa2ca40a584910e2a187408d87570ee20af416082b7055e0aac79991ab1f15046e4a78a0b146a0f5c1868fb8817702ec1f2811b02f63c0c11980ad804218740564233823600844fa80bb02f60f9478192f708be0c848f1838106ee052c4ee93a1130d05ee08d80bb0c3a00840bd92fd1442454c508417b823602ec30e80210c8202b41f2802108be4fc4a79411b81760f941198f0302f608cc05d802125fa063423183e50702180431581ff01ba108c49f89fb023629321c0c1b111f651020bdc233017632a401092fd07ca2b44425883d2202108c49f89fb131a05ec5ba423381760e0411992f708a10e0605d823307ca0e04218c641042a19dc24284370f990e0605d823307ca1db43208191030a4504218835188460e044f1423388be478c1908c2921b60f9401093f1198a15bc0d8837702ca0d449cd84e7046640a2273cb551c1d11563ab859486a3117c1f2864129e502ee01080bb06a228442108a0c86a302ec1a8802113ba5404510444d9db20a146c84351804232bc5068a2117d2261a05dc0bb048310ac2118a2481770d4405d80212182117c64b823f0482002432e825b090614d205dc3512182120c05d4417885627da1c7c0af25be40a430a40bb86a2455477e845f004202ec70782a925823c5402185351229035e2b7862b019653b205dc02101ae10ac4fb893b14560c342b380bb1c4d0d4621586b714690cce70787c70551093e24e84f883f70dac12741f5882e0aa20d8d05b121d061e8c18aee815b284405689dc82a30584a5b40ad910a2882010c1f50f0a1e1c54581f50f0e05445468757015a061c48589ef0362294c7c881f50f0e054454680ad030e242c4f787570362294c22a9241113240ac106802123a229b43da82c91eee29da0d8c1f50f0e2a3439e80ad0362061c48589ef11ce1f744cc845d02ea488480688330bd60e3a0a8c1f50f0e1e1419c81f503f633cc3c380ad02a2061c4b08a43151a081c909889b107a56fc9728b53140d07ee0fa87870f0a139a0fac187015a1e140a88351040e110467981af03ea2a3c52a85cd2482226c44f87ff21ce07ec53787b521ee29e20fdca452b7e266c8a68a0883eb0d4467980ad02a2081c0c38441035e18740fa844d0f6a07ec2e7867b0eae0ccc909874102ee2a8c44d9337107a44041e68f1319aa052c0cc84df13fd19ee1a880ad030e33cc10384410c3a07d422687b503f6291c53d8a71079a158c5f586c5141507ee4ce898d03f656da226c35119e602b40a88207030e11040d7918f1ad22604226867b0d0e0b243d288c9147a4d4c86947a58eae173c30e92130e822a8c44d933711762804789855902ba280c9548f548d0f1a1c4fc83e12a751a1e3ab85cf0c3a1d0434393368cf7173c1a88cf3015a081c4c08187088206bc8c78a4714f623cc505910b1ffa200487394271fad11360fa835119e602b4103818708821e140d7899d131626344c287570e7a0f2c44141f586a233cc0568151040e061c22081af2a6a56fc97281f512da0b221a8c7a5015a1e1433d8a5513e207340c38351151e1cf4a068455113e33bc873899b041a00848e88a6f05921ed4574856314f10d463d287850cf627c452a818702a22914226888d06a2266a33dc0ad0f4a26a4106867a935305443d295210cf6223605687850f4a008442bca0913e229144468a6e8f4b215c3d2845188a22ab4919445188a21f324c0c0ad019a04cca7b8e87059613cc59647a58f4a02b442b8187041a00848e88c710f6a0b2421b896d8b86187438a896d0eae1cf4725921518d64cdc44c902b0af61364816496d94e23d3453d48578c3a061c3c380ad02a21e943ee845f06423c2485090db14fa0b244e98ff9109240ac3cf8ba9071d1e9642b8a9b0f4921c622e845913c107ee0fd89928f4b061c0a889f3148e1e944ce4857830e02b41068c71086e48cc42b4687a426226c41e889920561c54635857b23be409a0fac0cd162253dc743868720d60b2c0fa914090af02b4010875b941627cc523888d14e11adea8089de8cf733cc3c28658866728ec51e85cd26a64f820f3c181256d061e3c381870f0a2a2c5038a3107ae2a340d8932708a611745298cf313dd06c605685d50ba226640108a6c83373dc47dc826104d609b47a28dd928ca3f920c3c0ad02a206c472081e703621e140c38659124a066c19989fa83cf06c43c2818719e619ec0f389db08ba282a33dc78519e619640cdcad1108e432c0cd8a3513be4d244c4419b95a2212c880883d109240ac2e6861d02a221c41eb8717139a267493792711de21d3c3a682c90336052c538873b0d7a01c414285d9124e2cf41d2875a83631e140c381b1062a25b449241b18f0a061c67989810cb106be6d58bf3146d061e42b81b1015a08340a88485086e00843c2867b0592176c35b863f030e06046b49297217e06ba35bc9f113be1adc4f94857815a08340a8848508be10dc4e280210f0a215c946923f113e439c4d48a3314524ddc51549a9a51a26a4504842113f526a62e683d7153e20e43628a6e90af2494547467b815a08340a88485086e2714010878510ae19ec5198a2919f228aa33dc67b0b862a7c38d8a6f1e9a29e233dca71282629ea0d8c1db0f0a)) (q (ReplayFast.packedGroup 6 0x283c8aa8cdb01ba4ea450c8f1b0ac2114423d8503888e28821abc1d30bb6173449c863f0ade0e0c50f876519461a346ae85031432158418f8847109620ac41e8ef30e26163487781ab035228541ab8bd3020654ba32cc203015a261c507939f213a28522aac76525c112b650d84ad0aaa414410489388aab15548f695828aab2774ac18a1b095a24e410789871436467451084c7a942519c44d871322022cc484644ad898e27742aa9583040a4344265862503024acc8ce85d72b0a1a040b184ac8aab28844c3919d0f0e284c29ac3df293d139e70f8cd0898f560c231c463144112b62138a0c88c74674a5084491142206ca6689f488a3204c40c882b21ce2b62218c2c91425107e27584f10b7d100615482c714250f561b3931c876b0f544fb43b18c5a521a036c06d01810afe1159318853b104c1c88bae843f10645084161883e1094524414d818a14342bf407f8e8a19a433381850bb6445c2b7807f06b2058410f83b507660afc98f814d0552100c14e42bf830a15bc2ed821f04aa2aca10fc74520fa3094559416180fe0d643a281850bb615bc1f4816120fa1abc1cc83930c0a181c2088ae5190a1d744ab8b191a71058603f83590bb615bc0c284e50cda19ac334866702c218ec4b389f5160e1f6c0d98b4d142a287450c855d18c905862b785db030a4c7c3a285bf0d661be203fc7450cda19ac334865d030a176c88b862d0ade01fc80d858d2abe1ddc0ad945f0c0a567c8f8907d098e421c1d994bb28da0b3a03fc0210bb615bc0c284e50cd219740b09117057e16cc1d89081059e10041c9843100fe2c1c22884ff043d11462ed856f030a1394336866b0cd2199c32e8161169a087a218c40107260b3c60180a90b66176c2b7818509ca1d14336866b0cd2199c22886bb169a055466d843088a30b3c05485b30bb615bc0c284e50cda19ac6e88cdb004a1144043806e88030b3c60180a90c0e16cc31f85db0ade0614272866d0cd61004554802508a21b246d6808727a51146336866b004a0b3c2d9865d08621bdc3ed821f00de06cc6248c5105b62fba10fc63f054215dc03f821f01f510c6336866b004a18fc150865d0aee10c403f80fb160e087e09180cd096231946308c45043e2e2a218c5b300de06cc55244018042199c3ca815487630afc31f80210e8a19ac334865d02c2061488b8401076211b46018cdb12c5100615f86050cd6199c32e8161222e10041d08155281e465a200c745030a0ed415f8021222e2f5460142bf82c215bc2ed81850e8a16fc263866d0cd6199c15f82cf058e02a40128cdb27c90f564fe841913f50afe88b862d18d90aee15d8105021a38c215dce5f022637c20b0c5db0c5a4de49cc82cf02c212b431684010ade06142ed80bb057e2b7c1f4939926f2329c88b878306a20aec1ea89fd084a0e021eac381084a47fa1a8ca1313ea287450b8a2106a228521c0c9f7146228d45158a2714520d4630d85632a490afe316818501760ee40b0858d0e2618b42ed939926f210046538351178a0afa1a8c62d18b10afe31e863b1636285c5108a1d0c361cf4854423394ca11744f240ad815a008408d823307ca1e1450f8a33083e2952119c785046508de94282a5162908ce08d80ad04660b2430c8a5522a62a3a119c11b015a29541198237057e046c0568a55151e3c0c98742bf823602b452a8233046e266c504894d00ee008450f830d07c23704a379185173908de05688ef11d6176c97b8e95153908ce52a8021143e107c519415192ba08fc886804502a108c6241811d823a0ac415e8ee2823b3a8415b8eae82371e14056811b1dfa047432c4151855a04a478a8c0d056a24b208ec7dd02370084320811b25fa04749c2845f07ca0c844d791e3185242846629117030a0b2483e85c30c323fe4424902b270630e208ec11b00424bf432093850042046c97e80ad08be436c1f290a1240a0c848a88b2b14fa15549f882c9151e253454086191995046e3c280ad146625345478021143e2824118830d0236266c03b83d5023a46ec4ae84831b8104760568a8f0236430432c411b804202b450f894d14120c34519823107d2046c01083d70e7a45248dd8d630591046e0108a1f146628241188f2107ae3a9205dc5db02a102b608d8233017604741f28f03015a008423987dd135904760108233141a04742108a10823b08cc01080bb141a0b2408e8987163e1c72119c0bb059208cc38a85c31ff2211c42590cb107a108c52b875725e508ce11980bb059208dc38a802108be0f9485090db01760b242e1861d1ff221248158f15064230e408d876d10fa052c45686610e06306211bc2c90e2a08dc3ab82c90e2a170c7fc884710961cf4865883d245508de4ce942b10f908ce08d80bb07d20afc08e820d090a10dc164817b0b86108c52589fb0d8a392a08ec7dd0237047405d8021023611cc5be89ac82f7108c52b411d82f602ec1648ff91096440441e811d02362df4211898d13f61c545ba417b823a108c49f411d82362df405d82c90b86187401092fd22aa03747fc88491096214c81590bb107a1ec408e89cd0eae1c5443e877108560b0415b8989022e064c96c411b8042046c4ee8939144202ec59c411b8c8205ec10a811b260e0f94218417b830a02ec164871501760b2408d876d0c8221f40a5817b06a21efa0bdc3e51749) (q (ReplayFast.packedGroup 6 0x4400c80230ce2007c14f8afd154d0046008801f00462f1c06982ac8047008c3c484b507a2008c00c80030c7a122c008848f091a007c2eb8b0b186a1894ad1905128fa0db41ba854f042607ac0f88bff16fe4c8a25ac8ef096a2e1c06e8ba90dd635a400c88f7116e4944224889f0fa248cc82088e72b4622aa25ac02311a50f46633878900470f4401180212792239c00c848b2b6612d21e8c0190006122c3159018804702b401088cb0cb200640018011091a007c9e480d1181641dc45588b7227623da00cc3d118ce198c0018ba90dd61bdc947866b0022008c00f801911ae236447b8e710cef494441a8f7687a3239c33b83d111a623bcad788f68cef19dc473467b8e923f4a33bc66b015a0b2447b92e7119519ae1e888ee8cb30084001848f091a2c9c15643d18f060f440088023003e006447b8e71116e239c3c288d3218a1bac5d44555903645921e8c78507a21e0c47343d18022008c00f801911ee39c430c85cd11a6000c7fc88931096214c467883d10360f4446385c911960f1c221890308f622ac63983091149140e2928a7489ab13646ef44b58ce2007c14d82cc855b0ab4165c2cb00e512b67c08f5b05ce395a231c2c308190b3616684519c1a01ca218c431088a2d6a218cab1088e2aba1f1c81721c10f4639e912c86a3170c30c89030c8d0bbe2e18899113640ac41e89bd1665077e39e88332056432c44081df0772241a0efcc4d242901ce0398a130a06077a039c1df00e60bbc4ee820714423fec510845903bd0bbe510845d03bd08461fc847083bf077c3c38a1d0f0a0d4450f41df9426077c50e919d095a2884108953a843f0f1487241df83be1904509807305de28441a88a1f1442087c4ee88ff0eca084412685cd00e620ec96c86bd0e26458450b90590ac61f7c50a421f943e1d9403981d3043e26ac1e8915508ca03bc091841320b24b7c2bf43d194421cf4126898727461c4c50788b91206285c1ddc61b275d0d469198a2085df284c10882ef0b9a230c4608a21049a4904976883b25b2227430b85e70c36186435e8713105a285c50d86f921de1ddc3758a15096a14ec5918a1883bf077c51042ef883a287a0efca1300e60eec17789dd03be261c5d0821e83bf173c18f884710a61ff4865881b06a2077c5079257248228421a8c77d0efe1d5c3af8741143e28442e48a0e83bf05dc1e281df25e90bbe3208a1303b60d444c382170b9e450c54a831f113e211c3be929101ba1bac26a82ef1432154496f8ece86a30eec1a89233143d0d465098641222e286c57490c5108e1bac94880dd09aa2864277891906a10eee5098a0d0776283c1e889dd0b9a166418f884718f644421e8c73d261601cc10f89870b9e0c7c20c88471422432c8aa95112b2d0eee50680730e820f441dd898707c627749e1821e87c728343a08ff729d227d210fc2011355071e30e940880e70f8c50e8073038e283c0568219043e286c5098431143e10745088451144110c6510893907c628740e38a0f015a284c18480730432087c50d8ff910a6206c30c9153088e284423d813d0b9228320e3c07307c628742e68939038e277410c90df01fa211ca6f879c838f0f8c50e8073043e286c7fc8853103624e40e380e1878e50ea039c3e3143a17340708537127210c450b861b0ace4eac423884b219620f48808463142602b45078a21236e4c5450889dd195e44244c38173273e4b547ff8cd5097619f40398459273a349a231c3e3143a24e42188a170ace17349d5884714424ed4508846329722772231c3e3143a24e48608d1b141d10c61f1843108e61e2449c83e3143a118c50a9045108e15a4070862f2aee28848f780471a364ed4a5c92c1141e28448aa89dc88c70f8c23980e10f1218bc8bd443187c628740708a13015a283c2318a152b32287c5108e8108b210c4a9d83cb13e9118e1f18a1d142624e42b4879d142602b450785cd272e212c41e88b313e90f8eac18a21269e0f8c4ee919d095a11462138a0d088e495c990953a87c7118c49c421187ba27d20e3ca130406071a070c0e11441071e10f89ac81c3286449c80e30dde038450e85610a7e24a2070c93901c2261c37780e3233a1d5c0e3855f21a2081410889dd14261124889820ba0164aea0e3d19d0eae24e407089870416434410289dd0e6216740e3420b92721bbc071873d1571038607186ef08a2287407089dd07c615542af820a8aab038c3778451143a03844ee83e30aaa2ae4105d0d10416284c78d844707be3cd22aac0e30dde114450e80e113ba0f8c2cd87410fea283c2238453031a284c508820b221111462b085cf0a7e43721f1c5e90eae46746658a1c81c31bbc0708175143a071c3ab919c870715842238ccb0bd2179c3fa859b24a90d5e10083e303e6479210fca1d1272087c1ab8a13043a445c50f8383083a495c5084383943a087c49c8357043a445c50f861d1426283c4eb89f486af080c0568659130e283c50b8f6d13e9087e50e85cd127228341ab8a1725c6212c41e9101043e080c0568987141e065c1c1939f1de6052c50f8b2f1429087e50e893906ae285c9718853103628345098451043e284c2aa8427143d155623281d30c7e15bc316855488a3283450983d3141e3c6c8de4357941a24e450e862b0cb2284c10e8ed3043e329c49c865914260f4c46088c306ae) (ReplayFast.packedGroup 6 0x7f41f287870102266404581c701ae27bc50383e102ea1cf4010807324fe476c5298a6d08be0c8448990a121b645441648b2b1e2a1ce4310823914fe0adc7db40d783fa1e1c040820708820ce2001c00301ad0afe00182be8fbb000c5e147db80062aaa3e6c00323651f2600194ba8f8f000c48047c580064ea23e0c00327cd1efe00192c48f6b000c3fd4655800619523d2c00324910cc600183308f3b000c84b479b800643623cac00321ad1df60018d0e8ef3000c6a24771800632b2376c0030dd91d760018d56838b000c0e247538006258a398c00312191c76001879a8df7000c5d546bf80062d1235dc00325511ade0018b428d4f000ca59468d8006485a343c0031a4919ee00187f68cf3000c9f7467180062d32336c0030d4d15f6001857c8cd7000c3a9466380061afa242c0032329063e001818e88ff000c93944618006210a20bc00323c9101600191c687d7000c89743e98006455a1d7c00322b10d5e0018c8e862b000c81a42ef8006223a159c003206d0a8e0018678804b000c01241fd8f0e28c40e38021085601ca0e3c787151505ee0bd8081004201cc05681c703fa1184120831483fb081c04080ad1151071e00180ad02f6081c2e6823f01160a8c0fe84850772071c52288c9147e47943778af91a09071e001817b040e08fc04582a3090a0ee40568d1503fa173439e82b305de071c90a953b11360b2441e935725b22be48f288bb1696505448842ef847e116404542c5a42a200c7fe42b3804201cc504912908b20bfc7ad42a3854602b439e843708c24a343bd889b0ffe0acc52291291ff90ace230928d054602b401080730566108c51b42b3886e1cf43bd889b0ffe0084039914d084627ea151c0811336020405682c4832f000c315856f2a0505ee040823f011605ec05687c882f708fc045817b032e1fc405689e0832f08fca7c808a82f702040568b4081172a3c3c38a8d010226740cb82a3015a008403989f3148e0f34045846102f5022e0018207015a4d4c479861d23ca07f457c80cb150642a42ae808b14e10a8e00180ad0c3a173409589f3148e28d4492820729921184453888923ca2a0c8738bda832f18749ba884b2202076c04080ad148e065c8d8814b05924df453887c1285d08fe53d8a79047e1e1c53b423f847e02b451e8aa3140108fe040899284730f841d7420daa7629ba0f3c6212939077e1e6953a810319ac040802100e6077c1f5841683bf083462681df0cd602043c3823914160b2490a8a0705de27da0efc00301021e1c11c8a0b047e19ac164862103ce08340108073100a31c495884371ab634240ef89b50af6052c24881bb0a5e020c21180c5004a1a7c4fd4239847e000c0f38ca70bb61e1c3c28081041a008403982a31d6603141f583e9192e08e48c3813106ae1f8c54c82b308fe218a159c2a9080a3d2211cc00307d20fac0f3862b0f0e1e1404081ad034e44bc11c8aa9240607543f142a38006079c3158ca70bb615bc3c3878501020834010807302660a8c1f583e9035a325c879823928ba4b0c96482b30fc63b345e28bb8854708340f38133010604bc653802100e6198c1518003015e3b54011466b8f0a020450441e783ce0fa41f587870f0a0204a0241e7841a12140f3878505920834010918b0f0e020421b8a0912da281a331c5db041a0084790880502c64f14396824283cf1e1404081e707d6008403984171411079e00187870f0a020410680211176462c5048a071402079c4ff80ad13b6158c2e589f91416116c3a081c68c630a947c9447d9fa219ec7da447188e20ac415e8fd088e33d4415b8f2c885b3f441608e2885370abc7c14151855e0adc7c2408182a20fa40c287870f0a08340108471085a198c40292f7053618c4121869301021974a3082ad0d46036412d80a7015611f42d2861511e216bc37d44718fba0542216c00302a20fa43c280210cc6201497b829b0f8a090c34980810cba197c33082ad085a1be44868bf70de90546106802102a231c440283eb0536090c349865d0cbe19ac001822708e22d148d0466b800608340a88c7107d60a6c113869f0042201412186932266249c897808f195e197c32e869720b6561c21b878505921be437a8b6d0b4e16ec0df814b0eb626d442b4151841a008403981510cc6008411880728cc708340108f2105351966a3085a4870b00840fa80728537198c14d808f0cb21994336822907090a6e33182c70152008414d86dd0db2083409886f91992457465792b9205e03fa331c0211c1e01ca32cc08f0042196400d82c705361b647164659800644bc2fac0a9058d15c62dd85ab09f112d616682cf0535123e215842514c5067e19d8e7d1d32050c0b3819f1cf90d7600185b70b620194421904b0049067e0cf835c891b33d440f8c2a82372a6408d8854891700845804451847e23421e8c22b044e513c22842c7858e0aa4039423f804201cc1158227055108962ff936e8047000c1159300803f08fc02282ac8033424ca2f870f0eed00460bb83cd0449000e00c80230c5a000c31e848b0ae212343c180110f0a2ea447386eb0b9a007c30d83d111fe016c32385db108e162c865819f0b7e1cec24785f50ef223da247c0230f061e1447385cd003e186c1e88647108e03f45c380dd254a078c222891a87a300446b488b6803f008c5e388d88023)))) (q (q (ReplayFast.packedGroup 6 0x4ae43da86f7141231bc0d68c0c809708148288a7914de012c02c856522523dd22e2ca8f08e62954a1484691972106478f8899146629bc81585c511e1188e2fb899b0bbe08140c08bf08bef0c241ef901114aa09448aa8a4483bb174439e87570c6e188c2b68f771066432c2fb883703ba4852574caa913052b964a18937129e25342e886c50eae20e2570cfb314f508361068a7095ab2b547e644399af204346e04103820610e256cc3f706420fd256bcad7056e0af46ce4ad79b960ac46d24ad5857a3caa561caf10aca2bca55cce0f0666556c023913090ab084c32bc7252a9d0c6e6c48d8d04c2361a147ce39056e389a111c22b159e374414f85510a9a50d4a1c806907d22c2a0abc0af111e2152002d06902ae0a3c18d80050cae088a033c0a500ce009248ec46108291aa6354891d004d2ace4548614956335546a98614955f2e6c5cc86148b5316a463e4aad8b46475a354c91d1ac9035e35480d69557109c4c44aa987be27c44f989db154f45cc85295aa954b469465d878313b627cc4f689f107ba111ca9d416182c2289420d8a26953b1a3c56f4a9b80ba48b22c9c0fd108e1f3c41694270b26481a54ccd371a7216fa0a2c18d02891c3e387876a952b09b478c4a4d8996025a4b9c94912e6124c4ba43b7831a11941db42e99f163f541748f628fc718fc3f14a2184ea37224bec4fb1f9638a47e3897d1b91287e53a89490ace156c5bd445594ca298c52d8a6108aa29723eac10d020e35aa081c10b020510e66f98115243510c621884390fa90a261c9828886c3367c6c083611bb109fe3fc8a1f04fe3c920d5c1ab042d287e14287f8820b3b7c70281051c9928767fc8a2e820724746f981031c4d11062208fbf054a3e5a220c2b708810b967dd8f5d05ca3e1250dcfbf1ec20b947c44a1795164bac5304a158d1a07da492ccdd241a11a21b2c6670a1611fa0a6cf671cba0b6c7d740e781ce285c0a68925041228520a6ca17019a21cc073812d14222324113863f0c5e05342bf868d0c12142c84190950eee0d9483586a70d62107a50bca1701ce284450cc62f1002090c112933e942f039c1138a19040e46e40978131142e286a50cc78904121f0c2d58a189437039c0fb88012319286607382092b6a47dc31381f720d6480250bc05f0e612846022803f0259039e073862f0c4e145c5084a1580421e22073c0e7142a008423388c9019a183c2859083055a50a43c88cdd03e20dd448a8b08942b039c00680ef1002090c932865d0d264682073c22701d61cc40738025009a14ba509ca0d1492108c5314a1181161e22507c36f06c6480a506c429083629520cbd0b51651000e31593fb0a124dac9fe863d062a065c0018b4e93eb4ccc8d749e1908e4eba42ec73d0b9a2172150ce7f1cf2099c74b40d18542034243bc2a110ed27761508b8c803f0a8400f446385424ef2039c46300e5075e0eb8072871f0a841c749d785422c920fac2a103e906c615081b093ab3164039415582aa01ca15fc2bf00e51f763ee8072830f0a840c3433385420cca007c00f00e5274e57080728fb71f6c03949cd977a01ca255c4ab00e51f263e48072938b2b5403947c78f8e01ca233c46700e526e65bf807291f70a8447d47c18f8201ca1d6c3ad00e500860108072935f4d1403949ad8542495a4d5c2a1250526a69a18072934f0a848c2498ba48e01ca09ac2a10269261e150917493030a8461f496d85424ee24b1c2a11d3d25861508c148e070a843814331866201ca4aec2a123c1255e1508ed286b30a841ac4939854249a2496c2a120f524a61508d5c8a1f143c03949259d0e01ca3bcc77900e5248663f80728ebb1d740394825904a01ca3a9c75300e5246e6418072922b26e4039491385422c72488cc0500e524361508b5492170a8481146a385421a8a483c2a1164124061508b2691ef0a84ad948ef85422752473c2a1260523661508b128f971f2c03948d785422c02469c2a11a7d233e15089a686cb0d9403948cb924201ca464d4f700e5231e150918291870a849e048c185424b6a343c68700e522de15093d6915b0a8497748ab958601ca454c2a125bd229e5888072914b0a849a0488f85424c8a242c48500e522361508ad690df0a84437488385424eea440c2a1248921f6150905290c70a84960485585423322428c2a11981210e150918a90830a848b5481f854243e2402c2a11bcd200e150907490030a8482d47fb90a201ca3fbc2a110811fd615090388fe30a84814423b847601ca123c2a1048d0b0e1618072819f033c0394293852601ca14ac29500e5031e063807284870a84121429785420a5a06cc2a101b10b3e1678072847b08f403940c3818601ca064c0c900e50a4614880728fc706348f840cd819a01ca3efc5170115163e1ee901087cb0084039858f07c9034674f80d108c202a42094749887e347239cc55b1ac2166c3fa45f5a8fe009223ec5f51e4d117e15b8e3a88b7380415b8e0888830abc7c041fd888207f47e84441854a0adc7d143e585920aae15582b5056e38dc71e85791bed0aae96e82c1055508e623e82af1f163dfc3a48f8683fb0abc7c341c78b4e16ec2dc8c4a82f7008408e807281af1b64151408b847e05ec06b808b038e1d5c3c38081133227bc2ea8a0707c207f4521845b249a54ec41c871305921b148778a6c83fb) (q (ReplayFast.packedGroup 6 0x51540328a5b14b225049ef89fc80cb1774338909110aa414202cc63b045611cc02c8075015e0bec11180f528ea49d4034806524b246bc10683410dee26e4ab18609078e177481f949709d219c4a35909104261c14aa743c780ea0bec11180af00b2083423986f72ac6182407a806924b246bc93a89b90d2650a403287830b3e037431d8bb7057e4c7c1e490ff0bbe48640f083db0f690d06106807500b202bc17d82230bfa1bdc9c4420d80ea02bc02c82fb044651d492180f500d249648d7878324ea0d0414689b9135e1be4375859f08e60f2487f897d078e1b1410643c78b3e282c50489db03c206444598006841b29ac1ee820c85f70d046134223868201642cf807501ba1e0c111820f1029088e3c182fb00b2167c03a80dd044611cc0f08aeb060a1ed2111c05900ea03742cf83410bde0bec11183c7096a19443c182cf0d2602bc31d822b04761b348ee81e10d76130c18285750b7e063c3ad4549865e052225ac7830d210f1e03a80af235e088c2f7915c85f717bc1a082fb0cc623dc70742fb87920b3a111c07501da0d04057822b0cea0bec31285d70f06162c61a83e9044650e48d784b50df2275434b854908c219aa17dc5ef068201642cf807501ba0a3437c86eb0f06205410783c7155241043e787eb0f2e0bea40acaa50d211ef61ee81e08f6b3e9c23d90a715511e5e18281e08f17083453541e1930a0f7c0f0469188e604cc41b807120262aa233ac5ef068241b41678663a0da383a2f7c07501da0d04057805908e608ac2ee8f1f235e50a42f7812520a240fc2fe92b90dee41bc94e84b48bdf3c7c2ee9243292e1a4433886c90bde013416745ef8fb619d423745c58dee222a1a0c07500b23cf42cf80af01ba11cc14683410a12171490291ab27121bac37b885921fe282c17d91631cc1171609180cd110234b21a0c07500b202bc81881230f063cf42e280c9008622a4480881d0681171603a8059015e40c409190510f0603b46668f3d0b3e008c1a085df02fe06f469181c31d961ccc1dc931d0a431b04517434188e61ed20e5c51d186101d603a878303960c04454901d14de01644f885510a9e200c0e4859f10fa02cc44185ad0a4225345bc8815080e0d02290c12f041e22544cd41cb885201d20e4c429151d01d63c1805908e608ac29085bb0b72131425e807513e62a3c003921d03922464313850908ce262c64a82131ba21a7c3e441c994e211cc1158a7b102a253caaa899d083a0f7c52b82912a0a213c54440758cc61e0c02c859f0a4212f423985c513e223a44768a7914de20544a6955513361cf4910817524fe48d41ef87970f7a4e5484c84330392072c015807524f9171639e86630c6e01642cf8521097a131425b85b90b761e0c239822b242a226444d889f20561f442e2878b04262ba421385ef083a26344c9899113120a447bb8997109f0fa456d886d025917be0ba85d50bde473a3c5c4730f16001c55488368b8b01642cf85210b76169c2e290510c46001c4f645c5832201642cf92151142206c3318521097a13141079165084e213c2e289370612107457889b901aa040c04a89db1c221f563ea8d7695e30ee449089fb064244da42bc1630176515a2e2d2151142206c23985c4909f277c5778a2b1452205618488148cc701642cf8521097a13142d685a70f0611cc11589190c4e14243e184671316325429586d904260a7c8d587c9019e335c23086630d3e102c956912b06ce052c90f8a32902b037c2b28e588eb744dc3ad91cd10ad148602c8783203e153c2fe8553109e1bdc2cf865308e614840c88aa9042605d41ef8815228e282426381e0902b2a3c53d8a0b22ca205440b902b220242645c980710296490c0968adb14e23ddc544452180b21e0c80f854f0bfa14442a986eb109e167c3298473051a2bc44f9899d151e29ec1078427129e28d41848b7901be11bc8b68e591cb60f9c490852101a637ba578ce611142206c8b289db11673984450881b22ca22743f5900111652bbe4c4820f127522ce4c2820f126d213e32885df0f060164239878b0f6b1ed441bc05b13051ed6239805b15511e2e90c8aa90f1621944a6478b86123d7a322cedf1dc6147476e459f888a111c4f943c7933a260c4cd8991132e264c41192ae83c3167c50240598f0601640f085df040a0604ac28bf10ca6414430091bf086e0f1c47a8623109d0f1e21b80f3030208142ef822b23aa100c1e38a89148256ac213889b145e20f434f802302be248c50288b314d50f1e9a981810c46291c1e3934b1ca6052c3da8f948c4754ec32289b483c3016468b847303c224bc4a783df088e56ac450881b0b8b43fc23d41e180b20784427949f07be1e2a0f0c05907f207841e7cdb7293e26741288a4683c308ac8aa80af01e6078425583cf293e4872255c6790e5a07120f0c5c503c2527c0f0871522aa03cc23281d30456267496890b1146a052c4d6832119ba0a4c89e8a7d0046282c33593fd047612ac842837d14f616a4347869510c241bc53845c5951214d44cb40599a2e2a3c4a6873d0612111c02c899b07be175423d90472022204c3898a5504a2432c0e98a452b5211943aa841106420cac51993930e362a1a02cca8f1a2e253431180f3061218ec11585df040a5614828865314f22a1c2fe860127fa46fc2e291d50806097c52283c70096) (ReplayFast.packedGroup 6 0x10a41b0838d0a6a24da1c6c3db154d0d8607388a6868b1e0c03c834514661e1c2148a26868b01e43c18787091d088e73e8b0b0e6501e61ca8079059d066e73e8e9902d6050c9c941659276289c519949f146901e63c1839500420fdc5758165092201e424e816b0e6639f45198a2f044628d203cc395114e066c1a28079125e01f44a14345872a229c949819b872a229c04c81650f0600841fb8aeb1bae066c2eb9051094e084c1a289f71412109c4fe4345973e18ec067898b02561a3456f83419baa338c6cf419b82d61ccc1b094ad1bb105960b280cf0682189c295850b20320e5445387830df2066c0b58c3525921bd21a0c6270a56182480c8395114e1e0c31d819b02ce05ac09f85d722062b7a0cdc02107ee2c2c399838d1cfa28a449d8a2d146a2624184854082cb189c295850b0c1200841fb8aeb072a229c09587830c7617748fb816504261b2c364867103362c2c877847720e647a41a083ed076a0efc4a0898f00ee333a1a0c02107ee20a412c83f715d643fc7ac8f251f520d1445a419b80420fdc575863b02d61ccc73e83ed07f219fc1a08259033625a46378a22872b189c841852f0a56406402283bd0a161be48638244871b2bac39980991f4a0aec6ec434195962684564825112a90b86550806685773a0c4bb4299853231dc15b8c9085330ac415e8cfc82cb13ec27b91e90b724152081ccb70ede32fa04fc60b0c12027c55840f58f0603c4399806500b21e1c7d280f50b4e16ac2ef865124b24b4c14f90c102c903d602c8787128203c47d2873300ca0a64102816b020603c439980590f0e3e944a0829900ca08140b580f50c7646ac51383471cfa3a4c6218e9b1d1a0fc41ca81150b7e469c6c284c50be10a6602c8787128203c47d287330f860a64054935f246103d602c8787128203c47d2873300ca18ec2de85af0b72496407a85fd0c02189c327854f0a9a4b4c0fc94290dee45b4232822f05324d7c8d58ff110b23a4c56542999c163c340898ee682cb26c4a6740f580b21e1c4a080f11f4a1ccc032822b0ca608140b580f52356040e51383471d3637e40898e8c81eb03d437683f11cfa289a07ac65d0cc21d1c5138e7d072e3a4a078c0650c7608ac2b785d70f06414410280f5020649640788165031a16fc3768743054e10d48d7882523921a6461a416580b21e0c03287870c4a03c44a0810324b2175c07a87e920a208142b7863b13620fc49c7810701e64f2ca1481ef03e2056c2df84110de6449a0adc54d0aa607c453e40f1820649642eb862500ca03d43f49051040a1e1c3c1856f00b218ec115815b01e202bc07993cb285207bc0f883e90cf219ac25585bf14fa33745858725270e0dac80487c527621294020829913fa3e3c36289c116c224245a440f18aa61bcc84d915501e1056e2eb8625045614cc396815d02ca30d43e2869902b6154a078c0f520a2081431287870f0615bc02c863b045603c4483909b02b6074c11e83f5062a32ac14c869d020d0a664bd897912d6256c5518932820f0aec7108e55020e3ec2078d0510bae15bc31d855301e207bc2df8bc901e619e20adc907059d040e2eb862500ca03d482882050f0e016411585bb0b72131425e84c30206183c36e85470a222b3c92591550806097c0ad83e9071a14cc151415b9a860fc45138a5907923a64616829913f9040e26184c50b76175c312806520a215bc31d822b0206056c0e98bcd0c2a07fc18a854b06221be214cc6c51f1d056e14f8dd10db64f342a84103897a13142dd806501ea414410286250bae15bc31d822b0016006c05786810f7e32c421a8bcd110620344dc40f5a0a2189411585090a564fec9fe84a901ea1f3436d83150532262c14f40f58a124ff4115901f24b2240405780f3285207c43ed406580b218ec032850927fa1e1c07a856f0bae41449fd821305c2056c0098a9b098a44e408193891ba2309c2df82bf0dee46ac382870d10b2553c1b38aca82b7142417086270a5612a49fd93fd0456405c2a886d90546309c05480251ba2056c0ea854881eb019428486270a5612443c1805914ca298c4f2894114be43d4a5c86210b8e53ea032c05900ca297c02c87870f0603d41158a6514c627944a082330e7a1d5c06f924f19d605cc2cb8a3905f6289c54f89fc85f748e431285df02c614cc1f3877d10ad07760b189d10a660afa032c7870f06016453180f50bbe1e1c032805914ca25044f287570e7a1c542bb90c90b8e52e4466924f106617cc2ce857b14b60774248906f14b10b862dd8183202e153a106c05d004503d602c878704261e0c0328941041a084c8288a5f128202bc93a9205206251d492184af01ea1c54352923115861ccc42c8371124d08360849361020b04141068ded02263922106c10d2921042637f8edf1c9a04246c94103915221f49c440658f0e019455c810324ea26e2081c1030dee154a081c6f7097a16b42dc85bb0b4e1e0c0328ab91372002c167935f008e010c41280590c7647e410981c1077230dc07a820d020625ec4b9894904471cf4729420d956a2d9c3f28a74820708340818a590926297a106c56514b1040e7e28fef05ba3dd207acb5f16ca2dc44bc8afb23223782032c065045603d401f86f709de0b8465840f581aa01644a080758206009c35487d480cb02bc07a806924b249d4a3a80590456))) (q (ReplayFast.packedGroup 6 0xfd434e8117020e1dc419482b30586274c1bb8725279e024487f810b9caa37040858fb0813718ec3c18627005a1e1cac280670bba262c1a289cd138a03ec37c86c904261b2c34684690136538438e94510a161bea04dc63b0c4e56142ee89c5042611a40f681fb07360e4404d829f0db61b74a1a84a70c2a0b0c8da837c81370b1c5c78a0f013600920fdc63b0c4e56142ee89c5042611a421b868d04de0b2c39d83a30e861bec61e872f0bca49943d1849105860b6426181fb1f520ffc7bf42d989520ba43de898f07c216d2165c68d06460ecc0128169064a026c54b8c3d05862e3a137c25b07560e8426093cf0b7e15cc2f242138d1a1e5480382ef0c1a184404d852b29c213cc0b48c2104b201b41d387430bc903ee01689cd13161e0c3c39585068a271434680670bba189c37b80fb24961e5480382ef1ba21834308958f00c20b1c04d852b29c21cec248821304de12a47c684ac84df130c0fd8faf07fa3dfa109c3b906c6130c0fd82131f020fec7be421387fa0ffc7d541fb94a2394c5478b590bee26fa07dc68d204a1774ac281010c4e18ec0f680fb004a2e9cac7806104261bd436c81fb0dad084e080863b0d6216fc08b91551ba207ee05b90ff17fa0b9c64e411787ea1a74a5f40fb802a15d404886d7167613fa078ca810abe29ba058c02d0f061e1cac280b10abe2a041098073076a2652058c02d0f061e1cac28a6f042601cc1c6899080cf00b43c3958501620fa408087e103e2019c87f8dc280cf189c016878703e203ecac287e103f604044e680b107d2019c32880cf01720d144c581eb03de037431d84c3022e09bc6728adf0df21b5c83f8fc30f36369c07890cc84df1eb401687830f0e561413782cb220220f487a8b75131d0b2e223807284df1eac86589fd141256ac5054067819e15d45cc8ba300ce0b645c840b18ca2040401680fb139a1e1cac287e103f60d140f881eb0c4e18ec165826f016213e429386151f1a43fc678426f820200b40f581f101f61e0c3c39585068a1f844e682cb0ca207ec067898b0c16183ca3094e1094a019c3e4958f134a026c37b870b0e5e0b946d382ed09563e3487a8f5b04de0782172c783005a1e1cac281f101f61f8408081eb068a2734165860f29c207ec25280cf00ce26944c586512b1e1bdc30587c901361cec261870b0d921f1c36794610e5e132c28b864105da286c17286830dce21ac418856b21ea2d1c03944c3820243fa252c101094a3c7c55044a988f212a425ac3e1131d12ae14084a988f227f2252c0fb0f06040401681eb03e256141a287e1139a0b2c305865103de1dac38591a715410b2e4c586270cda0b2c3b3876915421292165c98b082610443c88293095107ee07d8c950a1621cc0169585068a262c0f882cf044e07ec1658a7d0f2212a619484a4859703ec64a850b13160a7c16541fb81f600b4ac2834503e20b3c11e8c950c1214bc0f7863b20d6175c0fd8adf14fa2cb416544a58bba19c4ac740fb805a07c40f587830f0e189c07d84a4894f08ac333866f1879129608088630a62418c307850b142646bc20943e982024a4a195c32706560fc207dc0fb06db040470a42bb855a239c163421394ba157c52c41e3a5864e4a07dc1010c4e03ec6138047203103ee284862710c614c2016c02d04a6040431381e300ca03ec4e69019058e0aec636906a81f7189c8f7850904a6019407d850927fa189c37890190a620b1c4b6869920d6084c4ab42bb84a614249fe86271316406416393890d3241ac37882138cae0a8a0f1c78704a6142431380650426078c16342538bba409425e85c509fe3cf461341e3a0a22b9a07dd579123100b60f180fb005a1e0c3c38b72805b1e0c07d802d05761cf412942bb83c603ec3c187871575094e3c18a8104171174377820b0efd078e3c180fb005a2a3c54089f10b3e1cf4377820b2a2103ee08080fb05760db467381e3243a27cca518a4707ce0c2450583dd1ca9078e1b6859f19ce0aec2ef87c30c824854450881b299a094c90a88a11036533444f87d10e7a280c0f2859d03c617cc2a1436d82021e1c4a982bb06da297453282330eae0e5639e877b0dde082a1b6c5df0c961f0a127ca5914ba093c53242bb82021e1c15d42e1872a486215dc21323ee1e0c15d9219076a01ca15dc09901f6254c15d8d72849f1d5c39e887480fb232483588a680e70d14313878314162a3c4ce83df07d201cc03e824f267210a4066859f025a0c1406e87b4849f01cc8fb83e90f062a3c505847305c2084a03ec5dd0c7615bc9ab909d049e4df48778a470b7616e41b68c4a80e72674505862714e201cc2eb858880e71e0c1f48a0b133a29c403e86c507be2a3c4798473068a2a2438a86211a8e124420e8a57094a375421483f51192219403989f2894b2a245478a0b14e2267438a807d26f60c146e643e9933a1e0c5478a0b07d229c404c86270852232448a88a70ca2162483543e980e226743c18a8f0c4e47dc1f4926d159a409454184a51552167c8e044a594ae4ce48aa83cf129d0fa63c1841d151d0b8620e894f11e60d1452b8429079e01ce0e986270c760634190846522aa29f4208840d157a14c430586db0ece0164023807305c221642d4867117050ed61c683b4878f24fc4a4893d19ca07121dac7831552451c22484c703c10e564328aa8871b) (q (ReplayFast.packedGroup 6 0xee4a4f8ae4813701cc03c8783013501f603c80730bae18943c182d900fa026e2638aa880fb01ccada80790bae18941fc84e7079e24f203cc0730f06266c3c18a0908e61e0c8a38aa92b6a2534110844707be175439e91a3208e205c389910111be4232039c78300e601e44cd873d07be28248a38aa9294e163c52a83212aa211944a6840d168e01645404079888e1e0c0f084470f0601e41ee8fa680f3111c03c83db2a7501e62238783150e4854450881b22ca0782039c4470f0611cc0398a87132e290439e8db7242a1d5c2ea8177058a226c41c883d22021ffc9d1838b0e260c4c9b1814b033209cc5024073888e1e0c239807313364d1c5228db702ee01e452a8cb92622226c38991010ffe2e4c03e838a80f31e0c4cd8a450b8e36dc04d8aa9268e0fe403c9281129901e603c8d171501026e23994671b62087c389807d8626052c9b14079820218dc6a681770b8e15b441e91010ffe16849d191f5172642647fe84b90e32053c02a4073888e36dca9d40518f06009c0288a7500e6264c1ef844715c101ce53c84271456177c039820513d2112457083dd140101ce016814b000e23c44f48a3d0302110c3114051a0a21e0c0138a7900a2264c1078205128a27a422494a11142206ca668a0080a3009c3c18a7900e618941ef84c713d24ce40284073a0a2009c53385d10f0629e42eb862500e6419410289e92942109c44d8a2b107a058caa780530e26523451e4073804e264c1ef84c713d20824028d49f128900b64da84752659009e0168051004e1e1c4a0402d80a21e0c3c38a6300e600b403c878700a201f452f81750eae076c04d8a5904a649da04dc1750e2a18842b681db0baa08cc9298e4b2442133ca7d407d80e601e401681750e7a1e1c8af875700a22344524800324ed01e63c3805100f2297cada89e480f31e1c028878314c615dc313878700e6014431d807913ca4ce410481d300fa1f0c2d185ab2006324c21b838f2aba079a03cc6270f0e01443c180792672279203cc577142601f2039c05100cf1e1c532405180ce01443c181c880cf1e0c028802d00ce2aa4180889480cf00b43c1806700a2189c99c95b51a2e01cc5378a87150212e42b684731a2e2a0439e85d50c6e544444d85a102ee2914aa88a1280e710a4028406780a2009c3c1807880a3009c3c18051005a0644313894d129e0b841ef85d5088e4c9ca9d893b1292175c20e84e7078d0146016819100e600b43c1891504122aa40c89147076a2822016c7830f0e00b4033809b00a224544cd899d04122ba4051c4492942228440d916513090146028809b8f0e00b401387831e6e561449a894d129e1124a508427113624ec41e920f0e7a026c4a4953b07ba24da04dc8a31986250c2e8874b0d8a24da033c787005a009c3c180671e6e01e6214894c80cf1e1c01687830852266a028c027125d00b6013898f1e6e2502013c02d0f0e5614028898f00a2009c3e185ab20a21e0c016878714be019c03c8a1314ca400c232843703be28e203cc051004e1f0c2d385a323ee414401687870c4e18ec03c8509203e309c92c901902da03cc83586650f9210044658bcd26cd01e603380270f0e01448fb8fed049d019e3c1878714c6014601387c30b561e0c016958500a20fe48018465079e4a02028c051004e1f0c2d591f720a21e0c01687872b0a189c506833f077e01e40fc93670c2244fc3e987c90a5603cc02e903d20d62adc1be806706260fa407880a280f31e0c506805101ba009c8fb87c320a200b43c395850c4e10dc0f98067151e29bc52a8cb900f222748f78c95059620b4078958c80f329545378a8f019e01e480c87811501019e20e806680f3149c32c84b280a3009c3e185ab23ee41443c1802d2b0a189c69891b9192607dc3088a0d077e3254067852b0fa62b9c25992ad06fa1984028837e80cf294452b898d07be54ea013c09b00ce00b43c187872b0a189c03c826f13162734346802703c603ec0e9924b080e045c05c80b1122e407a08bc075059d02c6013826f0f0600b43c3958500ce026c4c5865101f60a4c8aa89cd00f21a3405886f9219a1bd435981170f3502c6161924b086e0a4c8aa81d307f25614313863b0d7a0ba43048527263e02c411182ed07720b947d3878b05ce174c5408a8f26760462176d37b13a5088e08083f1136205ac11181648163440c61a82a30e0a1c9481d80b109910ba62958bcd0ade317207dcdd1123203ec174841d05ce038c52742e99fda0b9e127841d05ce293c8aa83ce85cf0c241e78e5922aa157c525411995022a3c53789c70232157c3778c4085cb3fb41e7831885b3107451b898d09ce295a165ca8114ba107452741e3805a561404d87ee816315bc313863b002a11dc0f18d6d1615009e137802d0f0e5614033809b02020b1c328834501320fa411e802705960b6421c836f06e242340b680b085b318ec2548d751aee36d45cc82e71b5230ec1d442cb87ea1a7421c426f805a1e1c3c1958500ce026c13740798f0600b43c39585013601e4033826f94264554080926707ea026434e810a80f3271403c40fb951e298c2fb899a8137026c080862701f614ac96388010665084e05b81fb854a0abc67e40fb8a1a22a415d409b8f0600b43c39585068a262c2ee80670202189c31d89cd138a03ec37c86c90d96084c0f6809b22aa) (ReplayFast.packedGroup 6 0x28bca7e8989244a28a42ae9045145a24ec20d87ca813728d404d8a35002e277c08b80df1276039451680dd08e619040b9884710461bac48c84ef070105ce0958ff9145e000c1dd8a2a822f005c4ef84492522211c9d785eb0bd252ac9524017802e288c0e28a31146a1d04221811702e626242e7950d14661d94481824d0c8e523430d81c682e7045c00b8a23146a110c3a081c5146206c4639952b145a037437794f52a2228ac44e83610fd60bf44fb411782e6045c4c44173946a005c5118473144a46dc44f90e7038a28c40d885cf0c8e058430d83611455045e51a8017144628948db889f21ce06c408b81730c2628b444f90e7113620f40e28a31002e288c23985cd291a1e24a1381c78e26458451541b19276005c51181c51462346c51a41998b9a509a0b9c1810402345c8768a31036228a200bca35002e026e0038a30802f005c51683831276026c5129155218203740918cc71456039c00e409b802e28b41c1893b0136156451580e70836229a04dc75f087a005c516809b1312173c0b9409b802e28b40e38017145a06640c6812b166e08045128ab7082e07e49b3875f170200245158731227d005e51a80071462111c0c68199002e026c49d401781de07fc80381d1002d026e04d8199061228a42b48fba813706340958447039228bc7fc884710a6432c40d8cb9144a4554077809b1275072678f81dc833306340958465146a28940cc8a29038a28c40e48a2d1e3e32e444f90e71ff228bc0eec56f0bb2505c27287430f4a19c483741c9886e11940e28a31146a28943af8e91113e439c50e8a3508ca28943af81991452071451886ef0b2a28ac095856f0bb21f8c1df849d21de05c465e87210a160a8a0e3c383127507160038a34833328d40038a3508ca28943af8437031a28c40cc81c5145a1bbc748889d113e20b4873853b0bce4fd20e2ca25146a4eb40d8d2d302564114266893b145603bc28481f723724dac2968024833328c42e58a3508ca28943af84370c7e04ac0f681f1032228b40cc94df1ff213345198a2f145602242b793fb0a1211fa0ccca3508ca4eb451241918aba05ce31c8e9082db45549aa90c082cb197c1b2415f8b66071a0a9c3e70fb9053e3b2829c82730cec24341198b3e08ca08bc081229503ee9f282c681e306c40c340d791f6275a058c1232ae1028e11580d680fb08b438482a280e718944f6405380420cc2028cf271155012ea0a8778807b4a7495a801c805b03941ca401d9c1e0b3a003c783004e01cc2ef8007005a1894aa78cbb0e264144102801d007a012ca84841d2159012e23990ff298a40444f1401d803a089c11594ff059900f60258073005a00f431285df273232ec0138429104900f60398007005a18ec01385df0c4a195c34f803d00a241440b185330ade1a04230802500fa12fc36484ff034a014a03ec3150a260a8a03cd31f1bd5014e039802d000e058c5858657004e21b49f18d350df101462ef81630c4a14cc2b780270c7606141f3832123a602ec42b846123e2090c0ee82b2809701cc016800720a2081465d80510f06009c475894d13e21cf4224804b148a061417d92888097528c4a6403d82c600240098681174e021ca60805326fd00b600380730bbe1e0c239802d11d600f434f804b2aaa083c32989f10c023222025c073000e00f434f8783005a1cf44758051004e253403c89f1088e08140c091d51926358454087c501e6057c12b8923009501e63c1802d129a5424a54403d88e61e0c01688eb000e01cc52a8cb9113e1f4403c894d007a27c40e692ca807b01cc0c082050f0600b4239800711d601e44a68a55087a1cf42ef805117e2194c30091bf00fa435479f803d02b21f14944407d88e6323203cc7830bbe555410789f10ca60d5c30083e7229500b600380730bbe014403c82050302111c90a802d113622743ff87eb00fa475464981d314820374502824b070e0c1417c8313051a543a03ec05100e6001c223802d11e901e62cf800700e6014423992151142206c01689ed2aaa21e2016c757242a226444e87af113620f4815873d0676177c0c886370ada171c01687152a76079c72585191eee530c0a583b907ba11e43708139092a147429281530f76204436386a10b4205cca9381c1041e01c408f8936800f01cc3c1807900fa001ca688427144a028c4ef844916ee1b02051c5df040a060485184370c45001e03985df0c4a194c03c842700e60814003807913be1124a5088a11036026ea6689f680fb107403c400780f201cc2ef8191084e2bbc49d80071976277c3298a2f030218043118437237d01e603980510f0611cc519873d07a601e44a68cbb2aaa2a1c4f8861f1a7651e42fc8a6e80f31e0c519847307a601cc2ef80270c7652a44f88419040a060452a865317e2475482885fb0c2e2a1c11794792656012a039c78300fa01cc51980790e7a01446998a870832295491a8aa92b6a25342eb862507be17549408447168e0c242328a81208e01643898c8680fb01e4039878308e60f7c213844702ca148426395b5155101e603987831556266a039c07300f201f404d95b50146260a04dc44700f201f449792151142206ca66898480fb01e4039809b2b6a01f41ef841d293e24fa03ec073013656d403e844700f2175c3128783038a0c844d683110e5a08f434d83790946))))) (q (q (q (ReplayFast.packedGroup 6 0x9061f7821f27f2007a0fdc01f06960cf20f9c57914e9064e4a695af129d05a649c81dc828b0f2c51c413b808a286208ac379003d04360ff8c230289040e9e885e481ab3c948bc8f58817b03ec05bc6d9058d027e2108a48806f111ca9f402f80ba0092008c3df0b9a10fc0084005800a200401b809f06e20d8c002802f0ade4a74113860d0c1618242fd853108ce54e416180b7082a02f43b78d511a320ffc49f8115021a0a344b28c1c817b344c6a783ff127e04540868bb312ca305a04fd083000900de0028801004201342b7929d0c1a182c30485750bf600dc066809f27ee035405e8169043a4f1c60f8b89189e315c08a8193050224c205ec0050ade027c9fb8801006e0b0c05b8227004200bc34c8aad285a093ca9b86e901790356002856f004e4a7205ec2d10205027e0028801006e15bc94e82270aea1f240668021167e25940308087013e2fb2017c0d5005e001434c8227017a1bdc13740d581aa04ec002804d0ade4a74113860d0c1618242ba85ad0b5e16c42d184ff03e600bc010857f12ca0b0c3e480c7016e021c3cc84150caa1a7468382c519d907ce002880101aa00142b787370b5a168c27f813b009a4a74113860d0c1615d42d785b1004200dc4b282cb23561f240638415010e1954013821d08d22a3c0fb8c7905a6316a09dc56f0ae64f6206ac005009a1a640f9856f253a182c8b080270f1102f616180bc813f009c10e40378ade001494e86090bf614c2017c801000b132c306860b04820a7419d802f06de0dd41b48037004207ec06a8273013e33d4674953714f214945e582c3016e10541ff8b5915da10cc1e18005100d027e2658241053a00bc1b7837506d200dc0fd80d504e618342fd813b04a60a0c1408269013e040c3578c1b051b1dbc5dd4253827607ec06a829d006e0084017836906ea0904306860b0ade094c57982b3058602dc20a85b515c60ffc68c42538996090414e802f06de0dd41b4803703f6035423c82728277132c120829d005e0dbc1ba8369006e07ec06a8273004204ec16180b7004211e45b282531a161474686413b88f22d94146813b17ad0a3628e852517b109ce0108ced1a3e34bc683876f04a602dc1618bcf0a4a2d94582830f0571094e010860d0c160a341ff84152a162d620fdc60b053a00bc1ba85fb0eed035614e8037004200bc1b4837506de15bc2d785b101aa0ecc6af8cfd1a5211e42da82830502354c4a88bb281ab0a7401b8021005e0da41b78cfd1a52344c23c80d519c232da06ac5ad0b46326c27b4037806e028e0518bdf056e2f2a051c2b5058233f201bc24104260b8406a402f814600bc67e821305820b645e5402f81460a74129837106d60cec12084cb004200dc05b82d919da30ac67a8ce919fa2f2c01785250f1e280452d882107b61edc6d74037853a094c051837106d60cec306860b051a10546768c2b19ea33a401b83ff004229244fd83db078636bc00287b28147094c113857504e6028c05b82a712ca07ec165829d016e07ec010837106d6090416783ff1a16344c6008d0d1a0e1474086847912e90b3e14e80b703f60084305860d06d610541b88241059e11e468f8d21297e34a428e8970859f2b8c183896e858b00842d685af0b62168c1ff82d51826301c23c828315c50a9e15680a3853a00c4129869705b22efc5ef8bd7006e132c2b985ad0b460adc34284f717b2028c28e8be3092e148c17842538b5a168c27c82c5054e0b6405b8d03044e259412942c5859e1234305856f0bf61ddc1628cfc85c3089c2ba85ad0b4613e427b888d05950b3e15382d9016e0a9416742d984823332167c2a7044e0b0c30586090ae616b42d184f70ce21bdc36f42cb810a1212162c76f150d0a9e14e82410c1617ec3bb856f054e29d454382b317be00c467e42b3856614943b78d4a85671dbc5f342a7853a0b1415382b305390b165f382b380621232153cbbf0af22f5a14ec5ad0b4609cca3284f684e7168c2d684f884df1b245c7425385aa3072127ccfd1a5212ac5d942418c1217ec29542338ade146a117c0171365088e4cc85591329088652283cd1335087e0ee844b02863a6400f41f3848600820f3c393005107961be8e93003d078e00f905d067907860b195a483bf0a1c8f541dd86fe39f400f41d1810a178c82a41c9a0aa02420e3c049048506c639994010cc20a9a06dc8a9115a036c14b401f838a1e1c0d881c50042007c16341b1838a00844c381d1039a071401081b102021e1451881c7003a556c6538332838f07240e282c91cf6170c0e341d1839a06c40808215038a00840e880a9235e197c460811c83a3071401081b10606008470082c11dc507360e48a31144607143c28a35146617340e6861d1312446c6578a24839b072451185cf038a1e148828a32839307143c381c5015a28c20b9c45d02e506c60d881c5802e289a0d8c93b038a06c20e3c9df146a4bec51141c5840e1e1c5188081015a0d3c51a41b192761e1c3c28081036228c451a80ad07e638fc1a741b1804209045194173a972211c9d785eb0bd20d4a008c17708f63564409881710321ff441e910121ce0e2c3a894df0cfa004208bc515058d037e013955a813714142ac844501ca164c0f284e10b3a14f200bca35002e277c095809b144a07340038a3108762f844428cb5108e186c30c8a331456) (ReplayFast.packedGroup 6 0x2b3c156410d8892166423d41038002296a078c027000e29ea045d1af0cde4ccc4b38169052e1fc400f801d0532022c300811d024603c4765836702d503c600f8e9308063d2408680ad80020462045c8a906a618549d984091d25020600082e480ab05fc0ac81c0808700040e240219fba3f8c2928e2e8003100402a820707421e1c118817b000202b40c3840d227a1e14010811b0086090c4b0884112261fdca1a89272a664572021c0430f0e08c40bd8055040e046c1d08001015a061c206913d0f0a0204010865f0cc21a4c4c091af124e040c88a85d901e101560008055199a1e1428b808b0085015601083a1054900063c38401003a008414c82c702ae02a411880010086020401083a100aa44f453e8377100a14ac9ff83530fa505ee1d4804282af1004118801f0086020401083a100aa44f453e8e99067a00740b585870a56207a068cfaf1582370a021c02101a20e8402a828d003a010c19940d79002233c43b82aa81a31e1c11880210f0a100406886971966090c00580d703a6223a06bc02101a21a5c12180090f0e08c42008785196644f44b0885105920e840bd8801042a07841a1929f11c22a4c12f8927176a1b32068c787059210041d08231044e008411080d70bfe44f4068818681af1e1c1648401046205ec01088010406035cac390e9081a4e4410a85ab02ae07fa164c02108c602b2101c2c908020e843c3802110020884121869306f6080c18182aa840705ec1018693046200841b481a9081a46ac186898121410c360108b9d12b22a4c186842b08590dee01082210486198432f878506f6061c1568103235d0dee3498021060746ac11c4221808a01240c3837a840f108401041878f0a02b41b18231055a102c2048021173a028c200817b0642061c5f2822107460f9410388a90c2a18ac1e6840700420ed422c893d147a0c0c37143cd9bfe0f349df43e5830e0e8c0568363046200845ce840106420f92215c28708450f9601083b510e210821d1c0ad00420dac1d14221830e02b41b5802104420e8e4009586844302b41b1823100422e741908220830f00840568369100210ca056c785003e02b41d18020815b007c05682c900420e8409e8b9c815b061c01083a1173a1e14463843b087202b43fa83e5003e176c215443b804225743308ff3015a10e61d1801e830f00841d08b9d08021e14118913d12ae061ca20801f085710ac110443380420b2482782aa847f10cc11f8dca88670abc15b8db488470bf46e5428f88460b0414744239f9a0ad471c4421880e105e16082b51f7d101e71182b71c6908c63c28231015a101a118c021046210040d784408463008446b802107422e743c2817b0462105c5478203116227c220bc78504620882203c23115151006240817a80231cfc00842cba22e0b2c1f743f387ba12d2139c65d0cd209ca1f6c00714150fa634f83ea85d31e1c1748940828b44dc0a243d98bb6552a1e7c50100ba1e3416641938326252a1e5c8a925710f1e1b18288877f21bc16143bb8d1e01f2014c03f0052197412143b5951a2674056897e838b10640e243a9840e05ea195c32b043d027e1f683bf013d05a6163801d2ab602a43f89161004e05a43c443a7842e04720b4c1690039045674c811485530cb45ca4169855202a40b443a388562a2a0b4c1690743120c0bd43958bb64de433d434196de2da42ac8a74849309dc1248f1684ff09fc1a0438f9e763d9c1338fda871b38647b485251edd0e2e3468c92870f1ac4a2d402f807602940174385842e039c10e438194b61e4c52f409f813e298a1bac6690cc210148b04365951e001c53143578cfe0a8a1a9c01b1152036c3f881d50c290d3e27c812d009a008a0a2c14513f90c8e1918f4686970d2c6ee8fe709ba3faa1a5c34b1bb6137c7f4434b89b613521a2c32700490cfe76182b71d6d0ce6390872705450cc6198827715a50cc67da827b1e5d0c9615a8d7085fb0adc1608d6a854b0b1c156870310de1a5c11c423f854a36fa118c231004108e611c82b70c6108c621182fc82f71e140bd8021046208fc05488e70fbe3332170c601125908fe11b802084630084116c22d1dc60ad4704422d8582116a111c36911c9077694e91f720d5015600e817b0042120c0ee955b058e049c15c80a915ae0364023805508e213ec26f82e113fd015602a848103ba0084aad87850246081c04087871e921a3c37b9073047e008415c82c7070a22a408d83210aa20ce42ac822d044628fc5518a82845b2afc22b8b5083bb0154384822d00420b1c4b38299015208c42058409235e142c0ee423189160b1a0eec65f0c2a0594315872e80ab008411882c7070a1024205801d0152008414c896703ba010c49c880501021e8c3158ab2805700ac02a43239ee609847de42d185a23b4218cce2f0a3e2fe47ef43138a8a1bd217ec78714a61e1452b80ad146e173452a81af26d10bee17689fc85f305049d942f187a60f644c742ed849628e2174c007129d0b9e4af92a721824812172c48f03890b860ef827e85b323bc15642d3804a0b3e059904c85971c9c390807f05450b1680d801885732b5415b82b11e9d00b622e802c856715bc28493fb27fa11fa153c03f19310a7602289aa851b0cf41bb801e80df42bc03786ad284509ce03f873484df1d9445b42538ee61daa127cb6b14ed)) (q (ReplayFast.packedGroup 6 0x420c15189d1065211bc53e4215801a1be40498215057a083ca7742bd80021e0c05d80270792000c1a382bd0de61bc4113863b065e401411e936b062a0a8c304861106520c0453e905f08de04bc376865120a90af60008a110de61bc4113812d0262417c107832f047a0c541518b97057a18449b543478f06001c07883dd151e52d45444215817600341a3821505d202ec0c98002868f009c01f8f3901a60a3603282ac832701ec88c4093801a1be437886f303260ab484d829f0b4e131425e800b0ca60a3468b820505d2024c03a428d855a0194096820f012d064e000800d004e016c05d906d00061b140c98c091a2e049c23684311dfd064e00081931a2e11b414641938002000c174807b21fe372202dc045248640fc845812701a50036006805b0d261b3484f86ad0aa5016e37b8001001a016c1748347069e0d4432994ef0b4e4964a1480652182064c34e83f50fd90d461a7805b001a019407a80f303e20d4430788a9159e08ec3c887c086a31a4c9fe86cc869f0ab41a3c05b004e0c0e02293a480b7000468b87830606048ca77805b15d22792198c04501b10c0e3c18d17001a0ab402c830328ca04cc107832f8002299439e801f004e0f24575836514be0d1c98b4303800203a40768227043a1a4c8ee86cd22ba244c9fe94290476183c308802305c20c9c3ce8c8a801b1a4c11380271e3e1b2433884bd0bba40fc37b854d0aa618442888303055a2b3c198812501da0d3ca4b800d05c20cbc56383af21050cc637b84bd0a9a009c78f82270ce240fc2a9851106060ab4567806501ea0ca40ad4303808a048c06942298452089c0db430180021054209832d08dd0b86000946d001a09149ac8363241a44ac9b142bd86522472146c431069507560018c3710b106de42c80028357048409391f8832700fc8fc805d012905060f0800116ba263a06dc001131d029e0008193128101b6180913f0602181c3068601004e2004163806d06a201be00083a680db2004037880106020c0c09586010c26011c33d82c7014e01b4469811c814f074c10088d880df200c163406d8002200418083030256180430980470cf60b847a48003014e009c036814107d62b5c09881ab06620af415b8e5105ee3cc2036c6f9058e181c30680db03aa118420483eb051a0794098806f036e1abc0368bc92949036e16386070c1a180406d42e1858e1844303860d05c10d460e980da8603200400e852906020c0c482880106a10d4e1149459031e30da1a8c7f1058d0d0e00087730f110c36202818686072004023833286030c0414c80058ade001483543018002149c294861510be231c4b342e580022992164c00124210a9604780ba84fb13ec05d41918b9615740c893eb063d06760e9819c849f09f400142318002016a110c0010d3908768ae8bb70d5e1a4c15142158d8a000a105c00114b9081e000800305f61d620e2c23b003905ce242801c817702ec538415f800211a205dc15f000e02ec0afc00114b102ee0b98a6d02be29bc05d843d25da106430c8017222e29aa0b9c173017702ec5254173932232e444f87d121c600040af80bb149629bc4f381c5149632e444f90e714da081c0b98990840f32e444f90e7113620f431f88d50e7a29b42e693a31ff2433c323841b0e2629ac30d91c514ce0acc1b08a690ac2250a0b9d1171ff229aa0afc0bb14da18744498a4a81cf111c184953c817702ec0ed80e68023004418280028177279c53680bb14e2250c2238d1b06120c5c919847b147629bc1e985c9002d039e05d8a6d14e2279c0b98942817729c453680bb01ce29b44f38449027b1664086d1650005039e63980ef22aa29c439e85cd132228ec2239105049a29bc9d183510e26202c53540bb94da29a408681db017629c453780e72556299a073c76522c2039c1b08713058e04f451d91552182048c454857e827b2b14536410d94e229a439e89e701cb039410540bb817629a44f3810d14e229b44c895bb20410436536861d030229c42138017021a28ec1f388932466292c21b924b21b62cdc82b90a0821b29c453685cd2b4d02ee0038a708137000410e4003840e281c505822113b6000c0b9893680070004103822113b6026c502800311fd026e10a822113b6081c5058a070c32170c8628ff9110a4bec37586ef108e27ec4fc8a03252231ec06e810d0aa60ee409e85ad02be0c8400b4003842a08844ed82071416281c45d80031402186c04d8885140627ec4f09291104631ec89180dd0dd604344fc85510772061466d85fd017632c2001c2150442276c50588bb0462211c5f0929113f603940018a028463081c503821511763de44ff85cb2112537c2ae8a091406445c3e5842513ed088610a8a0b088e081c503822113f21d0489b8d1b006e20ec49b83010d7a0d84500861b275e211c24c86f8844300041038a07042a08844c28a0b088e1cf41ef831708f60c0487f83611402186c8c492ed14061e9c4fd4221800208545058447040e281c1188317044227ec59b85c921fe44444fb4221842a282c1038a0722a6106430c8220846308545058447040e2d5c5034221940a445c00b4215800227f2103c00107da27f2101cee7259e39ba0ffc03b007e00720f0c00114c5062e00087650f11061e000878882f7000423541578726062c12f411b8002093c2b38b628233) (q (ReplayFast.packedGroup 6 0x42cc8674073897a02ea01bc56f00760f640e4401785d2029c00b8367129e252c039893d07de00da039c3671296253c22380730eca067409e8934814b2f44001401786ce005c1e9894f0e7a252c2e680730eca111c126914925b22524049c713229d01ce1b38073002e106449f4073927e0d9c4a5807312921864449894e80e70d9c4a7843d129601cc462894480e70d9c88b892f0e560f244a7875f087a43bc8b080bb0c26512c4a588a3219e1574159894680d7177405d406586921a0c3b786c30dc901661cd8300807b00340038ae90b3e2a0c8e0899c80430c64010400d804e003401e806505d20b1c02c801d024206ac09386eb0f0601ac2a785fd01d101ae8288d17097a02ec1f8823113d227cc4f683eb01be531a032c0650176040401e800d004e00742ee84bd28d23d4a032c4cb020200f400680271812007202dc3f901f500f605880bb0126016c02c802714be1e0c01e86bd05ca01ac0f0403d80e6016c01e85a70de6426c3c185ab0dd6003401381b70c9a1944074806505ce324a035d0c90e2a1cf4052403d80e600f42d685b90b76003431d86f703a900f6006801d00e6016c48380c10192345c01e86f321361e0c14886f1012608ac31d86f7036e01ac06987330d360d5a069c3210f3e182453e83ab06a501ae15e92a704be153c035860914fa0e1c2df40c1801a00740398027136e1bdc34581b6807b02c40498027007902c6049800d004e12f42ee94972122011c00e40738126016c115800d004e01cc07a8065016203cc3c180c101763c7c25e85dd292e42f4277903f0d9619c4a14933d152e0aa40ad40c180b61e0c049805914be009c172873d03c2432438a9227014902c602d807300ca024c02c85fd0c0218a42a692b90b7602ec32781f9086e07842e88a5f05ca489c72540a5a59a124c0814073814a193c05285fd257218a430b8d170126016c02c8027046227cc03982eb07d61cf491392cc814b0034052860f00b61be435e8d17012601640138783016240fc11883f114be27cc17583eb2192541a058c78300b6003405288a9003a032437c86bd159e184468b809300b208ac0138651041e048c95f8a5f1396154c65885bb096e02c43998d7b0f22052421b814b03c226d417240b18656087c53e83b9086e0b942b686370e7a54ec9a889f102ea0e9a052c54d0aa2169c32981230039024e006802720a2175c0499497217a1bdc277801d02464e9a049c00d003a18943c185d720a2016c02c822b004e02a49bc8adb01b202c47f880891976024c37b831129aa154c6588acf098a05743ed801f05ca10dc0a0409380b6003437c81b70f3e02a46e8802720a22b6c7f88cbb1a2e02c404485d70c4a4de406c860f0a8a024c61a80a50e4a1cb415f40a58bae18949bc8d831e4604fc15e83ab2075024e2a2860f015237440138adb1fe232ec68b85d70c4a4de4115800d0962482c3308093003e3c8c1fa819a8127175c2b7863b0cf201ac81d8d350182464a02dc2c7001b029402d800d0c9e04cc006864f014a024c05d805b0bfa4ff417482ad01ea08b411e80030d9a1b140c940a580b6003430085fd014a153c2dd864f03ee0ab40978064814b0174006803f012602ec31286290c2e009c0018097012a1b141a391a51a2e0fac17589f32a0e01ca049c027001a189494e85fd097a177495c86f709ed016e013800d0c4a4a742fe805b24760d54a4b405b804e00342fe86290176016c1aa85510dd6024c68b8127046227a44f989f10cee01ca049c0271812016e02d8d170126048c11889f3000e0ca2049c05b001a193c098405b804e011406980a5001a0ba43278108801b009c02d823b0606003404986f881e70814a7740938476016c14680f3055a009c02d86030de61bc411d80930c76257c10a80f48477024c02d800d004e18ec07686f90f061bac37886f30c0603a40928123041e490c156805912be0cbc10ac227047a08ec230857c81d3345c828903f046202ec4f489f313e219dc4f640df906a4942049c05b004e037c074833100b6003404940df80b60034013829d01271be444082ac80b7024c00686f9004e037c10a905f00b602ec00186c503f9085637882ad025a04bc48391af041e12f488a40df8126003437c86f105d2037c1568075120e46bc25e8f3881bf037c049c00d0df2024c01382151a2e544c8aa82e900060c0411082f5020e249c02d8c08800300041a042cb80020b2a1c0c00107010fce00083f286570004195438580020e120a2c001028910e600087a885f7000417d42ed80020bb21b2c00106c90bc600082f0845f00041174241800209020b6c00102d910ce0008fec8863000422a442f800212a2215c00115b105860008160884b000449244218002284a20ac001142d102e0008b0c8813000447f4407800249aa200c00110b50fde000842e87eb000464f43f180023d021f7c00121fd0fb60008f8c85d7000417543eb800222ba04fc001013d0f960008c8a879b00047cc43c98002217a1dac00107dd08660008218842f000410b43af80020fc21d4c00113850e9e00089c6874700044e443a1800229221bdc00114c10da60008a3886cf00044a0435180020fda1a7c00108d90ca600089e4862b00044cf430180020fd215ec00108dd0856000800d0df21bcc3788093044e009c10a84bd0bba48ec27b929d0d32) (ReplayFast.packedGroup 6 0x17846a4404f808e007402480bb20da03a402781d1111a05a414740d9808e03060e382ac809f13641474049808e01b42974047808e012409d82c68093012443788030df1012602381f900020304023c193024e00040a88049015209bc66680d9100a1ddc0378ad7008e0a3426d80bb009e27d2024c001058e01141098193024e1a8c0f08161079224340a8877310de012411c815b2539064e0c9823683c30b1c09580010eca406c0f0891c832708b40c98ccd0239064e11b819300de000445488010a55064e11680cb018a08c410e81928463000416382d92036058210ec8a5023907f60f581ed05dd07861b588a4838f00044ee877682f319a42b9847e81af040c2b3837a800318b431781e1253a05e400081c701ae02ec0e884d901d1074621682b508bd035e317817903c218b494e80010092035c2fe81c7045a04944b0865d0cbe48ec8d041c78c5e05e40f0862d253a000402480d7199a049c11b404989f602ec0b48ccd04be07f2000c62d0c5e078494e822702f2223400080bb043a01240b4c0e909b6108c17e832481d305a415a82c11f9101264468045199a242c11f86f709b603a415b891e80030784446869301ae18b4317929d02f218a43b6800310de090c156812d00921dd40d582ab03a2000453a81690616147471540d78c5a18bc0f0929d02f218a400b955b041e02ec0ae87750bc2035c446869309f212f450f81c70555035e00b820f0176556c94e815d0bc213dc25e80030236287c06b83dd1739083e2b4856514ed0786316801d00de0b1c054808a83a30ad41608fd31f9202e415682ab1d160d7c344801f14be3eb420d836314a22e742018475082d05e6317828f02a30ae4666815082d3389415b8e3682a3054463a4147951e07840a380071515051e0f0814702f22a040e8838302d107460bc8a81028e29143a081e111d60e0c955951124c2005c53c889f0176439c7bc865a82f307440bc89f1028e23ac08086bf02d105e60a38a45151e0d941074147828e0784118817913e108c61188a8104ff00340c34249800e061a118ca8f0462005c0a390c114aa0784946843d07061ce4545802714f108c60a390c103c228345478361000e29e49558a8a841f4c5454541df841e005a0a3c14703be005c107818683bf07840ef8a8f0202001c10c41f5908e432caa141df828e08145458a8f0402074600b81e12a12039a0a3c14706ca2a2c04d810102d3266c0f08a45151e00ae2e7843f02ee0f145c283171076015c33e889b113e44043ff90e709762e4c7fe831f09be00aa0a3c365028e085c04d8169135a02020b4d15501de2a045458a8f03c24aac1b08a78828f0d9410b809b03c2283454581e114aa2a3c21e8361118a29e205bc8d711de0b1a04bc5e1017502261918a950fb101e613f81df0ff228846d1403b81121bdc03c801d081201bc066808927c61af416380a9235a04ac1e480b70e261a3c04b808523ba061c3b990950bc6074401d8c5f18d2318c28e89e8812f000c204801d019a0d5416380a9235a03240958485012e46e427789e913de27ac32285cd0ab2509c755884b04ea536a05bc00308121af40668355235a03241e480b7090a025c2ba91b9043e13b427784f513d227bc4f583b90602186c2ac8db3031e141a05bc40900e200540428cb10176061c8e28a1513d227bc4f5861b13e645dc4269525080d022600e806f019a0d5416380a9235a032409586f901121a341c58b0e8113007403c84090df201bc0668355058e02a48d680891d563c2c76f8279000502264f7806f003a03344f480b7058e02a409585630ab202ec4f580892476061c2fe86a700a101e600e806f019a0b1c054812b07d2023c0a38079250e197c07d4147858e0074054806f019a46b41aa812b0eba05642ba80c9010603d40bf808f07d20f240a3837706fa06e454e938c80f3007403780cd06aa0b1c05491ad02561d745d883e9271a00740668355058e02a48d6812b0192020c07a831d011e02ec163801d0152000c8d6823113d227bc2b186451d7e0984755406f803a0b1c0378ad701520a6c4d3406f858e0074054806f008e0ccc0fc80d880df01e40b481f500f20a340378421058e00740548027100a0ae41be837f09b602ec215820f108501e612482c7003a02a403c8805161607d6037818680f309240db87250e5a01c4146806f08420a6409583c90c560a742c181f501761adc2b880790ee10a765858186836f0b1c00e80a92ab624e431581b6849301bc163801d015250d48d7406f858e01bc03688a902e107d626d82b880df007416380a901b2011c14688052ab61e0c15c84db01761fdc037908f252a0af40568f4880df000c0fa807100de1724180822101ab092406a429b824e0472146cf29056e3ca41588f4a84bf137c26c8de3055e36e211dc4fb017635fc26f84d91af908561a5827c83f717342e38a8483f301b445341f79f8a13747e541dd89fa02ea0eac3af03f506de58595a5013604720d5c8810795066e36480ba832718bc137877682bb026c116415b86e2203a0a0cd8f1b164f746cc8d97027b1b4c0324105825e041400b41298252344400b40f381e60dfa090d11f039103d60c080de81e70e5c1be403b824246e401d863f018612143468bfb20a903a614d8fc881bf46e42fa40d3a0a20772060c8a90a5502c638c802a814f)))) (q (q (ReplayFast.packedGroup 6 0x4bc00b41318262005a042c085002d07e61528016819b033400b40cb8196005a091c123002d07de104801681d703ac00b40ed81da005a077c0ef002d030e06180168193032400b40c5818a005a093c127002d020e041801683d3080400b4125824a005a0c8c6ef0321078e6bf827c82f304ac0bc41e1839e1092079c45901e5076e35e823a83af09cc96441d58d660c4a0e8c70704a505963398164811717ec04541cd8002246a040c00101010726349946c838f000421041b78002075a04ac4cb012906ae26584b2817713fc05d41a189ee02ea0cfc4f90175064e24e80ba82e7128405d417189d602ea0b7c4a3017505a624f80ba82cf1b2c05d416189da02ea0aec4f50175054e27980ba810b021405d4087810e02ea046c08d017505462ec80ba829b130405d413f897e02ea09dc12b054504de39f90fa825b00040c34121a27a2af208dc7230642000448d87528223183c3088515082503d60c4840e80ff01fc0008765139e0ec428782a281e71bbcabd40c18eae0302072c55b26b503063c18146816f1db40c340b38032061c055d117000211441728a5f262a18647fc8369110a211c1f383a102a61a7c19084370132248444b92090dd60374658401980320da498a82e48033007c00c85cd03b6297c17280ad0e363fe439e824d0e96211c35e92f1112d00660c38001025601fc00c8765139e0ec4151850f01330b94105808f8e7a039200cc18700fe176c316801f0256026404787132b3616343bb8019080a1a641ea409990fe0e845f082e4811f007c2e682e525b20f5c0014075880a1dda01dd17f009a1a647ab877720da00ec11387630ec219c201dd17f253a013434c8f5720da003c01d404780ea010609680168077089c2ec87771bd61012016ced706923b9a007c041001e00b434c929d1eae445c636402d801e4f8c020802d0fe61a549058f57158e13c42758773011e445c0958003002e15bc04387830076011c0df83cd059609cc92c801f079e306c07a929b1cd6046c1c880b30b3e086a023c56f0b6e0e540bf82d3059900ee04791170256000c2b78087034a06cc2058219024217b40e6804f059a0cf41eb86150dba0ce44338acf0d62100c1c782a106b63c5c1798f42805b00b42fd860b0eed00b6007802d0076069c0d0837e8077003c020802d222e12bc0018ac70cc219741e493e3083e1d1c60d83e710d203ca016c12b001e0104016803b011e021c9af8025059a15d402387771eae19843eb8241043e06b42694047a38a17fc30287650df900ee007922f0c5a2f7401d858c805b000401680c3003900b679c80410036003c016816f035a18b401dc2c5022900b600080410036003c2c68ac70cc2007c73e8e93066e0cd41c887650d0d003e9f18041000200b4007803b158e198434a804702d60b1c3fd81e4808f02648d6801c8077003c01693e30076011c093809980060d449944047805a007201dc0030c5a15bc007802d27c60004a37809907b247cca7f8cbd002a017c0308477059a4e2c390835110f6078c15f91f103a9003e0168041001e12c491783b10eca0104258865f222a0a7c163400f879200b402084f109d6003c2fd862d0c523d5c3948047060202cc1be93cf00760242007c02d0082003c56380ab0602010401684f109d6003c56380ab0e521ddc30583c901660df405b93cf23e502de00e8127207e00ea059c397293102ae39480479bea0de2007c4f1079200b49f1856f197a425439587650ec2003c09593ff27aa10148f883a5049d003e84a8137197a15bc27883c9005a00040078085058e08ac0b9400f8082000400781c906021d1420240379d32067c619402da0da4a7434c8227008200040168037010a091409b8484806f00b483680410d323d5c94e8037008e1dcc57b85d90bd9011e8368037253a3c7400b802d09d6176402086991eae034c9af83552a3e02ac2a787730bda4f1c57a811a806f00b402086991eae4a7411393e30eee181420280b3006d00b6836929d0bb2010434c8f57000a089c9f182ad008e45fc12287772036056c09b87550c1e1014106923b025e00b43c186f9042e1e843f181af02be0532016c00307c208841ee83a90fc60e8c0168314808f41b427580410d323d5c94e800527c645fc2ec82270eee2c0c3028405008e059c09f959f01671ac437c4047802e056ca1b81c9020e1d141104001808e00740008961008e007434b80c1008f02cc0548001008e269a059c00103fe011c163955b233e200428681708147363435281111c01022e30480050a5500060518047000202cc23e806f058e259c3b980a9011606dc2c089288167028c00080b30276054430283c9016e1dda0a8c0a30166084c02380012ab60aec7fa860f100205c209dc045008e258c0f040b38146011c8d540a38002028c00e82ad115227743bb87830d2e04ec00580b3048e0f2430a413b803a000415689dd0eee21444548047235e0a5c337815d06b24f640dd84390432074c2d240e99b76136426f8db881b33e7c7ce84db1b79012627d80bb009203640fb8dc681b3136426f8dc4809313ec02480ba809f07a40fe40499f96372426d8fc6808f011c00e80d90d2e013c02482a7048501263c180d9008e00744618047003a223406c8001009e1dcc4288049055a028c0c983c906e21cac94e812d0356145430a81eb042e) (q (ReplayFast.packedGroup 6 0x363400b81131b2500d60168009005200cc1df80351d6e37f40878016806b09ac0168009005200cc1df80a3002d00ce18d803304ca09ac7504033805255ac75b402d80520024016811d006600d42d3815d00723aec0dc81fd0052002437b8ebf003a3b0c7629015019a39142a993e30a723af428e8a728073002401a815d0b4e00b408e8045037207f401c82610dee00747579015019a014c2a98116806b00b408e8035008a017c01cc0091d42018437b801d1dc63b9436880390a2e4f8c3224039801202fc05080391cde3b740d693e302a607f4066406186760d6c1a881ad1cdd017e004802d006a098437b82dd1d61014e7588eab27c60d547548e430aa2147429c8a72808b00cc8cd8ea4806b00a475f8009005a00cc0148ebb1d3a3124623822b023a00740ff8ec301521bdc76286d1006a0d44180833b031e4c7ca4981cb1d7900d66248c47035a069c736931f06b600d4a4980bf0a3a3af2019c02900663adc13a8e9c806709a41318ea0805b00a401680450066311c627826918ad011600483bf28ca00fc349815d221e199c082805d041a02bc526869f053d00ce00483bf007e51940168693079200cc0228031041a0412022c009149a017c0224033805a0024a3283bf111a00fc0a98105041a00c41f98ed91df63bd47018ef70d0a00ca018c15902fe06fa016c00928ca00fc1df8693039200b4018806100a60584082805d041a02bc507830105c207e434f861101ee257c2a64053807e014c0d3805f149901860dc830080a751941e48693008b4c7c8874031989e00c45e0402d801251941f38363039200fc9ac83bf020a01741068a4d031205240ae8601238a194c0c34029805200b4a588008805b0424098402992a200260048029008a55b40168029117a0024022956d04b64fa40148009008a55b40ee825e808b09b41308eac805b00a445e825b03ba4fa41298045005a3f0c05782df210a29f486086b90a9a1c02022c1dd0052094c016936d015900b610f83fb012100a60328053005a096c014804505864fa412f40458052096c0328053005a00241568061007e089c5488399008a00941488295043e024434583fb05ad0116030803f1e3a089c0228461183603d432e946c808b0e741cc82ad043e02441fd8f051e020d243b7801f028e0dbc0d7402980ca014c016800904b601140148128808b0114161935902820a147878f111dde04f4768406580a608dc09a86f880a7002402980df056e0cfc1368f0e80a7096c004802d00a63c74032814f02863bba0a7c26d1d72050e1a4801e81bf096c004802d00a63c74032803f06de08f4404814304da3ae4761876f027a3ad416181470d12037c75e413d87fe04f20a1cec11dde050c16182d082873c3c3b7803f028e1a2478380df9eae00ec4398776805b002412d83c700a63c7401680659d8e09b4788402d84b60d8c004802d05121c4c1b1908300a600fc0328f0f1c0e3c1c3b78525028e49ec06f8e73069a07ca06fc14327b501961368dfd1d7a3b0c3b7849b0aee15e41118808805b096c1b18009008a091432e802d00ca014e029828528210196330865d02ad014e760826b1b2900b6004825b005a079c404835f003d00b60d68de48013096c7708009181a3adc1338ea1005a3b2411b8f1d1dce3b8c36980531dae4dc40324053805a3c747738ee30ede3b2402983631e3a051c8e2814f0769014e1b1821f032a0ff41c88eda805b3c74773803f0e3e3b8c1168e010ede051c117802d06c62114841834d04063b7493d8502805b087c7738ee30ede051c8e28227189e314476b802d07f63b6c12b87770dfa2694009834f00a6063406f42579dce1dbc0a3862f0c5a4a7476e852514ea080c1b7801e845f3c747738ee30ede051c03883b9203622e430b86290c5a4a7476e852514ee29d4101857904460dbc0d68bf5005a08ba004c25b03ba3b5c0048399073a3b6c1fd821f200602b2014cfc30df100260ee8ed704b62a4412b82f505be22f409480091dca00a438f93591dc64dc477386d100c9077612d8393078e2a4445e402984ba00a4400923703ba025c180425b84de3b8476c82871b1a09c412d8eb684df09bc141826d089a096c75d426f9df20a041348d951d82096e030825b0d6a1be212fc83f013b103410f409181220274a144091843e3b5c12f826f1dde02440018eeb05064fa4774426f92a2097e0018ed71b1e04a413b91c31d45024600183fb1dae0a0c0488ee8835f47140a4409187f206bc1fd8ed718aa314c21b883f07f20e7c1ce8003186e0a1413c8d8f1d4601846f481b9007e1c7ca148091025d094e77f8ea704f23b6a123c0cd042e005a100c14d0401029e2b18fd90aae0b8c17b80a68487068400780ba843f090c529821f0005040628481008487295c00383a08483340407e800310262f4211fc7150ada1cfc7ff8cfb1ca621fc03884d109220dcc25b819e847755341f1423991ba03ca0b8d0550b7e02540b8423180e6154a052c8531036029210fc3a1060a295c1f6831723450876066801684371a540d54219829a16fa03bc3db087e456c1258ca500ed084e03981a0841304fc0d04077878a05dc03b830f291d080605d8fa1033d0406039854e812b040404a40918202024207bc10101ed03e608080f883fb0404a0d41338202086204dc1010135005e0998016825f) (ReplayFast.packedGroup 6 0xed2043c9ef1486014e860821e806f0cec01b8e7c8077001400e403186f615741054005a10600c494e8005007618940ad905103be014c3258063801a0262029c00307ba0c3c02a8fb0809f3bb48c08c2e807700c4027400580624a7401d80050006051c1f98053013618940ad800d00aa018c081806785ca23e4105406380060c3c7d84055801a015407880070ab62a0a02ac1030ab6082a029c003000a034c0344005806200ec0028186809b10740a3403d842e0022002c0050d320134018929d0076419c029803d043e051c82881f7083a087c06d83292832019a01ec0030012000c02a8217007a0eb421b800d00c6019604c832880c72ba4124899d150645940ba9262807b015410b82bd02a20f2400183f328b202b47b38faf05da09ac01e405583ee061a029c031253a01349ac869928da4234027c03b030d00c60138017802e0e14016402981ee005e34c82270052009c00b8087009e06a4a36815900621f24286857f030d013e1138029002e021c0a981f9004e013c3e48699009a04241e4800502fe05c437c86b10d32013408483c9000a089c1868bad030e073c8b0817b11e22f22027c029002e009c050822710e614c489f850d014649e41b59161030d005e0508699009a06ac4488713021203ec0b19117004e00a40388017043e0f2400284910006051c362804f019a014c02a90630061015636285d100e2447c25b84e3104e410c425888715a21d341ee837a80a7174439d90eb0e9607a443f8887111203f482190e709c62b442ce837b217227ba027c0030d32013436285d102120f24002809520aa0174031873b0e96221c444904321ce45f4822907114fd00a601380a10d32013408483c9000a089c0298029035603ec07480550f92009416782ac8053014c02686990212005c1e48005044e00a437b804701760ab42dd814d019a2eb405a804f026500a6029804d0142005c1e48699000a089c37c819b00ca44fc161867b00521ee2032c3c9000a2eb408c861480a7013434c8109044e036407581ab00a61be40cd830c80a7013443982c30d32042400b82270dee1b54032805303a20dd43e340eb82c603ec0dd81c1030204ca032c613009a028434c8109002e0f2400282270daa1c3ca1e876b24f2224438581ab00ca1f2443940478586257c02340dfa6b21c42050c0170c4e18ac3178491028e087c20a841d19be297a018c699009a042401880de802f028434f801701be031c14882ac81bf1a640268109044e00940c180b5014606ac07d9140816b06f4a3681c2802f009c02680a10d32042400b80df0792001409981d3175a0ab40ce869f016a06cc1068145020d02d605a81f1008d02d60c081d3071210441b181c08143005c001802700d3026c0044017816a005c092802c802f01a4066804d016a0ab4148802701be089c00b80a1004a0fdc3c840a180d202d401380eb048d01a606f80cd016a009c02682ad02020a4c89f83c90d32001411381f902121a7c050802303d201a44ec80bb03361bec151870d07c904060268699044e06ac315810102121a7c0b180fb041a0d740e041018202005c1fb82170f2207bc07587be8203017452640fba6b251b487940e9809a1a6408481831122058c1b881c0816b03340978041004e44fc1c280cd01be0f240268699000a089c0fc869f010606ac3e0802501d218ac05a8bcc81d3247459a834481bf1d9402240d9819a21ca06bc27d01d2036200cc01f07a60dec00c832881ab040c06b855b001a082a067c873001e101410485c102a202a6054837b151a0c142c740a99a7a191c97688530aaa0b9203ac18b0821005608280150b2218bc00080c700ea02a429581932532420c02840a9802a164403a813f03360244293929902a2068203ac0150002033c066865d004e18bc095805f00ea4a64119834301ee075c33d85db01521be4357931f077a000c1da825481531ac435981010b7d01d600080cf002a19748b082250356420c8b086050c1622e400080c7002a19a400f82c70272374437c86ad0d560d440d19134802b18bc09580151172458403a8763044a1a6407d401582560054054852f0afe142c19c821b009a0072054c015004e007c00080cd01521be406a865f0a161bc411981171946037c10f41018c7e08d46738c1081ab02a437c8001019e00540958339043655dc37a40a98d1e443c00a405f8abe017a03eca8d14fe08e45214015804e18bc00f8001025600540b38233080a044c1dd83390276244408287050586033406380cf021e000c04b867b07ae01f40aa802d026618fc1a983b7076a0354667407da92605846d0852a802b18bc000812b0df2044c19c86f50c7a55dc8f78509020205cc0b4807d0276031c0bc82f90152033409480148153480c054401583b20054830412982261be437a80271cea074c08bc1330059044e317933303264992082c1050a5d043e00f816b013639aa084c0970bb606aa082d083003903de04d802c81bf1064105878105c9028e04680a2817f03240e240a98f8a0402051c087004902860fc821c812317f4945406583060862030d155083a087a02fc56914fd014e09f80ba808b009c0c340398496290a01ac42906f500ce0738a7a805b0024001402982560c3491187c70e0a0dd40c34009805200b400486f711b500b60148009005a00cc1df80351ace))) (q (ReplayFast.packedGroup 6 0x46004800b001e190410b80d3002200a401780ed026202d406e812314f604b432480170dd60052017c009005229ec0078221002215640018301194100a6008800f00524aac015c009132600ac51e4029802214dc005800f0c82085c06980ed0262050405a8123025a005c00e8015000a1bd40cd827c802b1be400e8693033601d406682a2802300240078641042e1734005801101da03bc53989950c36191c423884b219620f4541873d088e47d49148e608023003c00a8a3f0022265200ac00f0c82085c110800b01de01cc118854f0dd617f400a8a470022267200ac015028e04f4389844710b900567bd8ad0801f003c00a800703be26740fb89f302ea00341208a82804f002453d8a4726a623f4035823e802f01b41564015802a27bc00b8a43001e013c0014017830e005410b800b002e2a341f380cb020206144f788e300021c8c0e6812f1242043c012808f021229fc30880a0802f002400a821713de238c53b800f0016007c1e98445084e051c546873d011e29fc03f8a8503f6187c7b2871b10fe00a47099046802b003c0f4899907be17540058a8d0c6e1cf40c38447002a290c0bb8017003e044c542856d091220f488087ff0b423ffc70b8b9309764bd426b80b0802f111c1ef8e6900ae226c09b883d13790056004800b01b207a44cc80d30c7e29dc07680fd016a03bc00f811123522c5c542400f80620ca4031837a801704ec004800b0d7a003c00a8119002e009c2e6803b005e29ea01dc0090832224c41d801f1a7a186c1ef91171325009e08c8017151a1d7cad48027114100be30d864710a6009e40d810c802b061c007c1f7001a1e0c02680648017003c00581270039004e08185590415002e007800b0cde016a007c009000a003c024827d0026077c3c1864f0ca2027c0a3890f083a3dac52f8003085e21840814013800a003c009827d0df21bac02382ad01ae03241fe8215002a1d8400b8419003e1c8c00182f50422249c0f4805901bd005e0048026802b051c09c841d0c3a172c32381f505c9004e005800f8026003c09386f9002a0ab2007c03f044e1974334800f0489005636c86f500e60472009c0090026007c04f84190f06040c172837b0ac6113a009c227001e000c08c8013028e1c8c3628145002e02ec7ed401380121db420e810305ca268c13f820a801708a4009800b0085004e00481030df202f400280470092035c15682d50246078c0ed8e670a3a398a005c00f00160b1c0018005060a0122007c00b024e0ab2005c009025200bc09386f90db203ac15180130016046435986b1002a051c0078783000600ec52686c503d206940da80c5153100ee0678209212a170405440158d6a1acc37986eb0eda00ec002841d0012040c10582e50862268c00a403b8012046420e81030416000c49580890ab20314018c1f706f500be37c80eb020e030c020402990fe222486590e71cc2191c546402782060b94462837a802f06cc1804009804e00240c3401580d60682004c03100120c1c00140098012000401d8027017200544e2862f025600c4014801701ee14ac1129019222e19ec93280910d4e1c4c9ac87990d561abc0cd83b300be01f2014c009000200ec01380c7017218bc09580150062014437b87130e561dcc6b7802900b61a9c0cd805f022e03f403e4029804e00c4000803b002a0024063862f00a2000c034877301020b1c1e486670a1601b4887852b0232025c0a9802907ce2bfc09980d103da07c45d68aaf021609ec63b4029993602ec8b84009804e00c4000803b000601a437c8015005e00a40048079017a093c07e82f480f3009c00a83c90c5e000400b918d011614ac80c816503aa1404866911f2a3900a600a8001006201240148078805f009c01880010076000c03486f9025600541f382f5005e01240148858805f01a41f38009036606b40d382c9005e07849b3407d829e07ec9a9807d208a212c429883d0f621d2ca46811f09ba065c520414f88660dec52f820b24ba0b92023c3f9008d0446088821e8293334c10f411b8236087a03fc07f043d01d603a821e817b0fe405e4143a326087a0a0c16d043d03d607a821e827f06c410f413da036087a09dc3f9038d04e61fc8414826b337410f4131a702087a097c1b7043d04a61fc89a882430fe455b411d87f2426a08cc3f907d9012e025821e822b20a410f41139c36087a087c753043d04265d7821e813f0fe404f410787f2257a082d24b043d040634f821e81ff118410f40fd8b92087a07dd0a3043d03b68aa821e81d70fe46e840e98ece087a06cc765043d034e0e9821e819b0cb410f40cb8642087a062c3f9069d02ee1fc815e816b119410f400982f60022040c729002901be1038368808b436c10f40318062011401d403d807a03fc0fc8040807b00f4001406d8526087a022c001008900c605a8031019a059c381806e806b00042148146806300c405a80cd10de0ae2018c0b5019a00d40918001028e10a401380310dee246201ac0b5019a00d4098888d023900d601380cd00da00040a380c5019603740e38081085200d422880310c3a03bc0768329004a1a7c19380db024205d49ba843719b102d6066806d000602d417f8048807700ec297406f80de020205ac1270059028e148821e81431314076854e81331bec386870503ca04542c283011122) (q (ReplayFast.packedGroup 6 0xdec08184cd109240ac228807f01fa0e0400f400780120034001810306f6186c17295b7001a01cc92c81870012001404b800302060dec30d8001022e0b9422882430d7a059c0cd873d1b660a8c1dc81150289001600480030206000407b8783028e003403340038002001c07b800f000600240038001000a083c184800100f61bdc6e38fcf12a207fc9f9809500ba3962007c0070002001408b8011151a111c184800f003e000c36288bf08323ef405a8a42801f000c1ee80090006001c0008005041e00440078a4307ce1b147f0400f8006000445f8005801200440038a8d088e29dc0008309001e156c53f80730026005c52180050486051c668800311420f0c8b440058012001c0088017148600540098a770002003c2ad8a7f00e6496431e88e30612059c0cd800315ba0a8ca5180390ae627bc0c085bf179200140468019003e0ed4a328036800b0024008800711c629dc000800f0ab629fc039925902ce066c15180130ae618f400a80171486528c4f781810b7e1c345e48035033e001404c933d03c9006600186bd00e2524c14595870fce07ec4438e16802f002400a8013000e004453b8001001e156c53f807324b218f44718185002e059c0cd86fb29960a8a00bc009000e004453b8001001e156c53f801300e6090c0c34015800e00440008a8d0612266400a889513dd0056003801113320054521800101362a34184954900a5005600080770005004e0088007151a000418480970136266444a954904a2021a007c009000e00440078a7f00e6496400081170c7e238c1848cf7030e03dc04b8181048616fc0b3819b0df6000c12c80391eb9003e0048011000e2a342238a7700021bbc6b0859b001d001e004800d00020c2400380551506038c00982351cb1004e000800d000e2a0c07180f10612004c951882f0f6226ec4ce82050059004e000800d000e1e0c0a3830900d600b4102864f133a004c11d8a4700c20db45668035040a051c0f881eb083a00242b7806b0c76044430a80e9002a03e400d80af008a4e2c21a813e802b15bc4ec814d0e8a067c0b7804a802700240038001005a08144ce83df00d60034541863501e21e0c0a38a892352009c858841d003e02d4076814b019602741b68135041a0804011401180220f7400140118002004444490e725c60052008c011000219040098017002a4b8c429881b006a001400c80e70e260004a6b89f300a6026c00e8a892b0e557c00f862d0e2e051a00ec7150e36051c07e801e8033000400a92e310a6206c08c9120802f005c0004013802200040098017802a4b8c429881b002e00040708a46802f039c0004015801200cc00040138002039c00487130002190453d92e30612214c40d94d708f627cc090863f01a6014c04d8013003e1c5c38d81471512024406c8b1680270f9c0a1401180121734000864125b21d343a78a7b0d7a1cec2cd935325c6214c40d8011003e0c24a6b847b13e60484029814907ce026a008c0010022051c1848009000229ec9718853103621248158847105623cc320847b083210dc2cf818d020a014c06e809b29362a0c03f8a891652531c24880970425004632080b6801f42dc730400b81f602b2000c02d00120044009800b001e0004320812301da085c19482e50206186c9d7884721960054055948b028d00060088369001e0b9400093150651000600480110002004c1b482e50e82003c081861b08a2030c0648123001607a406980db0f2a173c0bb84370c8e5654423884b0ffa20f4880822125ae335425d8d27229a05f433e84d72739004e004801700260044007804102060b941b4861b275e4c544238329219603bc079820a802f005400580130022003c3208041002e03f410b80b30651005e00480dd0206051c1728cc72466082c07780ac802b002c008801f002a1c4c38b871b028e297c316813c802b002400882e5001e040c30d86410b9a191c425883d003e4b6417881e90031004e00483d100020044005801d055a07fc00280a30026020c0d481b3020603fc01280f5004204041e0801e80270024009812500e2004400786410016040c10b80db099a03b44258369220212ea009c00100160ab4051812500e2004400781f9010a005400980090c82040c01e80db0006186c076864306d10056004808503f20004005801d000a0494008800f0c8208c43458103042e036c00180ed05f61004180838c80270044007800900250006000800f0c82061a008c00f002207a40568015002e0c5c89b91730005005e004800f002a00440f480ad2466051c00580d9049a00a400f83d32a36005c42e809314e900a60088185001e00540f480ad2466051c000800b0202032c1f380bf023604248e280030e260f7442e4017802207a40568015001e173430d8647108e432c73086eb07a6489c41d4015801200440f4800f0b9a29ec4f9861b014a191a008c009002e29ec00b800f002a088400884cd108e20ac01480a7133900a60078011099a214c40d8017002a291c21f87491506003c32084cd1096440441e88470ffa158c10b863301de26746958ffd05b6303a00bc00f002a0884008873d0056186c2668563108e36cc86586bd088e4bc4730401580120044005800f0c82085c2e680ed01ba03bc00a801714e6111c0c840178c36158ca928002802b00245418c8114f5) (ReplayFast.packedGroup 2 0x50012000c06a8000800b002400182e5020600040028007041610cc377853f108e002c0cc837a80170024001810305ca0004072882d113a0304748843708a6002a003c009000600341bd80070206186c0008117000a0b94adb80b7028e01bc0048003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39023 : (runProg 6 (evenMask 217) (s39023,get4 s39023 0) p39023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h104 h118 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R (R (R Z5080 u14 14) u78 78) u84 84),Z808,Z808⟩,⟨(R u30 Z1473 30),Z6126,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2317 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1006,(R (R Z5176 u14 14) u78 78),Z1006,Z1006⟩,⟨(R u128 Z1661 128),Z6312,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2526 49),Z7216,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨(R u23 Z1203 23),(R Z5383 u84 84),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z1889 u104 104),(R Z6484 u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2908 49),(R (R Z7373 u16 16) u118 118),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4903 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨Z2195,Z6754,Z2195,Z2195⟩,⟨Z3237,(R Z7570 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5101 u14 14) u78 78) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1526 30),Z6174,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2335 45),(R Z6972 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5235,Z1095,Z1095⟩,⟨Z1770,Z6358,Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z4624,Z380,Z380⟩,⟨Z1281,Z5481,Z1281,Z1281⟩,⟨Z1959,(R Z6546 u104 104),Z1959,Z1959⟩,⟨Z2978,(R Z7411 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z593,(R Z4939 u84 84),Z593,Z593⟩,⟨Z1397,Z5992,Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z6787 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3357,(R (R Z7619 u104 104) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R (R Z5132 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1578,Z6222,Z1578,Z1578⟩,⟨Z2435,Z7051,Z2435,Z2435⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4130 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u30 Z1115 30),Z5301,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z1819 107),Z6396,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 Z2637 60),(R Z7315 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4758 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1310,(R Z5652 u127 127),Z1310,Z1310⟩,⟨Z2021,Z6624,Z2021,Z2021⟩,⟨(R u43 Z3018 43),(R Z7449 u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z615,Z5012,Z615,Z615⟩,⟨(R u60 Z1417 60),(R Z6038 u16 16),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R Z6819 u88 88),Z2242,Z2242⟩,⟨Z3434,(R Z7664 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R (R Z5152 u14 14) u78 78),Z990,Z990⟩,⟨Z1601,(R Z6268 u16 16),Z1601,Z1601⟩,⟨(R u113 Z2508 113),(R Z7152 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,(R (R Z4169 u14 14) u78 78),Z309,Z309⟩,⟨(R u23 Z1157 23),(R (R Z5362 u84 84) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1858,Z6438,Z1858,Z1858⟩,⟨Z2751,(R (R Z7338 u16 16) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z500,(R Z4792 u84 84),Z500,Z500⟩,⟨Z1327,(R Z5760 u127 127),Z1327,Z1327⟩,⟨Z2058,(R Z6696 u118 118),Z2058,Z2058⟩,⟨(R u109 Z3137 109),(R (R Z7508 u88 88) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5061 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1433 60),(R Z6088 u118 118),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2277 107),(R Z6863 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3498,(R Z7754 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R (R (R Z5086 u14 14) u78 78) u84 84),Z812,Z812⟩,⟨Z1509,Z6138,Z1509,Z1509⟩,⟨(R u109 Z2322 109),(R (R Z6928 u16 16) u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨Z1010,(R (R (R Z5182 u14 14) u78 78) u127 127),Z1010,Z1010⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6326 u104 104),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7228 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z4450,Z359,Z359⟩,⟨(R u23 Z1209 23),(R Z5398 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1918 109),Z6496,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2928 113),(R Z7380 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4908 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1382,(R Z5966 u16 16),Z1382,Z1382⟩,⟨Z2202,(R Z6765 u16 16),Z2202,Z2202⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7574 u88 88) u118 118),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5118 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1534 30),Z6184,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2358 109),(R Z6977 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1100 30),Z5253,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1775,Z6370,Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R Z7300 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4692 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1287,Z5494,Z1287,Z1287⟩,⟨Z1987,(R Z6554 u118 118),Z1987,Z1987⟩,⟨Z2990,(R Z7427 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z602,(R Z4950 u84 84),Z602,Z602⟩,⟨Z1403,(R Z6006 u104 104),Z1403,Z1403⟩,⟨(R u107 Z2229 107),(R Z6794 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3378,(R Z7633 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z5138 u14 14) u78 78),Z936,Z936⟩,⟨Z1582,(R Z6240 u16 16),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z285,(R (R Z4142 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z5340 u84 84),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1833,Z6408,Z1833,Z1833⟩,⟨(R u120 Z2660 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z455,(R (R Z4762 u14 14) u78 78),Z455,Z455⟩,⟨(R u30 Z1314 30),Z5663,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2038,Z6642,Z2038,Z2038⟩,⟨(R u60 Z3067 60),(R Z7464 u118 118),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 Z631 45),(R Z5020 u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1421,Z6050,Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R Z6824 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3460,(R (R Z7669 u88 88) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,(R (R Z5158 u14 14) u78 78),Z994,Z994⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z6278 u16 16) u118 118),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R Z7167 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,(R (R Z4181 u14 14) u78 78),Z330,Z330⟩,⟨(R u23 Z1161 23),(R Z5367 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1866,(R Z6450 u88 88),Z1866,Z1866⟩,⟨(R Z2760 u56 56),(R Z7343 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4836,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,Z5768,Z1341,Z1341⟩,⟨Z2067,Z6717,Z2067,Z2067⟩,⟨(R u109 Z3151 109),Z7524,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z751,(R (R Z5065 u14 14) u78 78),Z751,Z751⟩,⟨Z1445,Z6096,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z6871 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3517,Z7798,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z822,(R (R Z5091 u14 14) u78 78),Z822,Z822⟩,⟨(R Z1515 u94 94),(R Z6148 u104 104),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6940 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1076,(R Z5196 u84 84),Z1076,Z1076⟩,⟨Z1731,(R Z6334 u118 118),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7242 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z4518,Z366,Z366⟩,⟨(R Z1227 u56 56),(R (R Z5407 u84 84) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z1931 109),Z6516,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2942,(R Z7390 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R Z4912 u14 14) u78 78),Z565,Z565⟩,⟨Z1387,Z5974,Z1387,Z1387⟩,⟨Z2206,(R Z6769 u16 16),Z2206,Z2206⟩,⟨Z3322,Z7586,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,(R (R Z5122 u14 14) u78 78),Z894,Z894⟩,⟨(R u30 (R Z1543 u14 14) 30),Z6194,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R Z2381 u78 78),(R Z6995 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z233 65),Z4113,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1106 30),(R Z5267 u127 127),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1780,(R Z6380 u104 104),Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z7304 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4735 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1301,Z5609,Z1301,Z1301⟩,⟨(R (R Z1993 u104 104) u118 118),Z6564,(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R Z2994 u124 124),(R Z7431 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z607,Z4979,Z607,Z607⟩,⟨Z1409,Z6012,Z1409,Z1409⟩,⟨(R u107 Z2234 107),Z6801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3399,(R (R Z7646 u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u23 Z954 23),(R (R Z5142 u14 14) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1586 23),(R (R Z6248 u16 16) u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u128 Z2480 128),(R Z7070 u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4150 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1149 23),(R Z5350 u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1841,Z6420,Z1841,Z1841⟩,⟨(R u49 Z2682 49),(R Z7327 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,(R Z4768 u84 84),Z475,Z475⟩,⟨(R u30 Z1319 30),Z5691,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2046 u104 104),(R Z6666 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7479 u118 118),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z5040,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,Z6064,Z1425,Z1425⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6833 u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3465,(R (R Z7678 u88 88) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z998,(R (R (R Z5164 u14 14) u78 78) u127 127),Z998,Z998⟩,⟨(R (R Z1624 u87 87) u127 127),Z6296,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),(R Z7177 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,(R (R (R Z4185 u14 14) u78 78) u127 127),Z341,Z341⟩,⟨(R u23 Z1165 23),(R Z5373 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1878,(R Z6462 u88 88),Z1878,Z1878⟩,⟨(R u120 Z2816 120),(R Z7351 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4851,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1348,Z5777,Z1348,Z1348⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6727 u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3179 u64 64),Z7529,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z758,(R (R Z5071 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1462 u124 124),Z6110,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2309 45),Z6891,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),(R (R Z5095 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1520 30),(R Z6156 u118 118),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2330 45),Z6949,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1090 u87 87),(R Z5201 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7255,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4572,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1275,Z5432,Z1275,Z1275⟩,⟨Z1949,Z6526,Z1949,Z1949⟩,⟨(R u60 Z2960 60),Z7403,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z589,(R (R Z4916 u14 14) u78 78),Z589,Z589⟩,⟨Z1391,(R Z5982 u88 88),Z1391,Z1391⟩,⟨(R u43 Z2221 43),(R Z6777 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3326,Z7610,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R (R Z5128 u14 14) u78 78),Z908,Z908⟩,⟨(R u23 Z1574 23),(R Z6210 u104 104),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7023 u104 104) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z247,(R (R (R Z4125 u14 14) u78 78) u84 84),Z247,Z247⟩,⟨Z1111,Z5271,Z1111,Z1111⟩,⟨(R u43 Z1789 43),(R Z6388 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7309 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4753 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1306,Z5615,Z1306,Z1306⟩,⟨Z2006,Z6612,Z2006,Z2006⟩,⟨(R Z2998 u124 124),Z7442,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z611,Z4996,Z611,Z611⟩,⟨Z1413,Z6020,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6811,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3418,(R Z7650 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5148 u14 14) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u23 Z1590 23),(R Z6256 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2502 49),(R (R Z7112 u88 88) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4160 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1153 23),(R Z5356 u84 84),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1849,(R Z6428 u104 104),Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,(R Z4788 u84 84),Z488,Z488⟩,⟨Z1323,Z5715,Z1323,Z1323⟩,⟨Z2051,Z6680,Z2051,Z2051⟩,⟨(R u45 Z3115 45),(R Z7502 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z5049,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 Z1429 60),(R Z6078 u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2270 107),Z6846,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3491,Z7695,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z1002,(R (R Z5170 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u30 Z1636 30),(R Z6304 u88 88),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2521 113),Z7192,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4274 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1169 23),(R Z5377 u84 84),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R Z1885 u104 104),(R (R Z6472 u88 88) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R Z7357 u16 16),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4866,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1355 u94 94),(R Z5837 u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2175,Z6738,Z2175,Z2175⟩,⟨(R Z3232 u64 64),(R Z7555 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z773,(R (R (R Z5076 u14 14) u78 78) u84 84),Z773,Z773⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z6915,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,(R (R (R Z5081 u14 14) u78 78) u84 84),Z809,Z809⟩,⟨Z1503,Z6128,Z1503,Z1503⟩,⟨(R u109 Z2319 109),(R Z6922 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z172,Z3860,Z172,Z172⟩,⟨Z1007,(R (R (R Z5177 u14 14) u78 78) u127 127),Z1007,Z1007⟩,⟨(R u128 Z1670 128),Z6318,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2527 49),Z7217,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z4430,Z354,Z354⟩,⟨(R u23 Z1204 23),(R Z5385 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1890,(R Z6486 u88 88),Z1890,Z1890⟩,⟨(R u49 Z2911 49),(R Z7374 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4904 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1361,Z5958,Z1361,Z1361⟩,⟨Z2197,(R Z6758 u104 104),Z2197,Z2197⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7571 u88 88),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5115 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1528 30),Z6178,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2337 45),(R Z6974 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3978 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,Z5242,Z1096,Z1096⟩,⟨Z1771,Z6360,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z7296 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z381,Z4628,Z381,Z381⟩,⟨Z1283,Z5482,Z1283,Z1283⟩,⟨Z1961,(R Z6548 u104 104),Z1961,Z1961⟩,⟨Z2979,(R Z7419 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z594,(R Z4940 u84 84),Z594,Z594⟩,⟨Z1399,Z5998,Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3373,(R Z7623 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),(R (R Z5133 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1579,Z6226,Z1579,Z1579⟩,⟨(R Z2456 u64 64),(R Z7053 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z276,(R (R Z4132 u14 14) u78 78),Z276,Z276⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨(R u107 Z1827 107),(R Z6402 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 Z2642 60),(R (R Z7316 u16 16) u118 118),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4759 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1311,Z5653,Z1311,Z1311⟩,⟨Z2022,(R Z6630 u104 104),Z2022,Z2022⟩,⟨(R u107 Z3041 107),Z7450,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z616,Z5014,Z616,Z616⟩,⟨Z1418,(R Z6040 u16 16),Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R Z6821 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3436,(R Z7665 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R (R Z5155 u14 14) u78 78),Z991,Z991⟩,⟨Z1604,(R (R Z6270 u16 16) u104 104),Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z7153,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4170 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1158 23),(R Z5363 u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1861,Z6440,Z1861,Z1861⟩,⟨Z2754,(R (R (R Z7339 u16 16) u88 88) u118 118),Z2754,Z2754⟩⟩,⟨⟨Z501,(R Z4794 u84 84),Z501,Z501⟩,⟨Z1335,Z5761,Z1335,Z1335⟩,⟨Z2060,Z6702,Z2060,Z2060⟩,⟨(R u109 Z3139 109),(R Z7510 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5062 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1434,Z6090,Z1434,Z1434⟩,⟨(R Z2294 u124 124),(R Z6865 u118 118),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3501,(R (R Z7755 u104 104) u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R (R (R (R Z5087 u14 14) u78 78) u84 84) u127 127),Z813,Z813⟩,⟨Z1510,Z6140,Z1510,Z1510⟩,⟨(R u109 Z2323 109),(R Z6930 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z180,Z3864,Z180,Z180⟩,⟨Z1014,(R (R Z5185 u14 14) u78 78),Z1014,Z1014⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6328 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7234 u88 88) u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z4462,Z360,Z360⟩,⟨Z1212,(R Z5401 u84 84),Z1212,Z1212⟩,⟨(R u109 Z1924 109),Z6506,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2930 113),(R (R Z7383 u16 16) u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4909 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1383,(R Z5968 u16 16),Z1383,Z1383⟩,⟨Z2203,(R Z6766 u16 16),Z2203,Z2203⟩,⟨Z3317,(R Z7576 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5119 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1537 30),(R Z6186 u88 88),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2360 109),(R (R Z6978 u88 88) u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4052 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z5256,Z1101,Z1101⟩,⟨Z1776,Z6372,Z1776,Z1776⟩,⟨(R u113 Z2603 113),(R (R Z7301 u16 16) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4708 u127 127),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1292,Z5497,Z1292,Z1292⟩,⟨(R (R Z1990 u104 104) u118 118),Z6558,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨Z2991,(R (R Z7428 u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z603,(R (R Z4951 u84 84) u127 127),Z603,Z603⟩,⟨Z1404,(R Z6007 u104 104),Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6796,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3392,(R Z7635 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z941 23),(R (R Z5139 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1583 23),(R Z6242 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7060 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z286,(R (R Z4144 u14 14) u78 78),Z286,Z286⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z5342 u84 84),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z1837,Z6410,Z1837,Z1837⟩,⟨(R u120 Z2666 120),(R Z7321 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z459,(R (R Z4763 u14 14) u78 78),Z459,Z459⟩,⟨Z1315,Z5666,Z1315,Z1315⟩,⟨Z2041,Z6646,Z2041,Z2041⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7470 u118 118),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z5023,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u60 Z1422 60),(R Z6054 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2247 43),(R (R Z6825 u88 88) u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3462,(R (R Z7673 u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R (R Z5159 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1621 u127 127),(R Z6284 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),(R Z7173 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,(R (R Z4182 u14 14) u78 78),Z331,Z331⟩,⟨(R u23 Z1162 23),(R Z5368 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1867,(R Z6452 u88 88),Z1867,Z1867⟩,⟨Z2787,(R Z7345 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z508 u78 78),Z4839,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,Z5769,Z1342,Z1342⟩,⟨(R Z2070 u56 56),(R Z6719 u88 88),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R Z3153 u127 127),(R Z7525 u104 104),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z752,(R (R Z5066 u14 14) u78 78),Z752,Z752⟩,⟨Z1451,Z6102,Z1451,Z1451⟩,⟨(R u45 Z2301 45),(R Z6872 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3540,(R Z7803 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z5092 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1516 u94 94),Z6150,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),Z6941,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨Z1077,(R Z5197 u84 84),Z1077,Z1077⟩,⟨Z1742,(R Z6336 u118 118),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7246,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z369,Z4526,Z369,Z369⟩,⟨Z1254,(R Z5410 u84 84),Z1254,Z1254⟩,⟨(R u109 Z1936 109),(R Z6518 u118 118),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2946,(R Z7395 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4913 u14 14) u78 78),Z579,Z579⟩,⟨Z1388,Z5976,Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R (R Z6773 u16 16) u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3323,(R Z7593 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,(R (R Z5125 u14 14) u78 78),Z904,Z904⟩,⟨(R u30 (R Z1544 u14 14) 30),Z6202,(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6997 u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,Z5268,Z1107,Z1107⟩,⟨Z1781,Z6382,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z7305 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4741,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1302,Z5610,Z1302,Z1302⟩,⟨(R Z1994 u118 118),Z6604,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R Z2995 u124 124),(R Z7432 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z608,Z4981,Z608,Z608⟩,⟨Z1410,(R Z6014 u118 118),Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6804,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3412,(R Z7647 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R (R Z5143 u14 14) u78 78),Z960,Z960⟩,⟨(R u23 Z1587 23),(R Z6250 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R Z2483 u104 104),(R Z7091 u118 118),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4152 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1150 23),(R Z5352 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1843,Z6422,Z1843,Z1843⟩,⟨(R u49 Z2688 49),(R (R Z7328 u16 16) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z480 u14 14),Z4774,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 Z1320 30),(R Z5692 u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2047 u104 104),(R Z6674 u118 118),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7490,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z5042,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 Z1426 60),Z6070,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2251 43),(R Z6842 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3467,(R (R Z7683 u88 88) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3842,Z146,Z146⟩,⟨Z999,(R (R Z5165 u14 14) u78 78),Z999,Z999⟩,⟨Z1625,Z6298,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z7183 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,(R (R (R Z4186 u14 14) u78 78) u127 127),Z344,Z344⟩,⟨(R u23 Z1166 23),(R Z5374 u84 84),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1879,(R Z6464 u88 88),Z1879,Z1879⟩,⟨(R u120 Z2819 120),(R Z7354 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨Z1349,(R Z5788 u127 127),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z3185 128),Z7541,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z764,(R (R (R Z5072 u14 14) u78 78) u127 127),Z764,Z764⟩,⟨(R (R Z1463 u84 84) u124 124),Z6112,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6895 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z828,(R (R Z5096 u14 14) u78 78),Z828,Z828⟩,⟨(R u30 Z1521 30),Z6160,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2331 45),Z6954,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3883,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1091 u87 87),(R Z5203 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1756,Z6352,Z1756,Z1756⟩,⟨(R Z2574 u118 118),(R Z7281 u104 104),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4588 u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1276,Z5473,Z1276,Z1276⟩,⟨Z1950,Z6538,Z1950,Z1950⟩,⟨(R u60 Z2962 60),(R Z7405 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4919 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1393,(R Z5984 u88 88),Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3328,(R Z7612 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5129 u14 14) u78 78),Z926,Z926⟩,⟨Z1575,Z6214,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7027 u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z263,(R (R (R Z4126 u14 14) u78 78) u84 84),Z263,Z263⟩,⟨(R u30 Z1112 30),Z5275,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1807,Z6390,Z1807,Z1807⟩,⟨Z2626,(R Z7310 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4755 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5616 u127 127),Z1307,Z1307⟩,⟨Z2017,(R Z6616 u118 118),Z2017,Z2017⟩,⟨Z2999,Z7445,Z2999,Z2999⟩⟩,⟨⟨Z612,(R Z5001 u127 127),Z612,Z612⟩,⟨Z1414,Z6022,Z1414,Z1414⟩,⟨(R u107 Z2239 107),(R Z6812 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3420,(R (R Z7661 u88 88) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5149 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1591,(R Z6262 u16 16),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R Z7114 u88 88) u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4164 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1154 23),(R Z5357 u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨(R u113 Z2725 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z489,(R Z4789 u84 84),Z489,Z489⟩,⟨(R u30 Z1324 30),(R Z5716 u127 127),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,Z6682,Z2053,Z2053⟩,⟨(R u45 Z3117 45),(R Z7504 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z724,(R (R (R Z5057 u14 14) u78 78) u84 84),Z724,Z724⟩,⟨Z1430,(R Z6080 u104 104),Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z6856,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3493,Z7743,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨Z1003,(R (R (R Z5171 u14 14) u78 78) u127 127),Z1003,Z1003⟩,⟨(R (R Z1650 u16 16) u64 64),Z6306,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7196 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4280 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1172 23),(R Z5380 u84 84),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z1886 u104 104),(R Z6476 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2893,(R (R Z7358 u16 16) u118 118),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z531 43),(R Z4867 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1356 u94 94),Z5838,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,⟨(R Z3234 u64 64),(R Z7561 u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z774,(R (R (R Z5077 u14 14) u78 78) u84 84),Z774,Z774⟩,⟨(R u30 Z1467 30),Z6120,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2314 109),(R Z6917 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z810,(R (R (R Z5082 u14 14) u78 78) u84 84),Z810,Z810⟩,⟨Z1506,Z6130,Z1506,Z1506⟩,⟨(R u109 Z2320 109),(R (R Z6926 u16 16) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z174,Z3861,Z174,Z174⟩,⟨Z1008,(R (R Z5178 u14 14) u78 78),Z1008,Z1008⟩,⟨(R (R Z1672 u88 88) u94 94),Z6320,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2528 49),Z7225,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z4432,Z356,Z356⟩,⟨(R u23 Z1206 23),(R Z5395 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 Z1892 45),(R Z6488 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2921 113),(R Z7375 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,⟨Z2199,Z6762,Z2199,Z2199⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R Z7572 u88 88) u104 104),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5116 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1530 30),Z6180,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2356 109),(R Z6975 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3980 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1097 30),Z5247,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1772,Z6362,Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R Z7297 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z384,Z4644,Z384,Z384⟩,⟨Z1284,Z5483,Z1284,Z1284⟩,⟨Z1962,Z6550,Z1962,Z1962⟩,⟨Z2982,(R Z7424 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z596,(R Z4942 u84 84),Z596,Z596⟩,⟨Z1400,Z6000,Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R Z6789 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3375,(R Z7628 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),(R (R Z5136 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u23 Z1580 23),(R Z6236 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2457 u16 16),(R Z7054 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,(R (R Z4138 u14 14) u78 78),Z277,Z277⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5317 u84 84),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u107 Z1828 107),(R Z6404 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 Z2648 60),(R Z7317 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4760 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1312 30),Z5661,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2034,(R Z6638 u118 118),Z2034,Z2034⟩,⟨(R u107 Z3045 107),Z7451,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z617,Z5015,Z617,Z617⟩,⟨Z1419,Z6044,Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R Z6822 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3437,(R (R Z7667 u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R (R Z5156 u14 14) u78 78) u127 127),Z992,Z992⟩,⟨Z1610,(R (R Z6272 u16 16) u104 104),Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z7158 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4171 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1159 23),(R Z5365 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1862,Z6442,Z1862,Z1862⟩,⟨(R Z2756 u56 56),(R (R Z7340 u16 16) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z505,(R Z4797 u84 84),Z505,Z505⟩,⟨Z1336,Z5766,Z1336,Z1336⟩,⟨Z2062,Z6713,Z2062,Z2062⟩,⟨(R u109 Z3141 109),Z7514,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5063 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z6869 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3510,Z7761,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,(R (R Z5089 u14 14) u78 78),Z820,Z820⟩,⟨(R Z1513 u94 94),Z6142,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z6933,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1042,(R (R (R Z5186 u14 14) u78 78) u127 127),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6330,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7236 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,(R Z4466 u127 127),Z363,Z363⟩,⟨Z1213,(R (R Z5402 u84 84) u127 127),Z1213,Z1213⟩,⟨(R u109 Z1925 109),(R Z6510 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2934 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4910 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1384,Z5970,Z1384,Z1384⟩,⟨Z2204,(R (R Z6767 u16 16) u88 88),Z2204,Z2204⟩,⟨Z3318,Z7578,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5120 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z6188 u88 88),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u109 Z2361 109),(R Z6980 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4060 u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1103 30),(R Z5257 u127 127),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1777,Z6374,Z1777,Z1777⟩,⟨(R u113 Z2604 113),(R Z7302 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4732 u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1293,Z5588,Z1293,Z1293⟩,⟨(R Z1991 u104 104),Z6560,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2992,(R Z7429 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z605,Z4960,Z605,Z605⟩,⟨Z1407,(R Z6008 u104 104),Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z6798,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3394,(R (R Z7639 u88 88) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z942 23),(R (R Z5140 u14 14) u78 78),(R u23 Z942 23),(R u23 Z942 23)⟩,⟨Z1584,(R Z6244 u16 16),Z1584,Z1584⟩,⟨(R u128 Z2473 128),(R (R Z7062 u16 16) u104 104),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z289,(R (R Z4146 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5343 u84 84),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1838,Z6412,Z1838,Z1838⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7324 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z463,(R (R Z4766 u14 14) u78 78),Z463,Z463⟩,⟨Z1317,(R Z5671 u127 127),Z1317,Z1317⟩,⟨(R Z2043 u104 104),(R Z6654 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7474 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z5027,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1423 60),(R Z6056 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6827 u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3463,(R (R (R Z7674 u88 88) u104 104) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R Z5160 u14 14) u78 78),Z996,Z996⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6286 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R Z7174 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,(R (R Z4183 u14 14) u78 78),Z333,Z333⟩,⟨(R u23 Z1163 23),(R Z5371 u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1873,(R Z6454 u88 88),Z1873,Z1873⟩,⟨(R u23 Z2805 23),(R (R Z7347 u16 16) u104 104),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z509,Z4847,Z509,Z509⟩,⟨Z1343,Z5772,Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6725 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩,⟨⟨Z753,(R (R Z5067 u14 14) u78 78),Z753,Z753⟩,⟨(R Z1460 u84 84),(R Z6106 u16 16),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2307 45),(R Z6885 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3546,Z7815,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R (R Z5093 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1517 u94 94),Z6152,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),(R Z6942 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1078,(R Z5198 u84 84),Z1078,Z1078⟩,⟨Z1749,Z6338,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z7251 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z4562,Z372,Z372⟩,⟨Z1255,(R (R Z5411 u84 84) u127 127),Z1255,Z1255⟩,⟨Z1939,Z6522,Z1939,Z1939⟩,⟨(R u60 Z2958 60),(R Z7399 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4914 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1389,Z5978,Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R Z6774 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3324,Z7595,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,(R (R (R Z5126 u14 14) u78 78) u127 127),Z905,Z905⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6204,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7012 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4120 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1109 30),Z5269,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7307 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R (R Z4751 u14 14) u78 78),Z406,Z406⟩,⟨Z1304,Z5611,Z1304,Z1304⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z6608 u104 104),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R Z2996 u124 124),Z7434,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z609,Z4985,Z609,Z609⟩,⟨Z1411,(R Z6016 u118 118),Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R Z6806 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3415,(R (R Z7648 u88 88) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,(R (R Z5146 u14 14) u78 78),Z982,Z982⟩,⟨Z1588,(R Z6252 u16 16),Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z7108 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z296,(R (R Z4154 u14 14) u78 78),Z296,Z296⟩,⟨(R u23 Z1151 23),(R Z5353 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1844,Z6424,Z1844,Z1844⟩,⟨(R u113 Z2718 113),(R Z7329 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4786 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1321,(R Z5701 u127 127),Z1321,Z1321⟩,⟨Z2048,(R Z6676 u118 118),Z2048,Z2048⟩,⟨Z3105,Z7493,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z663 109),Z5045,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1427,Z6072,Z1427,Z1427⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6843,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3488,(R Z7685 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3843,Z150,Z150⟩,⟨Z1000,(R (R Z5166 u14 14) u78 78),Z1000,Z1000⟩,⟨(R u30 Z1626 30),Z6300,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2518 113),(R Z7185 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4187 u14 14) u78 78) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),(R Z5375 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1883,(R Z6466 u88 88),Z1883,Z1883⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7355 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4860,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,Z5802,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6735,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3196 128),(R Z7546 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z767,(R (R (R Z5073 u14 14) u78 78) u84 84),Z767,Z767⟩,⟨(R (R Z1464 u84 84) u124 124),Z6114,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2311 45),(R Z6905 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z829 u78 78),(R (R Z5097 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1523 30),Z6162,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2332 45),(R Z6959 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1093,(R Z5206 u84 84),Z1093,Z1093⟩,⟨Z1768,(R Z6354 u88 88),Z1768,Z1768⟩,⟨Z2575,(R Z7293 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z378 u16 16),Z4592,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1278,Z5474,Z1278,Z1278⟩,⟨Z1955,Z6540,Z1955,Z1955⟩,⟨Z2965,Z7406,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4920 u14 14) u78 78) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1394,Z5986,Z1394,Z1394⟩,⟨(R u43 Z2223 43),(R Z6781 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,Z7613,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R (R Z5130 u14 14) u78 78),Z927,Z927⟩,⟨Z1576,(R Z6218 u118 118),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7032 u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4127 u14 14) u78 78) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u30 Z1113 30),(R Z5276 u127 127),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1815 107),Z6392,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z7313 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4756 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1308 30),Z5623,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2018,Z6620,Z2018,Z2018⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7447 u104 104),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z613,Z5006,Z613,Z613⟩,⟨Z1415,Z6032,Z1415,Z1415⟩,⟨(R u107 Z2240 107),Z6813,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3432,(R Z7662 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),(R (R Z5150 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u23 Z1592 23),(R Z6264 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),Z7129,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,(R (R Z4166 u14 14) u78 78),Z300,Z300⟩,⟨(R u23 Z1155 23),(R Z5358 u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1853,(R Z6434 u118 118),Z1853,Z1853⟩,⟨(R u113 Z2726 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,(R Z4790 u84 84),Z495,Z495⟩,⟨(R u30 Z1325 30),Z5741,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,(R Z6690 u118 118),Z2054,Z2054⟩,⟨(R u45 Z3119 45),(R (R Z7506 u88 88) u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z736,(R (R Z5058 u14 14) u78 78),Z736,Z736⟩,⟨(R u60 Z1431 60),Z6084,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2273 107),(R Z6857 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3495,(R Z7748 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1004,(R (R Z5172 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1657,Z6309,Z1657,Z1657⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4306 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1173 23),(R (R Z5381 u84 84) u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1887,(R (R Z6478 u88 88) u118 118),Z1887,Z1887⟩,⟨(R u49 Z2898 49),(R Z7360 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z532 43),Z4868,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1358 u94 94),Z5855,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,Z6741,Z2177,Z2177⟩,⟨(R Z3235 u64 64),(R Z7567 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z775,(R (R (R Z5078 u14 14) u78 78) u84 84),Z775,Z775⟩,⟨(R u30 Z1468 30),(R Z6122 u88 88),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2315 109),(R Z6918 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z5083 u14 14) u78 78) u84 84),Z811,Z811⟩,⟨Z1507,Z6132,Z1507,Z1507⟩,⟨(R u109 Z2321 109),(R Z6927 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3862,Z176,Z176⟩,⟨Z1009,(R (R Z5181 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6322,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7227 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z4445,Z357,Z357⟩,⟨(R u23 Z1207 23),(R (R Z5396 u84 84) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 Z1898 45),Z6494,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2924 113),(R Z7378 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4906 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1381,Z5962,Z1381,Z1381⟩,⟨Z2201,(R Z6764 u16 16),Z2201,Z2201⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7573 u88 88),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5117 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1532 30),Z6182,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2357 109),(R (R Z6976 u88 88) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1098,Z5248,Z1098,Z1098⟩,⟨Z1774,Z6364,Z1774,Z1774⟩,⟨(R u49 Z2591 49),(R Z7299 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z390,(R Z4648 u127 127),Z390,Z390⟩,⟨Z1286,Z5489,Z1286,Z1286⟩,⟨Z1976,Z6552,Z1976,Z1976⟩,⟨Z2989,(R Z7426 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z599,(R Z4945 u84 84),Z599,Z599⟩,⟨Z1401,(R Z6005 u104 104),Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z6793,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,Z7630,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R (R Z5137 u14 14) u78 78) u127 127),Z934,Z934⟩,⟨(R u23 Z1581 23),(R Z6238 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7055 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z283,(R (R Z4140 u14 14) u78 78),Z283,Z283⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z5325 u84 84),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨(R u107 Z1830 107),Z6406,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u56 56),(R Z7318 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4761 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1313 30),(R Z5662 u127 127),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2035,(R Z6640 u118 118),Z2035,Z2035⟩,⟨(R (R Z3047 u124 124) u127 127),Z7463,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z5019,Z618,Z618⟩,⟨(R u60 Z1420 60),Z6048,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6823 u88 88) u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3439,(R Z7668 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R (R Z5157 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1619 u87 87),(R Z6276 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2511 113),(R Z7163 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,(R (R Z4172 u14 14) u78 78),Z328,Z328⟩,⟨(R u23 Z1160 23),(R Z5366 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1863,Z6444,Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R (R Z7341 u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4798 u84 84) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1337,(R Z5767 u127 127),Z1337,Z1337⟩,⟨Z2064,(R Z6715 u16 16),Z2064,Z2064⟩,⟨(R u109 Z3150 109),Z7523,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z750,(R (R Z5064 u14 14) u78 78),Z750,Z750⟩,⟨Z1442,Z6094,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R (R Z6870 u104 104) u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3512,(R Z7797 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,(R (R Z5090 u14 14) u78 78),Z821,Z821⟩,⟨(R Z1514 u94 94),(R Z6145 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6934 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1067,(R (R (R Z5192 u14 14) u78 78) u127 127),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6332,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7238,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,(R Z4512 u127 127),Z365,Z365⟩,⟨Z1218,(R Z5406 u84 84),Z1218,Z1218⟩,⟨(R u109 Z1930 109),Z6514,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2937 113),(R (R Z7388 u16 16) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4911 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,Z5972,Z1385,Z1385⟩,⟨Z2205,(R Z6768 u16 16),Z2205,Z2205⟩,⟨Z3321,Z7580,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z5121 u14 14) u78 78),Z883,Z883⟩,⟨(R u30 Z1541 30),Z6190,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2363 109),Z6994,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1104 30),Z5258,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1779,Z6376,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R (R Z7303 u16 16) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4733 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1299,Z5593,Z1299,Z1299⟩,⟨(R (R Z1992 u104 104) u118 118),Z6562,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R Z2993 u124 124),(R (R Z7430 u88 88) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨Z1408,Z6010,Z1408,Z1408⟩,⟨(R u107 Z2233 107),(R Z6800 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3395,(R Z7644 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R u23 Z953 23),(R (R Z5141 u14 14) u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1585,(R (R Z6246 u16 16) u88 88),Z1585,Z1585⟩,⟨(R u128 Z2477 128),(R Z7065 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z5346 u84 84),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨Z1840,Z6418,Z1840,Z1840⟩,⟨Z2681,(R (R Z7326 u16 16) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z474,(R (R (R Z4767 u14 14) u78 78) u127 127),Z474,Z474⟩,⟨(R u30 Z1318 30),Z5678,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2044 u104 104),(R (R Z6658 u104 104) u118 118),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7475 u104 104) u118 118),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5035 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,Z6062,Z1424,Z1424⟩,⟨(R u43 Z2249 43),Z6829,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3464,(R (R Z7675 u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z997,(R (R Z5163 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1623 u87 87) u127 127),Z6294,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,(R (R Z4184 u14 14) u78 78),Z335,Z335⟩,⟨(R u23 Z1164 23),(R (R Z5372 u84 84) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1877,(R Z6456 u88 88),Z1877,Z1877⟩,⟨(R u23 Z2807 23),(R Z7348 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z510 u78 78),Z4849,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1347,Z5774,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u30 Z3176 30),(R Z7527 u118 118),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z755,(R (R Z5068 u14 14) u78 78),Z755,Z755⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6108 u16 16),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2308 45),(R Z6889 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3547,(R Z7820 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),(R (R Z5094 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1518,(R Z6154 u118 118),Z1518,Z1518⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1089 u87 87),(R Z5200 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1754,Z6340,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7252,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4570,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1267,(R (R Z5417 u84 84) u127 127),Z1267,Z1267⟩,⟨Z1943,Z6524,Z1943,Z1943⟩,⟨(R u60 Z2959 60),Z7401,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4915 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,Z5980,Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R (R Z6775 u16 16) u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3325,(R Z7608 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R (R Z5127 u14 14) u78 78),Z906,Z906⟩,⟨Z1572,Z6206,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7018 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z244,(R (R Z4124 u14 14) u78 78),Z244,Z244⟩,⟨(R u30 Z1110 30),Z5270,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1784,(R Z6386 u118 118),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1305,Z5612,Z1305,Z1305⟩,⟨Z1996,Z6610,Z1996,Z1996⟩,⟨Z2997,(R Z7438 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z610,Z4992,Z610,Z610⟩,⟨Z1412,Z6018,Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z6810,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3417,(R Z7649 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5147 u14 14) u78 78) u127 127),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u23 Z1589 23),(R Z6254 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2499 49),(R Z7110 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4156 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1152 23),(R Z5355 u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1847,(R Z6426 u104 104),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4787 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1322,(R Z5707 u127 127),Z1322,Z1322⟩,⟨Z2050,Z6678,Z2050,Z2050⟩,⟨(R u45 Z3108 45),(R Z7501 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z5046 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 Z1428 60),Z6074,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2269 107),(R Z6844 u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3489,(R Z7691 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3845,Z158,Z158⟩,⟨Z1001,(R (R Z5167 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u30 Z1627 30),(R Z6302 u88 88),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2519 113),Z7191,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z348,(R (R (R Z4188 u14 14) u78 78) u127 127),Z348,Z348⟩,⟨(R u23 Z1168 23),(R Z5376 u84 84),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1884 u104 104),(R (R Z6470 u88 88) u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7356 u16 16) u104 104),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4861,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1354 u94 94),Z5826,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2155,(R Z6736 u88 88),Z2155,Z2155⟩,⟨(R (R Z3209 u94 94) u118 118),(R Z7552 u104 104),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨Z772,(R (R (R Z5075 u14 14) u78 78) u84 84),Z772,Z772⟩,⟨(R (R Z1465 u84 84) u124 124),Z6116,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R Z6913 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5100 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1524 30),(R Z6170 u16 16),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2334 45),(R Z6967 u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1094 u87 87),(R (R Z5207 u84 84) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1769,(R Z6356 u88 88),Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7294 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4596,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1279,Z5476,Z1279,Z1279⟩,⟨Z1956,Z6542,Z1956,Z1956⟩,⟨Z2971,Z7409,Z2971,Z2971⟩⟩,⟨⟨Z592,Z4927,Z592,Z592⟩,⟨Z1395,Z5990,Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z6783,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3353,(R Z7618 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),(R (R Z5131 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u23 Z1577 23),(R Z6220 u118 118),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7043,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z270,(R (R (R Z4128 u14 14) u78 78) u84 84),Z270,Z270⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨(R u107 Z1818 107),Z6394,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 Z2636 60),(R (R Z7314 u16 16) u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4757 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5641,Z1309,Z1309⟩,⟨Z2020,Z6622,Z2020,Z2020⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7448,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z614,Z5010,Z614,Z614⟩,⟨Z1416,Z6034,Z1416,Z1416⟩,⟨(R u107 Z2241 107),(R Z6814 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3433,(R (R Z7663 u88 88) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),(R (R Z5151 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1599,(R Z6266 u16 16),Z1599,Z1599⟩,⟨(R u113 Z2507 113),(R Z7131 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4168 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1156 23),(R Z5361 u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1856,(R Z6436 u118 118),Z1856,Z1856⟩,⟨(R Z2731 u118 118),(R (R (R Z7337 u16 16) u88 88) u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z499,(R Z4791 u84 84),Z499,Z499⟩,⟨(R u30 Z1326 30),Z5759,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2056,(R Z6694 u118 118),Z2056,Z2056⟩,⟨(R u45 Z3121 45),(R Z7507 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5060 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1432 60),(R Z6086 u118 118),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2275 107),Z6858,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3496,(R Z7750 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1005,(R (R Z5173 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u128 Z1658 128),Z6310,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2525 49),Z7205,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4308 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1202 23),(R Z5382 u84 84),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z1888 u104 104),(R (R Z6480 u88 88) u118 118),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2902 49),(R Z7372 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4881,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u94 94),(R Z5862 u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,(R Z6742 u104 104),Z2178,Z2178⟩,⟨(R Z3236 u64 64),(R Z7568 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z776,(R (R (R Z5079 u14 14) u78 78) u84 84),Z776,Z776⟩,⟨(R u30 Z1471 30),(R Z6124 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2316 109),(R Z6919 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39023 ok39023)
