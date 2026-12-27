import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 1062963873617641552) (lf 57349)) (node (lf 92919941079177) (lf 918844280247222296) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 954868682172563520) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 1153051256106614792) (lf 7852564549) (lf 7852564549))) (node (node (lf 2751668233) (lf 3391829) (lf 1153055660998295662) (lf 2751668233)) (node (lf 7717969971) (lf 7600977379558972555294) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644899552838074382) (lf 139653010145376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 1153024868229808142) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023082331226120) (lf 131954482479128) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 94905178124558541550665754) (lf 123156577386536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002018649834406084) (lf 950367284923760682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 1098979475154960420) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 990895282450497676) (lf 15033720928) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953575609) (lf 8855392018564662329398) (lf 12953575609) (lf 12953575609)) (node (lf 2056403) (lf 828740405888663560) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 129754720993328) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3457321) (lf 7674728343549600366652) (lf 1335435)) (node (lf 1342130966965346338) (lf 14227767320) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5302231115) (lf 9371864833728054919240) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1153012773467504652) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 9371954882630858309662) (lf 7852154917) (lf 7852154917)) (node (lf 5436465229) (lf 1004417075240370184) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873069) (lf 828755799856988180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408773) (lf 112161729380387) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 109962706485320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827033) (lf 130856044576816) (lf 1827033) (lf 1827033)) (node (lf 1153054011731837136) (lf 6936741474914936373286) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 303139) (lf 900806791724777496) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9371810782835944980538) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794719) (lf 1153011673687425032) (lf 794719) (lf 794719)) (node (lf 141304358887615) (lf 936856480001851440) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9003074060844199149628) (lf 9463472261)) (node (lf 130303739125901) (lf 900814494077878302) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 8265069198701746569292) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 7010609501709550452748) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758472331) (lf 3162479) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091763) (lf 102265856147496) (lf 105015777091763) (lf 105015777091763)) (node (lf 7584096337) (lf 950352989795991572) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573222) (lf 140749837598740) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573011789929414664) (lf 12482797626) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 139649520484472) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385289) (lf 950373883201585212) (lf 5973385289) (lf 5973385289)) (node (lf 8121131109) (lf 1153024869840420902) (lf 8121131109) (lf 8121131109))) (node (node (lf 1026913085091496068) (lf 1144006672784883736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 8855364999165921312826) (lf 5302198343) (lf 5302198343)) (node (lf 17248821457) (lf 140746615554056) (lf 17248821457) (lf 17248821457)) (node (lf 1157564758318907584) (lf 882806693980307506) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 12819161231) (lf 837756400163045406) (lf 12819161231) (lf 12819161231)) (node (lf 130306960629957) (lf 1080977168320561230) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 1153052355886694412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480967) (lf 3473785) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 7600977385056530694184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1004417077119418404) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 1153014974101405732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579275) (lf 13691805772) (lf 10671579275) (lf 10671579275)) (node (lf 17114325179) (lf 105565330604086) (lf 17114325179) (lf 17114325179)) (node (lf 778315) (lf 1071972723750453328) (lf 778315) (lf 778315)) (node (lf 16577880247) (lf 7674692304856976687146) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875298439) (lf 12214255640) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 8560136001704948105224) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 936852088934760508) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3473695) (lf 1062977067757174888) (lf 548875)) (node (lf 128104447402121) (lf 109959216431128) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 828740406157099020) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133603213631667) (lf 112160789856286) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 17046683768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 1153035863346249742) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 1597464) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648939) (lf 9372026945722454507560) (lf 103916399648939) (lf 103916399648939)) (node (lf 729159) (lf 1071972721200316458) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 8560136017098110894116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559289) (lf 123157516910646) (lf 17248559289) (lf 17248559289)) (node (lf 2056347) (lf 1152999579059339272) (lf 2056347) (lf 2056347)) (node (lf 69827243663423) (lf 882808885621522480) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 9002893916859104002108) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 131949449314328) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 113263120072776) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 846753699786522636) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 7852236821) (lf 1144001175227400222) (lf 7852236821) (lf 7852236821)) (node (lf 62128917192783) (lf 950340894631034892) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1098959680723877908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691192343) (lf 1597612) (lf 3691192343) (lf 3691192343)) (node (lf 173727132655674) (lf 1080976072298594380) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728711) (lf 116010826219570) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 936839987327270950) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 1008893184392282136) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8855337977568157040698) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843423) (lf 7674593206973476683784) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 1062963868517138480) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3195197) (lf 7674728344649111994430) (lf 10000375941)) (node (lf 130304812884109) (lf 7084369466302363254814) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 116561923440716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 8781496932788888633356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835717) (lf 3342703) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 7600923341861002149928) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 950367283447365652) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584176538450182222) (lf 9002857866071852417044) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1261056275853246472) (lf 1008911880586788928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 7600896327959819272246) (lf 69823216672799) (lf 69823216672799)) (node (lf 8120967257) (lf 1062972120223285308) (lf 8120967257) (lf 8120967257)) (node (lf 16443654356) (lf 1153049059096592422) (lf 16443654356) (lf 16443654356))) (node (node (lf 10847144912192706764834) (lf 116559775957016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 98531217785703672605851654) (lf 116560715481146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 846777894142705672) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 140749837844530) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 8781695128555888640080) (lf 13355786375)) (node (lf 104465014505614) (lf 7527136360068471586846) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854109071898132676) (lf 1144027563506466894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461608) (lf 846754799298150414) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739465) (lf 3219847) (lf 1006739465) (lf 1006739465)) (node (lf 105565532897448) (lf 918826691014000680) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728707) (lf 950352991003951142) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 1044925280483147812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269909) (lf 13825761358) (lf 1269909) (lf 1269909)) (node (lf 140200551833759) (lf 8855337975369133785142) (lf 140200551833759) (lf 140200551833759)) (node (lf 614427) (lf 1099008065611399276) (lf 614427) (lf 614427)) (node (lf 1144050111280365750) (lf 1153025969620500522) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 22542605918217) (lf 918836583665713176) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 7600977398250670227520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 7231979435594699227144) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 1098981675520393276) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1099008063799459948) (lf 1204357)) (node (lf 128105521160329) (lf 1008918473160097816) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 12885884992) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 1152999579327774732) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3539291) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089973376620322978) (lf 113260301500446) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191291231262545068174) (lf 950352988990685192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 1080971123556745246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 100067101835318) (lf 105015911211163) (lf 105015911211163)) (node (lf 679959) (lf 116011093688368) (lf 679959) (lf 679959)) (node (lf 132507192074449) (lf 1153024869706203172) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546511) (lf 1335416) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 12214796342) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 9002677715489687502856) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 1071960072789655600) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 8781587031169715273788) (lf 2483101701)) (node (lf 12550758539) (lf 17046683672) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 123158724870216) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1153019370537369612) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 140751649472524) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218401956012) (lf 7010564470111323176980) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671546515) (lf 12215148598) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 13825835086) (lf 12953559213) (lf 12953559213)) (node (lf 2023647) (lf 1062965522482430002) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 1044936279760633894) (lf 16846348531) (lf 16846348531))) (node (node (lf 1351717) (lf 837761893560287256) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7600977394952135344186) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 6936741458422261956616) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1062977062656868400) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 1153035866567475262) (lf 13221666949)) (node (lf 1062952877763674252) (lf 8264961087021922041886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 131955086458956) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820840) (lf 1153025967607234572) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723147) (lf 3482023) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669479) (lf 9371810772940340330536) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 950352990869733412) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 1153035863748902932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3959676955) (lf 13423108168) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117051) (lf 837769594302578742) (lf 140200686117051) (lf 140200686117051)) (node (lf 8120901657) (lf 140751649865788) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 846770192460939306) (lf 2023543) (lf 2023543))) (node (node (lf 11342766215) (lf 1409048) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 9371954898024021098554) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1044936277747367944) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9002866889763781591090) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1153052360450097232) (lf 11208417415)) (node (lf 130854635749518) (lf 864777997927317534) (lf 130854635749518) (lf 130854635749518)) (node (lf 8707854107422429315212) (lf 9371954912317672259668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992018976014504) (lf 1153019370671587342) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5435940873) (lf 3408255) (lf 5435940873) (lf 5435940873)) (node (lf 105565532897448) (lf 927833890268758056) (lf 105565532897448) (lf 105565532897448)) (node (lf 64327135043605) (lf 950373881725190182) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 6936777502612443775012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220749) (lf 116561319755860) (lf 1220749) (lf 1220749)) (node (lf 35738356260913) (lf 8265060179407863906358) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810643) (lf 630578717843881992) (lf 1810643) (lf 1810643)) (node (lf 1693419988264484952) (lf 101167015542832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727112241161) (lf 12482723864) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 112163071557696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 1062953978012991550) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 140753864425588) (lf 1204359)) (node (lf 1044936279962468488) (lf 113257751363608) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 8265060189303468556360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1153002877862707212) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189188) (lf 3440993) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094058533) (lf 116558836432926) (lf 4094058533) (lf 4094058533)) (node (lf 1712209) (lf 122607895642120) (lf 1712209) (lf 1712209)) (node (lf 1639371844329750628) (lf 8560027921910960783380) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1677893637) (lf 13087522846) (lf 1677893637) (lf 1677893637)) (node (lf 7010609527555859234970) (lf 12886310976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 581655) (lf 116012436029488) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 1153035864822644772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1581215) (lf 756691601501437976) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 828752500516749320) (lf 1843421) (lf 1843421)) (node (lf 141304358985967) (lf 1062953972912341040) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 8781695117560772362300) (lf 4630618117)) (node (lf 95119232770189) (lf 7527028273677414498334) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 9372026963314640552008) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 1044936278015803404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3195245) (lf 5167489035) (lf 5167489035)) (node (lf 11437512784544503578662) (lf 7822257249148155150376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7583965261) (lf 950362884998135822) (lf 7583965261) (lf 7583965261)) (node (lf 62129856929871) (lf 882806691967041556) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244511) (lf 15033794656) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023575) (lf 127558315606120) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 8560136018197622521894) (lf 2007157) (lf 2007157))) (node (node (lf 125905424130181) (lf 954855485616750616) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 112162668904506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 846751500763267080) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291786976) (lf 140753326932016) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8781713133058793504830) (lf 1006706695)) (node (lf 16040419495) (lf 7084387480700872769566) (lf 16040419495) (lf 16040419495)) (node (lf 114912724033677) (lf 116562057658446) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 9002947933666353479692) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593097067773902854) (lf 3375481) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015642742935) (lf 8855337967672552390696) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360118984) (lf 116010826104868) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 6936723459416915230756) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 7600923349557583544374) (lf 12819325111) (lf 12819325111)) (node (lf 123159866671304) (lf 140751649882174) (lf 123159866671304) (lf 123159866671304)) (node (lf 8121147447) (lf 1153019372550635562) (lf 8121147447) (lf 8121147447))) (node (node (lf 127004935774343) (lf 918834384642424856) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 1144016568390189114) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 140749837500424) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1153052358436831282) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795335) (lf 3440975) (lf 1153052362060709992) (lf 1677795335)) (node (lf 7583834161) (lf 8855337962174994251806) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255299691) (lf 1098979473678565390) (lf 8255299691) (lf 8255299691))) (node (node (lf 5436219405) (lf 3539327) (lf 5436219405) (lf 5436219405)) (node (lf 34638710399019) (lf 116559507521576) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771141) (lf 116010826154026) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 846777896021753892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1810573) (lf 14228676692) (lf 1810573) (lf 1810573)) (node (lf 175926223028272) (lf 8855364996966898057270) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827019) (lf 7674476113383164837896) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 104465953177648) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128457) (lf 1008911876090232856) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 927847084408291392) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1071964475802632260) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 1071971072872398928) (lf 90117)) (node (lf 128104447402149) (lf 954873077803057176) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 116561118134336) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 1153052355618258952) (lf 7852564517) (lf 7852564517))) (node (node (lf 4899151881) (lf 3473749) (lf 4899151881) (lf 4899151881)) (node (lf 7718002739) (lf 8265060166213724373022) (lf 7718002739) (lf 7718002739)) (node (lf 131405666967755) (lf 16107110512) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 7674701296663068655630) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023082331209736) (lf 286744) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 94905178124558541550600218) (lf 9371954888128416448552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8117540287063797563540) (lf 950373881993625642) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 140749837729828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 116560447045686) (lf 17248559295) (lf 17248559295)) (node (lf 1728667) (lf 6936615357632695353352) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 130854232637488) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3162411) (lf 8560172059089269456956) (lf 1597579)) (node (lf 1342130965958639626) (lf 123153356161048) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7181279307) (lf 8265069196502723313736) (lf 7181279307) (lf 7181279307)) (node (lf 7986798631) (lf 828755799320117260) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 7852154901) (lf 131951999451166) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 1044951121154342920) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 1153014973027663892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 112161730093132) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 13423181896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777863) (lf 134154579509296) (lf 1777863) (lf 1777863)) (node (lf 1153054011731804368) (lf 1153014974235623462) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 319523) (lf 918821190502694936) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 7527172404258653405242) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 747672308155727880) (lf 778319) (lf 778319)) (node (lf 140204578889967) (lf 1044942872669356080) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 1153051259596275772) (lf 10000343173)) (node (lf 103915460010125) (lf 1080958479173025822) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 8855365009061525962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 7674692288364302270476) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835723) (lf 3211631) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957927) (lf 9371783751342576058408) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 116008409235476) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 7010609506107596963860) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1261056275853262868) (lf 13087752250) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576148511) (lf 17047060606) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120901717) (lf 1004417078730031164) (lf 8120901717) (lf 8120901717)) (node (lf 8121131093) (lf 1153029267886997542) (lf 8121131093) (lf 8121131093))) (node (node (lf 1026915284114751620) (lf 100067101294616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 927843785873408058) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397716005191888) (lf 828760197098258440) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141303352131776) (lf 936849889508851762) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1153035866970128452) (lf 9597689991)) (node (lf 16040583335) (lf 102265185058846) (lf 16040583335) (lf 16040583335)) (node (lf 121509793800333) (lf 131955220676686) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108474212521) (lf 1153055654421626892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892706439) (lf 3506553) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 7822338313941447966760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680003) (lf 1044951123033391140) (lf 680003) (lf 680003)) (node (lf 17114718439) (lf 101166076002340) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 1144026468625399884) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 9371810780636921724982) (lf 140200551866527) (lf 140200551866527)) (node (lf 680011) (lf 1098994321514725456) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 8707709972986590625834) (lf 17114783975) (lf 17114783975))) (node (node (lf 8486322021408760414342) (lf 1144014369366392856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 900825486644019264) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1044938479991849020) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 1099005864776204392) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 13422362648) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668971721) (lf 9371954901322555981888) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 6936615359831718608908) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3490135) (lf 110512261111943) (lf 110512261111943)) (node (lf 133602945163411) (lf 7822347315643144585246) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717199) (lf 950349690455752712) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 11275272232) (lf 103916399648923) (lf 103916399648923)) (node (lf 974937) (lf 1098994318964588586) (lf 974937) (lf 974937)) (node (lf 141303419363565) (lf 8707709969688055742500) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613777367054) (lf 131954482544752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231151800) (lf 9371954895824997842998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956932425629850) (lf 828743704423596040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975227967) (lf 936852081955274800) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1153029269363392572) (lf 1089541)) (node (lf 15772000427) (lf 16107044888) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 936825693676109836) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 7852040213) (lf 139648580960286) (lf 7852040213) (lf 7852040213)) (node (lf 6510223439) (lf 950352989259120652) (lf 6510223439) (lf 6510223439)) (node (lf 130307497500845) (lf 140747420860436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 837769597188259894) (lf 2080563219) (lf 2080563219)) (node (lf 106115557187757) (lf 13691617356) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023635) (lf 950362887414054962) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 1044926379994775590) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 86869471903768) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 900822188109135930) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (node (lf 9445881521099733975230) (lf 1071971067906097200) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3244349) (lf 8560172060188781084734) (lf 11074117765)) (node (lf 846771849111306380) (lf 7527091324072197799966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 8855446073854818779212) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 1153024868095590412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758734477) (lf 3375473) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 7822284270745919422504) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 1062965520469164052) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 1153024868632461332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923932726) (lf 7822257256844736544822) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510288921) (lf 1071972722408276028) (lf 6510288921) (lf 6510288921)) (node (lf 134706416615636) (lf 1153051258119880742) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144904496058220550) (lf 123156845821976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 9371900854828492554298) (lf 13893181639) (lf 13893181639)) (node (lf 942187) (lf 855785093397463048) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7010609522600271380530) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1153049061915164752) (lf 10134610055)) (node (lf 130854635782310) (lf 7600923336363444011038) (lf 130854635782310) (lf 130854635782310)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 936826793187737614) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288457229) (lf 3416479) (lf 3288457229) (lf 3288457229)) (node (lf 105565532897448) (lf 112161460944936) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990867) (lf 116009617195046) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 1098968476816900132) (lf 1974385) (lf 1974385))) (node (node (lf 1269901) (lf 13826023502) (lf 1269901) (lf 1269901)) (node (lf 17114325151) (lf 900819989085880374) (lf 17114325151) (lf 17114325151)) (node (lf 1007643) (lf 140753327874156) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 1153029268155433002) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241189) (lf 1008908577555300376) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754491495030974873608) (lf 8265060184905422045248) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990819) (lf 7674701293364533772296) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 140750106329148) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 140753327554668) (lf 1335429)) (node (lf 828755251310133384) (lf 1080976068271767576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443769540) (lf 1144019866925072448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 828743704692031500) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3318163) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 9371873817837565493278) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297806) (lf 116007603929096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 828752501322055700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 10603487262) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 12215222326) (lf 138001528610987) (lf 138001528610987)) (node (lf 778311) (lf 122608163455024) (lf 778311) (lf 778311)) (node (lf 141303419363537) (lf 1153025969217847332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819095703) (lf 1597560) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 1144014369366933558) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1153002877594271752) (lf 6241820749) (lf 6241820749)) (node (lf 14093884494345342271550) (lf 140750105313328) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 9002947960054632546364) (lf 4630585349)) (node (lf 15772115115) (lf 6862945487022662680606) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 9371954905720602493000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 846777894411141132) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 8264961092519480180776) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448841) (lf 140752454778892) (lf 5436448841) (lf 5436448841)) (node (lf 1067481769849749676) (lf 9002812830075578630164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159251) (lf 13087719478) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365676) (lf 1008922876307046484) (lf 105565801365676) (lf 105565801365676)) (node (lf 1826967) (lf 140751649783858) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 140749837746214) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348921001831055364) (lf 864783491727163416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377182341) (lf 8265060181606887161914) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 7674611221371986198536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 1071984262045827120) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8707908142365311565886) (lf 13221798021)) (node (lf 1062952877763625100) (lf 819742001653530654) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 7674728317161321299980) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080497671) (lf 3506545) (lf 2080497671) (lf 2080497671)) (node (lf 105015642841255) (lf 7527172394363048755240) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 116009482977316) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 1153055654958497812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3959644171) (lf 13422362691) (lf 3959644171) (lf 3959644171)) (node (lf 12953575607) (lf 102266795671606) (lf 12953575607) (lf 12953575607)) (node (lf 15101272277) (lf 140750105600060) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 936842186350526506) (lf 8121147507) (lf 8121147507))) (node (node (lf 15503532199) (lf 139649520484376) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 1080966173204283450) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1062950676256882696) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1153025970157371442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 1153055658985029712) (lf 13356032135)) (node (lf 4362477609) (lf 105563719991326) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 131955623329876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 846777894545358862) (lf 1925227) (lf 1925227))) (node (node (lf 5436219407) (lf 3441023) (lf 5436219407) (lf 5436219407)) (node (lf 12886417576) (lf 113260972589096) (lf 12886417576) (lf 12886417576)) (node (lf 102762974726248130400632900) (lf 1044957720237375526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 7010564478907416199204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1548437) (lf 14227767331) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702576) (lf 8855355989767643299894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810635) (lf 828739306377019400) (lf 1810635) (lf 1810635)) (node (lf 1693419988130267224) (lf 936846584397054000) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 26940786647049) (lf 1144016568389681176) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 9371864829330008408128) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 1071961177267748926) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 7674701321951836094524) (lf 1335431)) (node (lf 1044936279962452104) (lf 13825064984) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 7674584201973245181964) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 4094058517) (lf 9371900839435329765406) (lf 4094058517) (lf 4094058517)) (node (lf 44535523156041) (lf 950362884595482632) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 9002749779680795328532) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5704458261) (lf 864783498371137576) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 918844286689706056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974871) (lf 127557509644336) (lf 974871) (lf 974871)) (node (lf 141303419314385) (lf 1153049058962374692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1843359) (lf 94568603435032) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 8855301948771138011194) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 6936714436824497684488) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985919) (lf 1071961172301299760) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 9003056046445689634876) (lf 2483200005)) (node (lf 130303739125925) (lf 8264898036627138740254) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 13422755912) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1071957875780075532) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 3244397) (lf 5167489029) (lf 5167489029)) (node (lf 11437512784544503578646) (lf 8264979106917989695528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62128917192777) (lf 1098994317085540366) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 936849887495585812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 819742003734659206) (lf 1080971125435793466) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956091) (lf 131952939040880) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798002143725928598) (lf 134154580066420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 8707709970787567370278) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 774711505958748292) (lf 1080956277062172696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 9371864826031473524794) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 882780298319101960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304291786944) (lf 140753461166128) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 1153051259730493502) (lf 2617319431)) (node (lf 12819193999) (lf 7379535385880762466334) (lf 12819193999) (lf 12819193999)) (node (lf 130306960662733) (lf 8855446074954330406990) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404841) (lf 1153035863212032012) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3408249) (lf 10671480971) (lf 10671480971)) (node (lf 7010591510958326464662) (lf 900812292504485928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670284) (lf 122607895871524) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 7674593222366639472676) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 7822284278442500816950) (lf 105015911309471) (lf 105015911309471)) (node (lf 761931) (lf 140752455188542) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 846777896424407082) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282290311) (lf 1008906378532012056) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 139650460008506) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7010609499510527197192) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1153055656971763762) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020807) (lf 3457359) (lf 1153055660595642472) (lf 4899020807)) (node (lf 1369155863667154984) (lf 900806794946347038) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100948774286038799349235726) (lf 131956428636256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960523) (lf 7674692289463813898254) (lf 7449960523) (lf 7449960523))) (node (node (lf 5436219401) (lf 107212987154456) (lf 5436219401) (lf 5436219401)) (node (lf 33539064487979) (lf 9371900844932887904296) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311307415701) (lf 950362886877184042) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 855785095276511268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1810621) (lf 1080987068958376032) (lf 1810621) (lf 1810621)) (node (lf 175926223011888) (lf 927841586850152502) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056415) (lf 9002641686692668473352) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 107764488110128) (lf 17114816755) (lf 17114816755))) (node (node (lf 10920940892388331929608) (lf 105561169854488) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912455614601) (lf 113262583201856) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 1098986073566904388) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 1098992670636671056) (lf 90119)) (node (lf 101716168335497) (lf 1008916274136809496) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 8855446067257749012544) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 1153055654153191432) (lf 6778560549) (lf 6778560549))) (node (node (lf 4899282953) (lf 3539285) (lf 4899282953) (lf 4899282953)) (node (lf 92487031319406406267060242) (lf 8855355976573503766558) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912858267791) (lf 1144046255204139120) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 1153025967741452302) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 1335320) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 1080956277599633448) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406036) (lf 1044951123436044330) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 7010609514903689986084) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559225) (lf 9371900852629469298742) (lf 12953559225) (lf 12953559225)) (node (lf 2056395) (lf 7010402333927667777544) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 134152767569968) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1335443) (lf 3195179) (lf 8707746011679214305340) (lf 1335443)) (node (lf 10994736881380117200906) (lf 15033171992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996939) (lf 8855365006862502707272) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 1153014972490792972) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 4093943829) (lf 9372026940224896368670) (lf 4093943829) (lf 4093943829)) (node (lf 62127843434569) (lf 1044957718224109576) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 101165002260500) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 123158389948512) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 927853684967718988) (lf 1548349) (lf 1548349)) (node (lf 2023641) (lf 17181597744) (lf 2023641) (lf 2023641)) (node (lf 1153054011597586640) (lf 101166210220070) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 352291) (lf 927828389891653656) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 7822320309438543102010) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 828753600028393480) (lf 1040479) (lf 1040479)) (node (lf 140204578889919) (lf 140750642249776) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 1153052359107919932) (lf 11074084997)) (node (lf 130304812884133) (lf 11544018974) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 113263388508236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 8560136003903971360780) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988677) (lf 3244399) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 7379562412976084877352) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 950357387842568212) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573198) (lf 8560136008302017871892) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10330573011789929414664) (lf 1144016570873266234) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 7084387493895012302902) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385241) (lf 1044951124644003900) (lf 5973385241) (lf 5973385241)) (node (lf 134706416615636) (lf 8560226090190170095654) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 102266124582936) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 113262180548666) (lf 6912860231) (lf 6912860231)) (node (lf 843877) (lf 7674647250169005228040) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1062950679075455026) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1153049061109858372) (lf 10134560903)) (node (lf 16040386703) (lf 9371783745845017919518) (lf 16040386703) (lf 16040386703)) (node (lf 130305886822541) (lf 9372026966613175435342) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 1153011674090078222) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892837519) (lf 3539321) (lf 13892837519) (lf 13892837519)) (node (lf 9076653868811560468630) (lf 8265060171711282511912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 1044957720103157796) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 846766893926055972) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 113260637388878) (lf 12550627475) (lf 12550627475)) (node (lf 12819292319) (lf 7527172402059630149686) (lf 12819292319) (lf 12819292319)) (node (lf 679963) (lf 140751650029648) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 8781496949281563050026) (lf 17114783927) (lf 17114783927))) (node (node (lf 1384489) (lf 864793387331960856) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 109964048269376) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 1062952878501363772) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 140753059119208) (lf 1106053)) (node (lf 128105521160357) (lf 1144024264971190296) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013001) (lf 1080969471739166784) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 7010402336126691033100) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3359067) (lf 110512261111941) (lf 110512261111941)) (node (lf 133603213598867) (lf 8265069173412979130398) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 1004392885984198664) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 1153051256509267982) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 139649252048936) (lf 138001394393267) (lf 138001394393267)) (node (lf 729111) (lf 140751649718314) (lf 729111) (lf 729111)) (node (lf 132507192107217) (lf 8781496945983028166692) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 6936642379230459625480) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 1044938474622779440) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3178801) (lf 8560226102284798001212) (lf 872488965)) (node (lf 102815948431499) (lf 983064) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 116561655005256) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 140746883989516) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 1387141673934684180) (lf 918828893258481704) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 7583965263) (lf 950357387305697292) (lf 7583965263) (lf 7583965263)) (node (lf 1080994218402152652) (lf 828760197903564820) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563207) (lf 1008906378532012067) (lf 2080563207) (lf 2080563207)) (node (lf 12953559227) (lf 1008919577772163150) (lf 12953559227) (lf 12953559227)) (node (lf 1728663) (lf 950367285460631602) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 140748628820006) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 10603446296) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 109963645616186) (lf 125907571875973) (lf 125907571875973)) (node (lf 2089183) (lf 1153012773199069192) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 1098992666072973360) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3244351) (lf 8560226103384309628990) (lf 13221601413)) (node (lf 1062952877763674276) (lf 7600878300367170224158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 7674701295563557027852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 3441009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 8265006128515753967656) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353743) (lf 140752454844436) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 1153025968144105492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595987) (lf 13087801408) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405495) (lf 8264979114614571089974) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120901705) (lf 1098994320172548156) (lf 8120901705) (lf 8120901705)) (node (lf 134706416615636) (lf 1153055656166457382) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120682653817520134) (lf 131952938975256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1008908579166224442) (lf 15503794375) (lf 15503794375)) (node (lf 876611) (lf 882806691161735176) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 9002857882564526833714) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 8781713142954398154832) (lf 11208351879)) (node (lf 130853293572238) (lf 8265006123018195828766) (lf 130853293572238) (lf 130853293572238)) (node (lf 8707800064226900869260) (lf 1008922872817385556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1049465172316979368) (lf 1044913185855242254) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940877) (lf 3359103) (lf 5435940877) (lf 5435940877)) (node (lf 12886417590) (lf 8265069178910537269288) (lf 12886417590) (lf 12886417590)) (node (lf 1728659) (lf 122606686961702) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 140748494602276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1548443) (lf 1008922877850550356) (lf 1548443) (lf 1548443)) (node (lf 9371810785588751548574) (lf 109963377180726) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825608356753915930) (lf 140753462091886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583272) (lf 1153035865225297962) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 26940786663433) (lf 1080966172666970136) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 8855355995265201438784) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1597603) (lf 8560145008904202862600) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 936853188446388286) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1099009163311087726) (lf 1597573)) (node (lf 1044936279962468516) (lf 112158239719448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7969930299079227113608) (lf 139650862661696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 7674512144379207122956) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3375457) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376418857106) (lf 8265096195010743402526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125265038) (lf 122604673695752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 1677893651) (lf 10940039198) (lf 1677893651) (lf 1677893651)) (node (lf 102816351084699) (lf 102266125090874) (lf 102816351084699) (lf 102816351084699)) (node (lf 778263) (lf 116011630624816) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 1153029267752779812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819095695) (lf 17046986878) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 139650191573046) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 936853181466918960) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1153035866433257532) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 7084306415907579953182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1080973869785677896) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 855785093665898508) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638307581975) (lf 100066832859176) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192781) (lf 950340894765252622) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 1153019371074240532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671546503) (lf 900822190994817082) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1080980470345105492) (lf 1564735) (lf 1564735)) (node (lf 2023623) (lf 140752455090226) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 7231970444888118886438) (lf 16846315699) (lf 16846315699))) (node (node (lf 95119098552453) (lf 900812289282998296) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 8855355991966666555450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 1153014972222357512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904001) (lf 140753058463792) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 8781695118660283990078) (lf 7231862348606289805445)) (node (lf 12819194023) (lf 100066161770526) (lf 12819194023) (lf 12819194023)) (node (lf 130305886871693) (lf 13691191372) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 1153029266142167052) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301723143) (lf 3539313) (lf 5301723143) (lf 5301723143)) (node (lf 105015642841239) (lf 7822320299542938452008) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353737) (lf 122606552743972) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 747687701318516772) (lf 16175194343) (lf 16175194343))) (node (node (lf 10404224882845061103626) (lf 13423370312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117047) (lf 9371783759039157452854) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564368585) (lf 140752455172156) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 140748897255466) (lf 8523817079) (lf 8523817079))) (node (node (lf 100616656707719) (lf 837769590141796376) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 131953878499386) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 1071957875511640072) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1153035865762168882) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 8781713156148537688168) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 9371810767442782191646) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 855785093800116238) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288440841) (lf 3473791) (lf 3288440841) (lf 3288440841)) (node (lf 1531963) (lf 9371873823335123632168) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 116009885630506) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 9002812838871671652388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1810581) (lf 14228414548) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 112162400469046) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056413) (lf 6936606350433440595976) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 140749434142768) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128485) (lf 900825483422728216) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 8265069192104676802624) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 140750240546878) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 8560145037491505184828) (lf 1597575)) (node (lf 1400875) (lf 1008922871206674456) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 918844283200045128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 1153011673955860492) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 7852236851) (lf 1008893186003435550) (lf 7852236851) (lf 7852236851)) (node (lf 53331750412365) (lf 1004406080123928584) (lf 53331750412365) (lf 53331750412365)) (node (lf 1639371844329701452) (lf 1153011674492731412) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10182981044251920580612) (lf 11275624488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 927851485944463432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038938879508502) (lf 127558314950704) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011731837160) (lf 1153055656032239652) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1843393) (lf 837756396002066456) (lf 1843393) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 864793391090106426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810645) (lf 7674584199774221926408) (lf 1810645) (lf 1810645)) (node (lf 141304358953199) (lf 1098982770468175920) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1153049060572987452) (lf 4630683653)) (node (lf 103915460059277) (lf 92369580261406) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 1144024264971583560) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642343) (lf 1098979473544347660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11437512780695877238806) (lf 8855274917277769089064) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510223433) (lf 140751649488910) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324303) (lf 1062950677062189076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13745439023113) (lf 12482723875) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 16107536496) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777753) (lf 17181597880) (lf 1777753) (lf 1777753)) (node (lf 8121131123) (lf 8781496947082539794470) (lf 8121131123) (lf 8121131123))) (node (node (lf 1026915284316102818) (lf 92367030124568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 7822347331036307374138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101272273) (lf 936823494652854280) (lf 15101272273) (lf 15101272273)) (node (lf 141304291655872) (lf 140753863868464) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 1153052359242137662) (lf 4764803079)) (node (lf 16040583339) (lf 8264979101420431556638) (lf 16040583339) (lf 16040583339)) (node (lf 121510062301325) (lf 123159127523406) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608430249) (lf 1153049057351761932) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3424633) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898670280) (lf 950362886474530852) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 8560036937906308562980) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1532059) (lf 1080976073842098252) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 8265006136212335362102) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007709) (lf 950373883738456132) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 1098979475557613610) (lf 8523800631) (lf 8523800631))) (node (node (lf 15503646887) (lf 1080963973643681816) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 7231970428395444469768) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 855787295641944124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209159) (lf 3539279) (lf 1153052362329145452) (lf 40133852209159)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 15033368672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 8560136005003482988558) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080049508360) (lf 112163272884248) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 67624059232299) (lf 8855446054063609479208) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771093) (lf 1004406082405629994) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 936849888569327652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12684796045) (lf 123156242038880) (lf 12684796045) (lf 12684796045)) (node (lf 106115691421881) (lf 113261912113206) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826971) (lf 1152998479547695112) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 114361557975088) (lf 17114816747) (lf 17114816747))) (node (node (lf 10920940892388331913224) (lf 12885426200) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595147913) (lf 9371873836529263165504) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1153035862943596552) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 140750643200068) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548871) (lf 3440927) (lf 140751448506448) (lf 548871)) (node (lf 128105521160359) (lf 1080973869248479256) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 1008911877701107776) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 639588116121894924) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619585683) (lf 918821193455861790) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 139654083887216) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 8560226076996030562318) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 548888) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559979) (lf 131952670539816) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002017000365523092) (lf 1062965521945559082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 7674692301558441803812) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 1008906380142968886) (lf 17248559293) (lf 17248559293)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 17181376560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8781532987974186729532) (lf 1597587)) (node (lf 12550774955) (lf 1144037459110920216) (lf 12550774955) (lf 12550774955)) (node (lf 5302214667) (lf 927851482454802504) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 101164465389580) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 7852236837) (lf 10604183582) (lf 7852236837) (lf 7852236837)) (node (lf 5436465225) (lf 140751649439752) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823917) (lf 936830091722620948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 1409187) (lf 2080579607) (lf 2080579607)) (node (lf 4362575931) (lf 1008918478260535372) (lf 4362575931) (lf 4362575931)) (node (lf 1777815) (lf 17181696048) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 846767993437683750) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 954849988058529816) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 8265042167208377647162) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 6936723444023752441864) (lf 778271) (lf 778271)) (node (lf 140204578824383) (lf 1044949469739221040) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 1153055657642852412) (lf 13221568645)) (node (lf 130303739076749) (lf 6863008537417445982238) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 9371873843126332932172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 8707709956493916209164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472325) (lf 3309935) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 7527136365566029725736) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595533) (lf 950362885400789012) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541540430) (lf 8707709960891962720276) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1261056275853262856) (lf 900827140743299136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 7379535399074901999670) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 1062965523153518652) (lf 6510288969) (lf 6510288969)) (node (lf 16443654372) (lf 1153035864956862502) (lf 16443654372) (lf 16443654372))) (node (node (lf 10846928731713944436742) (lf 109962706092056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302181895) (lf 8265096210403906191418) (lf 5302181895) (lf 5302181895)) (node (lf 876645) (lf 1153019370268934152) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1098979476094484530) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8707908152260916215888) (lf 11208302727)) (node (lf 16040583311) (lf 7379562407478526738462) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629901) (lf 13825409102) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461640) (lf 101164599607310) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115288719529) (lf 8855355982071061905448) (lf 106115288719529) (lf 106115288719529)) (node (lf 1745107) (lf 140752454975524) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 936838887815643172) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 113262784872526) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 8265042165009354391606) (lf 17114325175) (lf 17114325175)) (node (lf 1007691) (lf 140752455336016) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 1153024870108856362) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663461) (lf 900822184887795736) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 9371846814931498893376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1153024867827154952) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1071960077756121148) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1071986466035187820) (lf 1138821)) (node (lf 128104447385737) (lf 927853678659469336) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 131954281152576) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 7674485122781442850828) (lf 16443613413) (lf 16443613413))) (node (node (lf 92368171745412) (lf 3391835) (lf 92368171745412) (lf 92368171745412)) (node (lf 837769598262853778) (lf 8855364983772758523934) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297862) (lf 1004393985495842824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 1153055654555844622) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 1008913529518686238) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1080963977670688822) (lf 105015911276715) (lf 105015911276715)) (node (lf 680007) (lf 14966784048) (lf 680007) (lf 680007)) (node (lf 141303419363561) (lf 9002857874867945439268) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579279) (lf 1144046259834699888) (lf 10671579279) (lf 10671579279)) (node (lf 581699) (lf 9372026953419035902006) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 7674512142180183867400) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 1062952873400696880) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 8707800054874742849596) (lf 1409359877)) (node (lf 129205167038635) (lf 139646433427480) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 8855446071655795523656) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 828760197366693900) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931465236) (lf 11544100904) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53331750395977) (lf 1098994316951322636) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 6936777493816350752788) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691241495) (lf 1008913531129298998) (lf 3691241495) (lf 3691241495)) (node (lf 12685107373) (lf 113261241368654) (lf 12685107373) (lf 12685107373)) (node (lf 1827015) (lf 950373882530496562) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 846777896155971622) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 1144001175226662936) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 9371846811632964010042) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 828755799051681800) (lf 1826975) (lf 1826975)) (node (lf 9445881518900173848766) (lf 140751447654448) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9002947961154144174142) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7822239229252087496734) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 9371954907919625748556) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820872) (lf 9002866868873060663308) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 105564391079976) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 1004393987374891044) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 9002947938064399990804) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595979) (lf 13422362659) (lf 2080595979) (lf 2080595979)) (node (lf 12953575611) (lf 8855274924974350483510) (lf 12953575611) (lf 12953575611)) (node (lf 5973286937) (lf 140750105501756) (lf 5973286937) (lf 5973286937)) (node (lf 16443539668) (lf 101166478655530) (lf 16443539668) (lf 16443539668))) (node (node (lf 12282306727) (lf 11543707672) (lf 12282306727) (lf 12282306727)) (node (lf 13490512007) (lf 123157785346106) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 936849886690279432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 1153024870645727282) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 1153051260938453072) (lf 13355835527)) (node (lf 130854635782286) (lf 8855301933377975222302) (lf 130854635782286) (lf 130854635782286)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110232232) (lf 140747018207246) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288457225) (lf 3383707) (lf 3288457225) (lf 3288457225)) (node (lf 12416630952) (lf 8855364989270316662824) (lf 12416630952) (lf 12416630952)) (node (lf 1744981) (lf 950362886608748582) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 828760198977306660) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684845205) (lf 1080980471888609364) (lf 12684845205) (lf 12684845205)) (node (lf 1581121) (lf 7600977392753112088630) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583256) (lf 1153055656434892842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 57727649128487) (lf 102262634922008) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 918839885153534016) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 1153025967338799112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 1044939579503476798) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 140753461772398) (lf 1138823)) (node (lf 1044928033423917192) (lf 13690830872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 7600977402648716738632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 9002677717688710758412) (lf 16443547813) (lf 16443547813))) (node (node (lf 109962438189190) (lf 3408225) (lf 109962438189190) (lf 109962438189190)) (node (lf 8929061901273685835922) (lf 954849990474891294) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 116010825875464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 7010501419716539875348) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46730922074131) (lf 10603749406) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 12483657786) (lf 138001260109995) (lf 138001260109995)) (node (lf 974919) (lf 114354779979824) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 8560226089090658467876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 7527136375461634375738) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 738665108900970504) (lf 15101305037) (lf 15101305037)) (node (lf 141304358985975) (lf 1044939574134423600) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 8707908141265799938108) (lf 2483134469)) (node (lf 103915460059301) (lf 7379454321087469649950) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 131954818023496) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 936849886958714892) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 7084387486198430908456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510223437) (lf 950352989393338382) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 846777894948012052) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1008908582051905594) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 14228488276) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630359) (lf 116011228921918) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 7674692302657953431590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 918826688060915736) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 918836586618650682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 101164196954120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303419248833) (lf 1071986461069115440) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1153049060707205182) (lf 1105927)) (node (lf 11476983951) (lf 9371765731446508404766) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323589) (lf 139651667968076) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 8560226075896518934540) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5301854223) (lf 3252619) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322675) (lf 8265042157312772997160) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322191048) (lf 950357388916310052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735759) (lf 828753601907441700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302683) (lf 1144024267454660680) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 7527136373262611120182) (lf 17114341567) (lf 17114341567)) (node (lf 15101272265) (lf 950373883335802942) (lf 15101272265) (lf 15101272265)) (node (lf 8121147495) (lf 828760199379959850) (lf 8121147495) (lf 8121147495))) (node (node (lf 127005875314855) (lf 900819985864507416) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 12483231802) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1098979473275912200) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1153049059901898802) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1153051262549065832) (lf 1122313)) (node (lf 7583703081) (lf 8265042151815214858270) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 14228062292) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 936849887092932622) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435924489) (lf 3506559) (lf 5435924489) (lf 5435924489)) (node (lf 34638710399027) (lf 8855392010868080934952) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 1153019372147982372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1548429) (lf 14227767363) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702576) (lf 8265069186607118663734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810587) (lf 7010393326728413020168) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 103366441533488) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727112224777) (lf 918839882200645656) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 8855365002464456196160) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1044942878038360132) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1153025970828460092) (lf 1204363)) (node (lf 1342104577679573002) (lf 116556286296088) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 6936723446222775697420) (lf 7449927751) (lf 7449927751))) (node (node (lf 1812045835) (lf 3514795) (lf 1812045835) (lf 1812045835)) (node (lf 3422855189) (lf 123155906297886) (lf 3422855189) (lf 3422855189)) (node (lf 62127843434573) (lf 950373879711924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 1153012774004375572) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295408787) (lf 1144006675268616232) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 1008916279237279816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777875) (lf 129756532932656) (lf 1777875) (lf 1777875)) (node (lf 1085498367919587536) (lf 6567806593440074252326) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958558) (lf 864777994168942616) (lf 15033958558) (lf 15033958558)) (node (lf 97926681115941660810297348) (lf 105565599039546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810637) (lf 8560027915313891016712) (lf 1810637) (lf 1810637)) (node (lf 141304358953151) (lf 140750239547440) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 8781713131959281877052) (lf 4630814725)) (node (lf 130304812884139) (lf 9371702681051725103134) (lf 130304812884139) (lf 130304812884139)) (node (lf 59929625468997) (lf 139651399532616) (lf 59929625468997) (lf 59929625468997)) (node (lf 66527500755017) (lf 140749837533196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988683) (lf 3342701) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503480342) (lf 837761897721184296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7583965257) (lf 950349691261059092) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291535) (lf 1098979474081218580) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1261021641035644936) (lf 12483584058) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 1409144) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288981) (lf 950367286131720252) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 9002857875967457067046) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8412490009117514285188) (lf 11274616856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8265069188806141919290) (lf 1630279) (lf 1630279)) (node (lf 17248821465) (lf 1044909887320358920) (lf 17248821465) (lf 17248821465)) (node (lf 1157564758318907584) (lf 846777896961278002) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 1153055657777070142) (lf 2617368583)) (node (lf 16040419471) (lf 8855274911780210950174) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323533) (lf 9371954909019137376334) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 1153051256375050252) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706443) (lf 3449251) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 9371846801737359360040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898653896) (lf 950373881590972452) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718443) (lf 1153012775078117412) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579283) (lf 13691543628) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 864791192066850870) (lf 12819325087) (lf 12819325087)) (node (lf 761883) (lf 1098994320709419076) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 140749837778986) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503515783) (lf 100063611633688) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 7674692286165279014920) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 882808893406216252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677795333) (lf 3375445) (lf 1153055660864077932) (lf 1677795333)) (node (lf 3959873587) (lf 9371846796239801221150) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929432590) (lf 1144037459111116896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 8707709957593427836942) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023082331226124) (lf 123158389325848) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 34638576115755) (lf 1008898683561574440) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 950363986388828202) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1044936279626416164) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832607381) (lf 15033172003) (lf 14832607381) (lf 14832607381)) (node (lf 12953575613) (lf 8265096208204882935862) (lf 12953575613) (lf 12953575613)) (node (lf 1728715) (lf 639585917098639368) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 127555697705008) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716168335525) (lf 1144019866924613656) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311039013061) (lf 8855392024062220468288) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 1153049057083326472) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 1044949475108126800) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p38547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20943e5881b0396001c0028001104e1f3c45388230f8e1f7418a8dc522920a040da81b7048a091c6ef8d7905360a746c78dfb0ce637c486a8435017919ce3ee85f70b9e19cc33e8df90e5202f421a86ac8e531c2c6fe41b9841a37d40ff8da90c3a0c546e281e503521ca400780110056012c02981b9009e35e46f88d8f071a17dc14d82a31bbe37ec8a98db3227e44ec8838281104e10d422187cf1bee229c2e786730d65454e0838df10bee0e3430e89230d0e08d43598307086a37ac15981c91032206c3e387cb10be20d41d0828509de1c9c3a549239be235e46fb846d0886248a394c20d1bea07fc6d4861d062a37140d481c30be2184c30c86171bee37c46fd838d0e520a741518ddf1b1e22ac6d9817d1559450641881c9103b1f3c40e4aad8352070c30c8df10c2637dc6de8d7908da110c55686b4915744f433b882b1093173c3eb88aa89fb10d422190d51be1123627e84ff0a76105c1ca806f091a18c41eb43159b7a06a418a8d8f009e04348a981c30baa183430982951bea37dc37d914103ca09ec416882f0f8e1f2c4118849227a36cc18483291bbd450618a8d8f0352013c8a981c30baa4214158810d052a36f48aa8ddf061245046d9515586e2373c1608deaa2a70c546c7810d009e07940d491531b6645546e781ff041a45246d48df50562451c30e9085104a209c2f487270e5e1e043e587cf1bf6206c45385f5039643ec00380571b0e173c014867d0cee059c6fc8df7048a099c18f515b84f60dbc17651598d5a455e34186850b1545568a983151b1e04340d4828f056245246e7417f82fe162a8a4cdb303ca45228a9c3151b1e04346de81a9046e377c113828f1b9e0b9c1608deb06e22e7a8a7c27b229b2064473882ca29717bc01481e10bde00a43b3910182720b8a18ad1011b660c5411b81b722990c560d483150ba6175430b8dfb0552377c1848295003e08d218ac1a90386003c0088315052a178c11a43158352070c025811306120c546ef82a91bf63b142ce8180a203452c158914f1b9e08346fa81ff1b5207946de81a922a617543098619037244041498df71be210d400f8443019a35e28a9c61d0352070c008802b0096014c1498d791be2178c883843508861acc6fb514f9b7a06dc6e7820d1bea453c6fb86770be61bec110915190461f1c45b90a4a29f09148a6cddf055245128a5c1e52282373c8a4c1ff041a36a46fa861d0392206c3e58825228f44ec1108d790cee091c6fb51459bf6450e3978746a283373c89fc1e5035207fc1068da91bea18740e4881b0f96209489d8d790096070c3098df7227b19dc110513b8142087a89cc81b226f23a44125133835244ca89ac1a9038544ce02581c2a26344a43ee512f8726014c30c83b8a25b0e4c0298619077544ae0d181c8a253239c41144738a4e0b8a236c4730ae611b2893c393077a00a42cf842d08dd44968668180a247224c3f051218aaa447e2ce8504a23b089488dc8230f8e441288cc7df222f235c43151158e5e0a52889c0a1017944460d481baa21f06a40298619037d443645d910b91ae204a491c923053e373c6ce81c3037a36f410681ff124237d2884c691016608d2556c63b1246070c3098df704be1bec38f8b28924336a431d81ef155a18744908923002200ac02581b91af21ad48838db304be37e437a8b290e3e1a1c3595107814244143e388191046072410f82b104fe0bd41478dc4a20b1f7405e51038f9e229c2e751018be2184c6fb86770df6088487fc69b1046239c45b50fd851e0a4400885d503851ad66bc80eb1b0d1ac635885d30d6943ee0d2805f039543e647788029d8b1cbc3a54c259b3a377c1528d8e982f3b1460b8c1b0942309260bc4b9095a305a87bc1af02b2057414a4ec5897e12cc2538c429d333b1474c82a91e113b1615382ab1d8943d602d861d039543ce10c82130c1a199a878c15b21df02cc2c550ed8e5e43ae3048744a1d31d543b8837921cf237446f8854a1cb16a42df85bd0f521614247467191a221c2337c6710ba219ba871c5a909ce154c29d4d9f83de079c6cf50e18b5642ea86fc40507ea14ea86ed0dd0dfe1bf480450dd9efe1be47c050dba19e1ba286cc53b0b161cc42f7877d0ed1435e190841d8f061e042f74161a142065c0b08028882f10742918416a1ab0e4c27f86150779434e0d48619038543463cf87c0a19f1a2c344858aa19b05640ad8028a197225c32bc8eb1101195632b85c50ca943260b080b4a18f108422350c58862125a3d2c5ad0a761e942c550c386be0dac5d745158a3614543c750c18b560f2c21484c3092142fe113826ea17b16a426490bb8796125285cc3cb0b52132424850b78efe1eb285ac5a9099e165c2e150b3885211a2858c5ad0eca1dfc3d8825f063d42be3bf8735052942b62d38551024e062c855c1472153200c47787f4a14f169c0a8877903120c6e3c7880b113e23da18cc31b0b120c62852c6770d31428e30d867d0d854286098815f032d427e0db8663042942763048666a1370c9c1ba509984fe0aea157c27f064e0aba84bc5510edd42562d0853f0b1e16da849c12f030d42462c884b7088d423e6fc8df70de236f2846c5a10982152c2dd508b8b22168425b85b38a9616ca054c0a9015a162a844c5e70ba6013c0e15087834a0be41105085821a0a4a841c1a10365) (ReplayFast.packedGroup 6 0x363a0dcc3bd06e220440dc827a8503001c6ce81a10446450433e82f9050237e20e4c0071b3a06840e488e7101e0ef46ef9089036600ec612c0371b1e05f46bc43bd800e36740d08325054e37ec39783bd1bee17fc0d98c25007e37c430a84ff0e950ef60d7872f2236001c6ce81a1193e328430783bd0366309430285f9210a37c46fa82c70726014427f90df07750ef630780071b3a00ac01f803b006e37c46c78d79072613fc1de41c99b5236f40e4911c903319d434c41c9904620640038d9d03420ac40e481c70b921884002805f1bf2361c111825f1b6544766d481af223a0a3c149872f1bf6001c6ce82f5034244fc6d98309054e377a89fc8231032088410f85c9000a072a88ec823035e001c6ce810d1b1e44fc88e82f5000e36740d08221228944fe0038d9d021a208c40c8da9034217240e58005227e0bd48a091459b660c2461251418342087a89fc0071b3a04346c781af223b0a4439782ab1bf507260038d9d03420ac41618da903ce072288dc2c5021e0a4a887c6092285441e3758668a1fb155429d50d58e1219aa844c0071b3a17c43019144955b13fc3a7492380e6078a490c05121a922fe1328d869163088c00485ce9157235c45848a782ce05940144863869e0c6241bc3d9086a44ba41ac8ef11b12096413881d21f51f163e2800a8f931f2400547e18c261aba3ecc393077b11941de4601871a180427883a088c31184228858a8faf051c3e9c7d90ffd1f3e2c2846e8f8f20dc46b88268d6b19d430d86b4838306a40e046b58d32173c45b88e71145070630681c08b9b184c27ec1a903810c563168668856701bc29d428387260ef2140c2631bd5070e34c827b037222e20ddc1a90096090c0dd41bd8cee069414141b991d220ba003c1a90b9a001c17a81c3037a0a040e08011056637ec0dc9115047609146e28db305f6377a159c1c303520a040e0804f1b1e012c6bc802b037a172c6f885cd0552377c11b82451b6637dc15980a10886446c1114281837a070c2e680070352184c1408db3062a35e41218ddf05f637143e78dce862b070c30982811b6636f43068df51bee1bec15985f10b9637c42e682838142110c3e341bd838606a40de86130629070e6e784fd0b9a001c17a81a90506185c0e18011009e44546c78dc50536377c35a8db305fe37ac1be83328d6b06a42e6800705ea185c0e18011222a37140278d8f0096014c00782350d0e248a141c20d1bea13f42e68007035237ec1418dc50d6a377c3e782a91b661f4c6c74283841a37d42fa81ff1b52187427e81e50b9a001c0d4828304fe0a8c6c7804f0386184c30c8df71be20e343e98db30cee07242e7881b11d222923e9d089009e173400382f5035208d40558aac8d6b13f42e6800705ea1ad427e85cd000e0bd417383328d6b06a487e44fd8b9a001c6de81a909fa36cc35a8dc51b9e08346fa87cf1bbe090c1228d791bee028433b85f30df6454411147cf85ea0be46f582c105220a3c397810d1bf60aa46c747cb821a445235ac4fd1b661734003827f05f6377c12182451af237dc05086770d6a373a3e3c69b116e1f1c41182228d6b36cc0f281ff041a36a46fa861d039244e411144fd836a07942e680071b7a08ec11b82391bee377c6bc86b51b8a0a6c14e827f1b1e373c6fd81ff041a13f46d48df50c3a07242f986fb103e1a7634e87298fae22fa35ac5cd000e0c9c0f282f51b7a06a4394810d1b1e0aa46fd8dcf0e5e07fc10682911b5237d415886b48e531734003832703ca0bd46de81a9051e0ac46e781ff041a36a46fa86b58c3a1bec8a0827a8ce7239c40c45cd834636a42e681ff1b9d17360d28db303520a04309823b03790a060dc8315050237ea003c0070352173430981bd038209140278ddf1b1e0aa414d8dfb228637122e6c0070b9637c40d48df7037237ec1598315050236cc2e681c10056012c6bc80a1088644722e6c007037237ec18a82811b6637dc2fd8dbd0c1a37d437d90a5116e1f1c4119146844b028422190ff0449172e0d480530c32070218acdf71b7a06a488781bd037637c4306804b1bea35e423686fb08862ca435a892104ca1c7a159c1b91bf637dc6de81a90cea19dc6fc8db3050206ec025825f0d690a060d482371bbe0a741548dc51b1e013c08681c10baa089c14a41b99bee06a430b81bd03820044015804b00a6013c6bc8df11b1e0a040dc86771b6608dc6ef829b1b8a089c88a42819bee36f437586fb211e37d43138668837337dc2fe8443071a185c34d88bb117a1f3c3e988630fc20e8427780bd014236cc11b8ddf05363b146e240079b9e0c546e281e51b7a07fc1068da91bea18740dc81b50ce608dc11d82391bbe37dc14d829d0be61bec6c78dfb05020acc003838d0b9a072c6f8881921aa1f1c21a88b70d350a062e582810392123640c87c7116e1a62159cdbd041a37d46fb86fb0be635e46ef81ff1b5218740f28c9f19420acc0e4881910361f1c3e5882d0e5220d4452827b050a173c1b880eb020a19d46f58d87024637e416582cd09190ace6de820d1bea37dc37d81ff1b5218740f282b1056637ac39487c71032096c0e5805f1b0d1ca6416915a8ce706e41068df503fe36a430e83151b8a07946d99149228e0a0441287cb1036072c00386731bee17cc455467383fe36a41068df50c3a07940dc8db3228e)) (q (ReplayFast.packedGroup 6 0x1d643b7523d89ce1544326923b0ee2146447088e311a2227c43887fd07da04fc1cc81130a0548ee2a880870c9a48e60a390890ee148de2cb84c508d148d62d38127030d48ce089813ea23b44741bc52318226465a401c50d100521be46f886ea45f46a409f522d85d23faa915d20b028d48a62a78146a44f1fe446f885506e948469088146a44b1b6c85d51e18b4a4782593c49b164d47863bc91e091db23bc2d288ed0f1d48662d686d9243146162d69184a44745143b852218ef216941a2875d0f1d45fe8bf850d0a160c6a90fc4ed0a7548762a48779068e45fa90dc7590ee148661b587aca42f052443650bb8b5e039485d44f589c213d290ad20d06f5484e3a1915ca3bf169c8ef48038b4e0de4428885511de237c40188dd030e484628d87708fa3002c44987d0a367169c8d9520f824e050a8cec081028d424e2d383492125423e2d6908e90ef0f2c8ce485d8ce21fea3f8c85d0fe105264778876827f0524286813e8fff1ffc2d1847d10ba21f2906c1432417469c42a519589ce465287bc4e721ed4826326854d010a0f0425383eea40f2284902c85b06f5480e19f8374919f234446752018c921dc28ffc1e91b6d47f64288378a3f7132c87051f982520af40f88146a283169c8a0513f8672049c1ba913f22c147de37390bca3eb0d740b190b123e147ce1a3831b8b4a0c6a8edc55123b5236e46d876ea2d316948b451f18b5e04dc0b18196a3df191c1f751ed8852162a8f5c58708e147a617982e2a3cf1b643e151cfa39e1dba8f2c0c7030146de2a490950e86451a16ed0890edd0b6e16d853905b91dae8db876a86370c6c0c351e38aea15dc18e508f86ba423a8f0c755067645a28efc187227e0de246dc65711b547763a1876ea243139c89051db8286422484b483f85760c0441f884791d6211a8ecc041019920d641a82ba907b23bc41e51d791b61dba8eac6df23a1458e270858f212a1d0c8b14835906a20f28e9d17311b1221e47788870a3947463af87630bdd473e1548142a39b45e41bc511f89ce447a8e5c56b22dd47262d484d50aae170a42dc85d10b5471e47a887b91a221ea8e2c083028d42663ac9098a38715348e0c6470ee146fe08d8140a2db10748b651bd89d6162a8b6c359063a0c7c144916ca37718b433551b9810636728dbc51707dd46d62cb84d30b8546ce8b581271142061c406c85d101946c61538ef6a35f201c8d6c2bb1083237c42051ab828646a644c91a791be1fe28d2c599232d45561ba877902a221444779154a347036c070811f005145068a08186a343214442c88ef113e200c44e81870abe16da8cfc29d11de20f415d5167867e459c8b8511da23a23b28cec6d7091d466e0948343233546068c08802a337152c2d08151231a061a8ccc77d0ef617ba8bbc4eb0ef61cda405c80b22ee0dda282c4e70b3614128cbc4e70a0946561d18500a327139c2805191913e22728c7c10d051d46368548142a317049c8b051898b5a0dac36c87ae81330f3c29d4097812e003404c50d58c4e181c86a51878dbe1b8c2f751858db21ea28c1c6cb0da217ba8bfc5a522fd46064778894a2ab16948aa517f8b6e22544779155900623b48aa515d8a8a13848ae517da12a45ee1ba9179913a45de44f8858910313842a281270236050c3fa87f711de23ac4018881030e157c27b5175912a45ce47788eca2e316943ae833f0f1d45be2d2875d06921e3a8b6c2330bdd45ae2a585b6a2d31e3c8b3c8ed11de21441ba51658796106a8afc54509c2163c8af5163a19613da8b0c5a7067205440c3515f823613dc8659094a2bb13dc0a1915b910223ac3fb5155830e146c3c7515386c21eaa8a8c0d70201452644f880aa28f1dbc8a2c89d113e238a8a0c375227f200c88ec8ef10a106ce01f81b2a23715542ce8502a1ef166c1d18502a1cb15440a346378c6e18d429d508f8efe1d943d54923835618dc491508991c6421e44f87fc955b18545564df98c0e19a26fbc60b21be19b26cecd9d1027204c6ef4d9d8372371400382991b39204e0dc8dc5000e367414f88129b671a1c0558241046906e60dc8dce9b5343dc2c54d8f8bc61aba3e5c1af0f95361e33e88be993f01ac29d4c258a46149487248bf814a088a458d129101d21960d787350525208e449886488cf19cc407445588aa119c2c548198c1e1d1a409c1731b1d114e229858a8d6b18a42f743bd8dda206218ac6ed0d690a061e7802883930e34278839e837336f40038d9d0372079c6d481e505860bba0dcc1af000e36740d081c90586327c17a81b91b660c541de828103c6377c10390891bea204c393872f1bf6309440788e71046228c8a088b1014a22fc6fc4c25800e36740d08c250365204e0038d9d035e068484288131b1e37e401d82650366361c40780a511ce208c10f43bd800e36742ee86330c5a37e46fa85f910250c5617a806d1bee361c39783bd1bf506e66de81c9193e096412a83091bf237ac6ef81b90dd6423c37a8df50c0e081c18a4813835e001c6ce81a10cfa088441388d7102606cc01d90851b1d37de1618ca1835e006414943bd800e367430181a1014a087c41388d710260ef40d98ddf184b0aac61248b18cfa186c4584281877a203c4738823050202946c3826504c237e46f5867d210d327e0e482c3035e001c6ce8291051e1cbc0868dfb0556) (q (ReplayFast.packedGroup 6 0x1d298dd1810b694c661448736a62f186414153158eb246da989c87b11354c4628c847aa61f0d0c0a89266a61b1aec985c47f08fa1464984c56903094c1e1e584daa1330d0c84c530580ce0852981c3990e72464a980c653115a223436052ff8a6a125a3ffc12701ae1ffc0a152fd81ae22e297dc8db09ed4be608992e0a5ef0d1c91a52f5809a0ee2979c73521094bc621486db091d4bbe23c91c70f194bb636c87b0a5d7049c06b814125d3469c95552e78782035c95592e590de0fba971c3990226140a970c54f0e72141c1cc92a7a54e0fa296fc58508e14b760eb87670c714b6e0238090a5b31d941b487b0a4f3054493c52d780c6024296ac12725a7035c46852d18efe1eaa967c7ab0f520cd435b818b08fa4b3643d8808813301ac04c515d8236457294ec54b25394b2e0a192c98a361dba963c63b08314b16023804108d9456e8ad813ea587159c3c652c18ad6169295fc231063d472e87c91732127472c84952bd8e86046c8ed48df8aa6237a95dc5ef257310bc366848ea56f19d42f98653256b1a6c44988aea5671d543c652b190ea1dba957d2972112486a956c04301214a660609298a557201c43c88d0a5534a5c8449262a37f15148df528d86924a348b752a78a32051a952d1d10f514a8e02080cd002e0242950c779253f1d542d252318e7248c2245d0cf091610ca94ec11b21614a6e21090c701d211ea94cc42d08d54a5e0948146a52b0f0423d5293911222ba948c047076d1dae323876aa51f10ac2c548dd82722372946c8f72292062a945c6db0925432e86584f2a513225487c8184a50f16243d850b18b1e42c2942c0cf08f94a0e304909d250317743a351ef878247ba098c131005149fe46e82e2a4fb152c2dd527b8c2a0ee23a7c429091d1d263a785d50e91475e27b915d0cae146c8eb52798ef20d0c18d5277884211ea93ac56908f542c62da88970cae42c2939c13102211f463e8888aa4e3182c1dc521d839e09c2880c1d52201449e43a9127243a0e6439c8506a4df073c10c47f38f8a1fca936d26d028d434e02990d2a4db469c8d05253a28a16ea90ec6470ee5468644c85baa2a7061489ed0f9227722542dd512790de21d432383e70a2e1dc287ac42108f142c63a184f6a14f01441dc4d9f839e0b6a477c44d0b151f363e687de91d7010c023850291d304e4473c0690a75237e2ca85c291bb04cc01448d780a2449a468c5a324a508962fe8224919316848d041618b5e0582460c151243922062d38880917f0d6485848b9868e429a45ac2a922a521de2658876836718140d943bd8be60ef2454c1a3117d22960f68d9e914707c487a489f834a44ea3c7c1a5227906262d38188838f068c0e345bb8b4216ea142c1a70509072e0d181ca84470694111421f834a087a110c1a504410e761c6839c873f0e341cf43a1871a0e8223dc5a308f513de27084f689e7138427945b98b4216e22d2c5a50f1d06362d3818c830b169c0c2418b8b4e062a3c8c5a50f211e362d2878c8f2b16943ca44818b46120223fc5a308fd11e62d1847888fb168c23e4801913e20023f7c89f0fdd1f3646b87cc911323a444447c991d21f22430c8e910c120464748810912723a445c47ed91a21fb2410c8d11041147646f851c90eb237c46e483b91be20ea434c8eb10d121ae4758874907323ac41c484f91de21aa422c8ef10891f5642787d49123213c464488f909e22d2433c84f10cd0f2644983c88fcb224c3f247db91261f6a2e7c8e70b9d1f1647387c4911b239c46045cf9146173a445c8a90b9d222645285ce8adb22442b6486b911a15b2434c88f0ad91476444851c9003222c28e43c990d20f223eac86b07910556400815480171f5400547cd8f9a002a935c75523e71de40a891f2839b068c0e652698c121d1a933c12f030f169c0c352658a9616d62d085b4a32b15542cd91948f2716943c952638eb2425a912c4cb2449463e0d7918ea237139c88d4601807a18026c3c1a51b0d3b1630b8ec4a22b06bc88a50b78b5a42da862c5ab218942be0d790ae876b0e4c1da43bb87260eea39bc4eb0e6d04462768110837f06a40df41e38356078a2e1c5a90b85141e27385068a07139c2814433872e10ca1dbc393076d0ee61c983b8892316ac24843d7872a0f5a11ac1ad0469124e2d58492891f16ac24744958b56125224bc5ab092d1ec62d687b08f5316b43d447ad8b5a1eb26e2c1b91b890a560d78294852f06bc14b4293835e0a4a147c1af051d0a460d78290a10b06bc84247ab8b5a1eaa3d7c5ad0f5d47c61ad91f0a2ef1d7c8bb4db3835a36ca884c1ad221142d62ab90b4a14316bc8505261808e11aa92fc15724bb04dc1b281978b5e065a92dc58f22b9496609392578236050a92ac4db1f5d494e0c2856908f549462108444a49f0064091524d825216ce2a585a1028e46a42d9524b8a96491c84a5249885211ba923c7d71141474e8e9876ea48b010404752438c121d1491ec5dd0cd1484e08d9212a36b1d548db43ed8c9a0fb28b5c5ab079614ea8a9c2ab1df122761fe853a90e316a48da47fd8c1a19aa3fcc5ad0efe454a280c5a122d6227444c889f11be238c3fc921087db139c0438551247a146c28b81470ff61ff4468889f10e2238c1f6877307321ce4280524191a2145c43883eea4231544043864d242116de2d085b6a47f) (ReplayFast.packedGroup 6 0x26a492d89eb02ba0cb43a483810712509c513877f13354f4e0ce93d303322a7a9e9c19d05ce4ffc637499ba7a6266a9ffcb890236049c3a1940b02861f4c472875927fd451e8a385b6a863121c26d542f893a50b6210847ca8571b9c62c54298e72476aa13c34920bd496e84c925b261d50968e887aaa847089c18c54218b0a1eb2a0fc6bb0f2505960b28292a33f467c3fa4131826a04c2758c2991d6120064008770a7f7010496b53c58db21c729e1c32b27a5236e03b841489e7236c2795099825e42629cfc1590866162a98ac159051d496e8a48842a2c7469c94b4fd1a73e063243fc3570f5d13de0ce82e7278a13dc5c1940b0226458c5c444f7a78a502c0cc93c30e920b9c98a918f02264fec27b8c6f1792466c51044f789ee2f3c3a1827f06860d5c7e844f78b1e04bc3a184f710fe20f492d909913e14fee54c8a9f27f626b28c6c12f231a499aa08c3c12821507611a825f27db1df43d853e9a0e63f541508f18a78b0b9c98a811317ae2e44516819d18fa466c0cc8aa6a7874c5417393c327894f263ac875517294f0e0ce82e702264c54a0593c327d232043a193c8a7d3163c9f693e8a837042c09d524f801a493aa0cc6172269505e007801f0245502e2a4940aa82b049c8c69234a8270144141541181064baaa07c55d0b6d503609781291355502e2a18551143950262c984f6a80f102c1fc853aa80b18ac314853aa803500424854038b1e13da636cc6d143e15242a8854d140931b629f85450a82281250fca1f0a9631b2a00c267091d1d2e30b874aa7ff1dbc931854314394ff6261846aa7ab06940d951b1a7aa4ff48d88fcea7fb0a741508f10a7ab3c749ea9046a7f704a43a1925aa76b4ed42da53f98c26091c89a53f7a356422a9f9c12902854f8e5c193f715314c569f993e3065a044c1738381071206740cc81710e924fd49fc8e631f7a4fec98a93fd0b1e46dc3ac93e8a7fb32041a48b88a7f74fac63785490ede238c8c880f90b754fe63a1931517064fde1a48c78a7eb407c82f8743278e0a7498a93eb170631e4094884105754fce9f1832d05ce0e041c4819902e21d249f98e51203e417c7cf82a701ea3c4c1058deea7e72e446448349154d4fc60a191a90b6d4fbe2a192fb8e86164c97d53ed8e861d6497d44f5873613d28e9d1d30b494fae3aa875917094fa62a18b950e861d5497d53e78ede45168a285b493c71d543ac89e2a7cb1d543ac8b8aa7c70cb417383510efe4eec842873307121eaa9f0c55110ea469c3b8851b02854c5654c8a55262a2a7a9efc77f27761eac3999084a7bb1cbc84253db814a087a9eccce71aaa0a6469a53d78abe157418d53d585323f6a9e9c34f27a3089c18f53cf844e0c829e6c22f0bdd4f169e28a2ca793150c3aa92fb0ede163c46c9173279a48849e453cd833a2e229e5c12923b54f260ce8bcea78f1d0c51053c5972232245eb91ada4420d14094827f0eba46b29e1ca21170631e463b8bc902524f063ac9221068a09fc8d6d1ad11e54efe1e584cb08354ef626085b891930cf409788c906e94eee0ae935ea6d74dac2db53b98756048488d49cb9396104a9dbc7290d354ed64768894a767020409f53b181ca43029d7c2e707154eb6854930ea757003c048400b90ce002a9d4c0af00514e9e07284968fc31a1c3f049c5963206744e253a5899a1b6c39153a386aa4e863b289c2a73f4b3423f539d8db21eb29cdc5730b854e663328218a72b472c44a5383857620f43fa5365898e124a599c0672489272e023828293930e5c2c549c59336274458c8199148a2cdc0938b4326ee2cfa4cdcb1926ca266c58c876506aa2cf43da89c38db21eba4cdc199166627244e589cd1336270c3da9095112a43e4987939113892cce0cc8a4516722ccc59b81270b1e2c8c25e938296672ccc9ca8b38a72f223c0055395966e16b459e9393162e2c4c98790f9112a4e2425b84ab16562cc42148876a7271ed49c8c351271f1b6485b538d91421fc4080538b865a0d3c1c553898b1e16d29c3c6d7091d46068c09094a6cb2c640ce9364a70b14e40cb5383810616ca957c0830c8e4aba9c0c1cf22020b6c1438028a6ff076c014537da3321ea29bdc34326f3054444a90f924cd4dde3aa92bc9083210c420914926eb23cc849517f82a20d1c3bc917ea6e71d543b75371839e08529b7c65d0cc617ba3eac7d500154db60e88212a6d74514931536986ae1eaa9b2d365166d4d9e04085b2a6cb274459c84c1253a2cfa93fd101039e49fa9b1c6e704e14d8633183a508254d76007935ca6bf1dfc18e533581024cd44719087028d4d762cf80c122494c2606b930908f94d6e119831ea6b3035c07e535781ae06129aac35523321eaa97bc15125ed4d4e1a9838aa6a307cc7c34b33a6a227242a58b32a6a3151429f89caa49b0204926534f90ce205a370cfa509e23aaa36ec6e10dba17ba9a6c611077149e60979278a697035c94a5349819a4d1e00680e6900320044715345873211c2988d31103094d0e2168470a68346442db533f8e5a1d1a99ec77f0f614cee97a8180a67314d420d53378796123a99ac6490ee54cce02683b6a663161c237532f8c2a0eea996c0d703114cae1e090f4a6530eec308846ea64f065c992c0db01c200a2991c4c708524a2a990c3c125a542ce26390b2a63f0d743d8531d83a2)))) (q (q (ReplayFast.packedGroup 6 0x16747745509884252627efcfe51c66110c7ef52378e8625e2858c32d02ba0d449af506987260e5c91b50678aa616548c94ee98e8e464a76ec7850b1525c62a0854d12e136ae8338fa70de241a26cac549216112d62c884b4914b365477488a51dba07cc6d55507868e1694a82c51b030d0c46188858aa65b0d1c9964f2b82ae162a774cd951b7e3ba40f48f2aaa0716742815501826e0b8aa7fc5950a0553f60e7835905c51a2631386890bdd53ee0978184a36715742b591b2a9f318243364ab195a228d41a48ab08fb3013430887d8a9ef12cc5ef46cf8daa1b3c2f7547d839e0b826b5c5ab0b5251f2659c5ab0b52359c6b5947d196553d60d781ad0641228e0d188a299ab019c0474c8d991a3352a3cc04b28f153ce306804b037d53c69039094a9df096c19054ed8cfa0882a75c1f5155d53a623381c6a9cf054491a54dd8b5a16a43de4ce584125372652c57d0af64f42646cc8d194a07cc6724c8d83ea3232a72c62d1a1d538e31981e29a1f1c546fc4cdb9a1e336c0f98c989a3b103c0494cd599aa32540fb8d1ca9c318b40f154df80ce018c136537f84524dfaa6bc5ad0b5e535ca6f94cf17432e8453a54dfa9ae16b42d78a4916c62d161a38b44837b17f40de54dd8c5a48e603381e299db19dc1114ccf824e48e2646c1f91919323e6478ced192a07a466a4c8f991e079c0f68c8c991f323c0f98ccea9b719d434d4cf3a9b6537466781f519e553760f781e719c9536e66a8d1d03d633b293cc75d24f153660e98214a9af16bca6b8a4786820cfc19d8a46a9af16b42d794d716aa0ce452b54d78b5a16bc19b833d14c953562d685a90f7d4f3e2be857b0b5a16bc9e7836ca9a70d1c56854d1867628faa67c349068a2962a66c05b29792e861a18ba0a93719dca4d54cb814a088a0e6c05b039953262d585af014e34e2a63c67d0445531637a94c38c36194a187c30f06d9530602f94bc95870d0456154bf80be072aa5ec621039552ee3759492a9731a8c2f754b7814e039aa5ac05f296718740e554b18956130457754af8b7216ec2ad850908f54e2629f9388a95b145c2d254ab911e207a69cc06301cd22c64588222857334e468781f519b50ade15c851b056d52a60fa81f71b6d529e018908280e701cc0368490a94b184c11d86b2a94717fca4f94a1a21a1a6a4f1c61b0bf2278ca4fc03721055276201912e8b8b17142e4869aa93702841114eada9363ab41528eeea9370a6c14c8e92a27b035c255913d031152661e084a308f5525e07291f0a92b3aec77e829f1f85524e34086aca9231b4c1e8848ea91f166c21484c70d4a0ebc23440dd81ba4322a46c4090c16011c1dd535989424d62a45c5470b750c562f98314a913167c065818088f323d447b887b232211e428485b4a2f745ec2db5487808e182c20483b89dab40047be86fb1ffd368e324864715ad365e1ec86669b2b365c0fa81ef03f236526cbcd9703ee07ac6d14d979daa365aa42c3d90739520e0218094896b152425a93e6a90307ac0f78ee4a8ff1c246fc547d88be136aa3dc01b003a4742a3cc613037d51de17d8f68a8eb1fc44505473898a170aa38c1b905dd4c6e07580f926360612a37c2a11da545168a287709dab07c476a546d8a92192491185b6a8d73f1c75682ab1ddd51a63148768a8cf12dc2608a12a8cb104c1088414a8c711f4a30c55b0b69517e08993f0a8bb1eb43d787632331516e2a584bd010616ec8d49296a8b322648455457a8aa135a005c00b073d515639284870e39514e9498652a8a306ac0d48216a89f013c283544d809e014c281544b8b3a464a9ebc3350d6e42da9e5c12f0eb215241a493d7272b4e542db525382ba0602918c875234e48c28e0c5490976494c8e050f78aaa465487b873902264f2aa24c1a3034e0af2a22c80910f6201c2d39444a88f15443238083028e21741f8544581ae0f0428e856308f5510e37390b6a88315440a152af8aa24aba918c5512462498aa1fc56708f148c69188142a7971d649e5543d8e5e2062a1dc2910e6a1ccc3d554399bce50de0778e80a86b0a4c9dd54338e8e185428154278aea15dc18f53ffa1424ffc0cb81610b0e0f4c24853ff8a6e04d424893f9886200a29fac495092614dc2c38196a7e3155487b53e38d0a10ca9e9c55508354d860888028809301240268502a5e70c7c9798318a69f47443d7527380964fe28ebd19923ab1eac8ea87ac9117132c36b872280bb158c2108423110e222c02e83c8a303152c2db4a1d9f5e03d472d49e38ca6223c40b499b8a4e14dc20c458da302499a0dcca1d13360674a0581b90b1a1d0c2c7811b23ad16362c68a1d05ce06644f089f124b626b22c6c389070206e450e899b05ce46dc3a892d113c506e61c081b889ef097c0cb41b98e92067450e940b133613dc1738385071206640dc93e327e906e65c18a9924b62f240ae8a2112ea25e42d6877f277642dc3d5831f0d1a149429585350ebe47441498019003e00440dc927328562a6423a80d701ce3a020dcca210b1a16440c0858b1892113c214936118b2024461684ab010606e2939c1290eb245262db889910ea469c8e74a1d98ee28b44cd858f0a7e0b9c08d8b9102524fc24cdc19d133631f2421d34f0739057e0af9272831b0d0c097909902a2210c8a4818c93370674173836f27a628744ed87430332) (q (ReplayFast.packedGroup 6 0x60405b908b113221d42a48c3f0eaa1dbc3b887392aea0f2294dd08b1132469c0938549028e22240418c2ca28f43a488f45b38846049c2c884b70b6629360418b6c8847108c4d68423149a293c890911b07260ea494d87390a9216448a385490b2212dc845889910ea1dbc3b6851b0c764d9c2d99597147d4a6e9aa8746949f566c54c4a4d8a92164425b908b253a225444b8899149e05244358875234e1554890911b0e720e643b7876d0a36145c31d814700ee4efc94d8a4cab4723748b5559d91122f22460c88918f1108e2c884232b3a1554890911b07260ea4acf95a313e21d1c46093551461568e39c8549024e422c44a889921f2052443a91a7028e1dbc3b680770a2e1d5431d93bf0e8e4d5463584b725a94d563b085eb0bba1ed49aa559f865a05741a69572ab3b108cace959f2b4556864f888c12b41568e2c895a122fe27c2a91c4cb2a4556869d08a30ab3f2d2451091b5146156762118549024e422c44c91a72ac2051c03b808115f25656332926ea6d315243b74b498f6a423a211d59d13c2446c1d491210b22108c1968747267e565439587b526d1108e2aa912122360e641d483930e7216442a485b7112e21ac44a90f92b3e2d2497b94e7066a24c42118b94aa1f543c4e1559f8b3a1d1c99f872f2b3d2d2609385910a9216dc44c91a710ea22540a490f9096e051c3b7876d00ee145c31d93bf25aa2d22acfc15d03020c7405b8335246a15a4848559d93c22e0cacdc4b7253954461aa9510a60b1a842f744738a4a11ca463d3050121108e3da950f2b350f262c885b7112a45cc093889710d643e42d084b72122431c2b485670ac6108c0c2878d110e034c30d83c9118e1b0aacdc7b506ae270a950c34725414dfe138937f04dd56664f888c11461565e03b926ea7430d543da93a0ab2b2d4c52a88c11729549e2659526a3f347e40cc8c0eab271d545c755918e86432aac7c12927ed56362a485b7113221d48d392caa3f347e4607530788324c1c20b558b883e111aac4c6112825561e1cd9062ab0b019c04950cb895e0e6c86585b4a28f1d548a355838c2e1d1aac0c319058609aaabfc6e72afb1ec42c2957b8926125c1e584dea7db524c9f686acaaf355143bf815d09ce16b42ce858b0d2210cc06680490dce149499e55718b16433cab855778226483a877c5ad0efe43bc18f55758732141aab8c6e708652b660418ad8966b222459a51f9954628ac63d85490b2210d4093908b112a226487c883d10ea469c8fc8b8d1112483c0a38c73022655d45ea917f02a2539c6438185066a033c0939570aaeb1674196815d069a020c61b85552236465c1d49573a67e1d1c144831caae3547406b8b0718c64d8e0e79362a3f3049c2a487592796498c90d930f2a32483c64387390c7617d45ea807702260cb41a893bb04fa47e415e8b07038a1874451881f111e452c10b865303720f642ce94fda25e141a937c2e724dd452e2a881470ee201dc31d8218846706b41198231229543a6292852729f9437619391e096ab049c8f94a65867a0ce45aa4a47948e43745324889a5f6146cab048218aae13248b248038b823fb23a9c34111da143487446c982a20ce4401956683fb09cc55741fb958212e409385510102192499a951d199e1fd43fd85170eae1d4c87c81491042233c96a81fb03fa1c1c38281a30c061a5c36489411112230aab7c42101ae0614966847aaadb0c9c89f51cf824e1d541a091cf2abb43e48b9955caad70d048a0856b22d145be0948143231a1fd42b5917322dd55a67de85c11f59559e0a8833923bd5596aa2876506ce1ec413582712aca08a4071955f232e140c30a933eaacb1d941b387b104d609c43bd822901ce006409c9563852a0b928e7c851239e0dd2ab0c5932425557e08f81210051473e2a888d90fea473a476c75506820de48ef88510ad623b2aaec3412ab74a7c2b59234aab30cec88e9516aaaf3e4c2e08f8aaaab410c2e0902eaaa73df42e08f86a1530ce409394e721524392aa8d0f922e606242b5929eaa9f15443b8554d88863e82667c551199d552e7f085c11fd5552632d86612331551e36c836704e155161b0877f2a7d550e3a18c02aa83073c46e822904d154fe0ae832f27a154f61ca84e90a754e7e00f84ed273d53ae7818f8729d64032a9dcffd2026110c71f55398ba6176c3365537835e06ac17050dd86724372a9ac41b082a54ce3058282aa63018ca97c041012554b61b087f923ce4cf2a95cf6d1faa0bec81a51dd82b206bc14b85e92199150e2a191dcaa5313842c988688edb1db42858772aa4f1b6c99b490d81be4312485c90b121a00a2a92c231044e0332279c54d0b260e6c3a184f2aa471b6c87055218eca1d7c14952fb8aa2046c97d44f58b2613d2a8fc6490c8e26d286ec3370676295a76ad0dd1da95076057941caa3b15448ce52a98aa24aa2245c57309154a36097928ca99f0cfca67551b8086023aa52c6872949287ea058a1ea437154490d55198aa24a5a1e4c38f079151fe313947ea8e7165ca39529980ca506a06ec43101b921de2cf9298836716b443b41a1834206caa7fc55329fd545e3bc833b253d545635d943f0f21544e4058188a7f3125424983d327f154463da838aaa1f1d8c3af919923061eb287ec4e721f95436273859d2a17162c245c0b109153ba61c985e90bae) (ReplayFast.packedGroup 6 0x154409391d306a2579499a91db16021d443ac91011711474e09395cb1901276e1b78183005e57f48e9927f023e04841b78183005e044c0b895ab13b6049c8ed8759171156ae1aa8765130228945e78551024e054425c93352bee2c0428b95ab039e55bc1718c5d0a6e1b9c48641458aa2049c0a250038de2400ab00c3cf21f956ae0e782db052a17a439995aaabff06a40d6824aaaf30a64780527fa4fe0cb42ce815d0302139c21a95ff06a21dfc8779579063d57fe93f832d06de060c01786eb144a1ee46408551024e1d543b7933510ea2c049ba8b8905ce0d341c5527fa4fe0dbc0c1802f2bfb28945e78551024e496c99a8b892bf30b9c58055df8dd645be5e7916f24b60d545c451d3944a2f3c64085510eaa1de41a391d2a4ff167484c836f030600bcafc8985130228945e78551024e496c99a95df17122c041aa876522022ce4198927f036a06dc8928747017e1cbcafdc8dd05bd49fe1988253017e031493f55f98dd610d4ae695dfa242577a4edc9eb24b6276aafbc551024e1dbc46c88e321f2421c0c2814701de03a471355f5854a3c0aaf9c64720d5426684c8a24abe3579c308858b0f061ab2938c40124e157be0ed82e4abdb43e40758184abd715440939334abd305743bf831ea0033e0480786f72001579e30886850d5957969dd90ef035e00a2aefc6eb086a137caef55e3807e18141cf95e1904620540d055df89724012343c6870d5957762ed86acabb7013c09155d98e5a1e12aebc3cf01161062aeac12723b5574e0e88216aba3174c2f18746ab9f035c23d55cd96922062ae5c75523b55726031808eab271d64ac955c78eca57160e795c385b60b8c0998294ab83076c17155bf8c2a56f6026828285af049c9ab42d585ae0b5429d55bb8eca1ebaadccf87202e1bd480655b78a42162aaccc5ad221202ac2c5877d04694e8e3979582a2df16748fc86ad0efa45ba8fcc60f0c22141a8b7cb490e8e524c88f85250f612d262ea85e30d5900be01791f9169245bcacc811327be0ac49d195b3a79628c2accc02f169245bc08993df27df496c4f8488b8f6a222a9efc12f211646a4a20516f944a47e40178b49022615448b793931b2a32029d1c32d0f6a0d449ef529b8ebe42128b7cb49005e044c09794410fea43e49878bcea2db184c89a4d95869245ba5a4c02f274656cc4f091f9005e4e8cad99599022616445a4875502ba0cb42a48d9505ce4fbc510859d0b6e226443a876f0ee21ce44848905137e19348748a0a9b2b044c2c88b490eaa057419685490b6e226443a81751b2a4fbc3b787710e7219345058909120a43a45104d95822605d4196815d096e36545108121023e0d344848905137e08ce11986610cb645b2119c1cf04664a6c10a4b49969228c2adac0ab01995666ad993a10b225662ad9c5490226422c44c95b1a34e483aad7c73921d343a432f865922d956b6116831eab57440401453a3a7462892ad2c70b04d54e8e8fc93a3272647e401793a319022e243aa81270aa2044c0a191db0fa61ce447287710c76569497d8c6eab4b26044c2834d02ba0cb42ce8121023e43a4618923b16020b9c11950e98aaa464c1d4916d0ece0f340ee86d50c7108ce87481cf23260b6c10a82890c3208cc367826aa74742643da93a317110f7630b84fc805f00bc54f83dd005e47e4ad2936aab531674a7ed12129f9569e3078744ab4b28949c98551025e1d64640834922de21049ba82bb10ea0a8c9315375900e4dd2445c6d711154eb69d68b00ab3f201caced1a72a3950ce1ab901ea77f0f4c24b53ada75a54729b5d25b179d4da60e2914a87bb00bc1ee8a9ea28f16742c543dd805e289401791f917124e8484c8c810eaa4bec093855118de0f7461880832476051c58087d305ce23943b78739228d42666408bcf149f1d545aa47c9a24231ba2d9c5ab079643f22b1c22704d513962ce84e3a866447a1eed12122360ea4acf43c981c600a2017c3c9005e26b41ee908b113221d493193bf14f90f762a48a4f22421ce49b5402f879247e401785490b2216dc2d98895107a42644f8407d8eb24da2017d59d0a92422c44c91a7241e5464017887524c6486c3ac812f112a20f4a24889710d643e42c893950b425694257807d07ba0f8c44385650ac6138c2728185088e027415187c9057a206c45155a5987e4c3c3da939117595676845889910ea498c39c82b1224251c42a4908b1132469c907887524c6225487c930f0b224e54ad2832d2b39569646087b505523faaad0c59d0a0d4a9638e86db09ad222e0d9888b0b0a10bc32f92a4ab370d4485b55918b2216da9b5c59126d516ce2a4859127264e545184423aa3a2b021e4c3c9135a0f248fc84230a92164453e84af0b6a226443a91a70b661dbc9dfc5490b2212bc2da8899234e21bc9df45b38a9216ca9dfca4f0106167497045b38a3647121e4d1f908460f244f085b30b22282cad085490b2212bc2da889710d6167421a832d02ba060405b93bf0e72447c2838523073244bc97a804d218e184450d86db121a5494abac24d01994efe5a485490b6a226443a937314614a6e30b9572918f231c10d45b3941628842a485912b210f268fc85b3211622648d38127084615240a3929b27420f24041908b112a43e49aacc3f25ee2eb21e4d08b1132469c0938549028e020c0ae859d065a))) (q (ReplayFast.packedGroup 6 0x2304a238c3e87db23d41f691cf24cf339c5ca43ed83aa23d493383ed239e23021f6c12702ba166421a85532c62044ca2087f521f20524aae83ecab47184412643ed824e30fc643835909660fb49908b43161a58cc635526791ea0754192832f024e272c5a148f583aa499c47a4ccf8b3205743bf85a909ce162c1cb93b929ea155c3b2835d22d61ec4877831f0d1a10ca47acccf2b461bac2ab85990f76170c24c84c9024e30545fd80d711e9568ead188891805568e667961703aa049c21a95a32b5e044ca2091a7182a4dd45b055afa77205742cc818129fe44841d4933f0e8e1cbca928320ab47155c2cc8ee902ba049c2a884352b46044ca2087d311ca252c60a8c0f0eaa56bc3b755a38aae3ba49dc84e702ba16642d4818129fe44841d495d1267e1d1ca7a80a90b161cacad14ccf999e499c0ea563785da4062b18c5992c6158d61e092d4999f58d45f28c150c8e020c3aa8cceac6b075409385511632303c5f28c150966020c3aa814724761fd48d38acf21f205248d7937526420cd45b08bfb2c67089c0e786db04d558c60c0962b8aa6012493f561783aa58561978b18aacb585483353038f66423a4e5c7552ad523d635d942d10fa21ec40688f5030a15ac95947ff89920f2c2ab89cb10411dce308860708250f9e093855101ae55bc0c28517100e21d48d3876f28821ce4089911e83f721d4437877326060f9a0ead6172c5655b44a1893f0f0e049c2a88599030610d4673888916a62f243b284e70aa60d9cb108bd504f212e40fd9447039e2eb49dc916b178a108406b81d50ffe1adcab28b1683ab4ee41b387650b52044ca7f91210752075499f90cd0f56589ca8685c11cd558be13c8c36ac5b09e4583562bac2e55b48e78bdaac5321541bc56278eca0d9c3d856258eca0d9c4e147578aa21d541a08756ac4702fc46e56218f66270a486d3b90aa63ba41e586db121a42f446e80e321c6557c3b094ff22420ea43a3561f8db61c7a920cccf24821fea612c7b30dae133461285c2aa8f073caa3561d8eca1ea2b0dc8691009585e09385510b322e7c4a6894b02a249ac92d8889182a2d8460184e70aa6585c5f293b92c32303c25c916b17f6035cab781850a2e201c8d3887502861dbc0898739234945ae3b285990b5245ac1e584c9027223742e190cd0862162c3cc848eac331ecc8e45617824e154404184b3028e511c3fa8c0f21f205243d9932111be13345fd5447a88e42241cc873920cd58561cc8444a11315440418647028e42243b656138eca0d9c3d756058c0e199aaeac12f2281556e2ba9604a707161c0c051e78f56479c3d84ce7867a049cb0883750eb2049c67382a9053a4e0ca204ce78eb2049c9318ce72ba9499eaa28b18a35f43e48b9955aa31b049c8c69267053646bab08c7590aa2214442a883d10ea469c15d92630546050ab07c64709621c12b06c7392241582eb058b9906822f42b05c339068e302ab04c5d90bd61d1ab03c7650db2073c3d8877b2b8558162c4818083ab00640ea8139222a0b92b01c2dd2c03060c0cf55fd8d4e185c12755fb80960f72940c5d1250157e646e9600ab47568c21955f79fd257961528f009d5b3ab477c8fbf053e3adaaefc5d70bd21d1aaeec74318e5572e31b81e2a86b175c2ef8668a84b1744aee4edd8bd217941cb8edca62f175c2ef8666a4ab17642f086689a6b125c389849099cf0a6c41a4ccd99ce333414f8d34a2df02144dc42dd833a0b7274cc053262d276e1db83b5225e011c305821a9307174c2ed866892ff013c27e484b90820d2415d47578ede236487c9173258248d234bcf85054e3b8a16ec2dd144a0ece4448c6e85bb067416e43298ba617543c242dda2de0ecc1b78183005e3a6416e8435144a0ca41c08389024e15444c0898502ba1a5c089811f02861fd43e990f922e62394a1a95cb0baa178c3c0942519011a5e39c859d0a0e276c02681808653049c2a8897f13060bd41b787410e7a2ce492a8feb20260aa419486970286212c3e9910311ca18f43ab8770a4ab1bac92a516f8766057474c82dd0e7210d499d8113023e0dbc0c1802f1d321bac21a8a251692154409381430fea1f4c87c917311ca45bca1ac3890702572c640908f2869572e3aa90930ee22e2432495f8a2df1bac3588b4922de4956aa287b8a2df0e2cae5834d052542660868294876745bc1b78183005e3a6416e843521322f3c25c83b307120e0492a95c1a4b62e2292ac6eb0eca0b9c3d78b010dce09dc92a43b3979e26044c2843524b62e2459c83550eca0ecc090817104a208a4ae095fa87671ce42ce8507224256a44ed83b325ea094a8b7c36f030600bc74c82dd0e7210d48b783892bbd4cee2ce8507224247e499d55df8dd62d245e790992bbe048408f925b052a2e248d882e70b9945be1b78183005e10d48b755cb9fd60a747e455c1823e048414a85e90e66557c46e95c0a2df1bac5129099179e2d248b7925b023e2e2414a835505b6073c0ed8b012a36020413b8db69d330cc459c49db8e72167428391212b520ee4618860b0c8e3a6216ec19d13b505162a882dd028956ae0718074a4ff154c8d2927b29fd474e8088f850df6402a4edc9db24fe044c1b78183005e28942a88127266a5754580875905ce2e224edc9db02ba0cb493f811f0242044c1b78183005e16742738985144a) (q (ReplayFast.packedGroup 6 0xf2c95c91bd0d4a0e9485951bd8bde10748de53d781ae43e40a4818b27ae4c22b5bc76506aa1eba988c42101ae4c42945c0cf251558f62cf963cad6b167c24c84ab097a31ac61f84292c7b0e8c9f8817108d54e1e268963c90ff4e1c29a887ea8c7202487c887b112a518a43fc6d710fd4e1e21484c7270d5ace2558bc4836710a40d95383a70611aab58c1272ac12dce5b993cb18a55abe1b78183005e3142b56c5852c4d5aae0e286b704d95aa61e8853aa57f229c95f8028ad4f163c08d87432b195a960e78212ad47184414156a182ba53d298fc765263d22063a18880ad3f12ec2dd569d9122207a561c339158549ee281927b232d5a6e16e8ae4ad334d0442c5111809e4442b4bc89311854a7e2a4929ead2b04bc19e818aad2745e484a529f90a221648b99191253d29960d781ab05c91d4e1a08a6484eb09d43248752975f0ce41a08baead230b74500568f83da5332b46d55f22415a2e0d781ad06315a2602783dcad0f0b745f856858782126c1f456838b620b72b40c26f2cff01b40f1567d8c22183c8c9567b8c221aba400c5510eb22002b3cc5db0d5d49862cf858724c24332855c1272156061264fc06f193d59de20f846eaceb2e5c9358bf2ace7018c0145671824e04bc4f0529fa81e4a7ab37cab527962c02994d32908d54cce22c9332acdb0cf409791deacd7175c01451e78eca0d9c8f356698a4a447ab33c3af0a0d59963bf963aacc7044c9f0437790b60ddab30c27906ed597e0a8932cacbb482c1bd565b84f2035c19c951290170ec4475880aacb302a42195657875623ac024880ba89a01520c3c80b030d309661286d7099a15cc2ba848f0a6a1ea2995c49b265559568c39626aca7073c3b2836705c559462a483410eaa049caae91b32c8f2254b23831aac9f09cc1bd564d8a52162ab25c3a327e221dcafc564984f2035ca8955f9a77257e4aaf56478abe16dab20c5850aea4cfc1d79640ac8b0cccb21c6a9019611bab20c60f08d158fe4488816ac7b46541d1926908254f9e2a493e6a283423c8a087c2ac771b64b135205a40a2392964c50d259158e636d871cac67073c17941fb8c8e153443a81fb0a2e470ab18c27306f149de24e9276ac4315244644b4586922d1259ac4211669511ea23858aac2f1b643738c5aac0738b46e080e91cdd56be1ac921cab4704bc476555181ae1084ad752fd84e62bf28fbc2392b6946961978180a2831ef4389835d8eca0d7499e4ce78c220ed2667c3592a7d1c1e3a18c6e887310e438346c982a20ce419386c90a1a4502587c42101ae2cd2364c33902a20c9c84d914119ce2152279c75525f90b7616e84f32c05150e0e7821689e7075466784f31456150c3648a1b01ae274413c91a52a8a27c2364cb0f04f21b248d28647019e47dc50551a582a20ce41939512961f27c4486d54513a1150e66781d509e628ac13c84b914621eec2a148d98aae13242e1454386825564476854313e204bc828835913c1150e1a083790ea623b442886470a3205248b98a0b2a2a132450d44f3999e0754b0b89f12aca28c44868755068228842a184f311b2282c8b995510f26033c06b86b7217a286a486c55303aa333cb0b89f102ba24144848599086a28c43aa8341121a1ce483391a502422c3c50d80d72aa221441ba89d1064a0a7411395a321d22784097884aab4744bcad183b8921b333c0ea8a3106821d54b0b89f1086a243450d842101ae554446c876f0a1a1424ad7c18b259a2cd2486ca310eaa057448289092c422c3c48695af13c20c94097956aac430d043aa89051212282c2a6876f11ca216c1ba8b0f064a58c2b0bd25b21ba2784518960f8eca0d9cb1054478efe43bc18f934b8d2210ca958c27906f5499e25090c69aaf10742c549d3865e274a673c51b2561333e0ea89fc966b128423d4b0f823e048426686db27f2038c06f955e91eb12cc210934a87cf1d5445c41d587ce075447a926711ea2c3c13c84b9024e07541f3877f02ba16642d484350eca0d7484787b10d6e551436f86e7166a0dec192831f046217042198d190b152cd625c885121f205249848b30961f23d42cc83e71aae58640ea8b352a8a339c5874b358b3258643bf84350eca0d743d895450dbe1b9c59a8ccf0aae05742cc85a909ce3ba42c58433004205cca234d5787ce23d40ea8d5724cf5514b0b4d578efe05742cc85a9086a1d941ae908f0f621ecc35b926704f2355c192832f06f6215c467960f1645499e84787b30efe1d941ae87b102ba16642d4843524ce355e3bf831f0d1a1b9c11884d9182e10cc2c58d191aae0dc46a05267a11e1ecc3bf876506ba1ec40ae8435065e1b9c9338b34ac2f339c58955fd858a14ea933c5990b52139c2a9858b02e6499c8d255658f664e3e1b0938ea4cf1d24ae8927f001e10ca460c55323490fb62ab83cb099210521f3c3ed11ea075493391cf118216642ab86eb0f76170c2648c6b0842126409384352c2e56bc08994410fea1fdc3e990f9029221ac47292d307ce4c2428b855f23b6553c39c86ed2ac9499e47a91cf11ea07541f6926711810a061ca8280a4cf155c774859902ba10d4b0b95af02e22d0c9338c87132a43a411383592bfa55cab0bc32f1685511e273815d0b3216a489094ff2ba24a041d485ef267e1cbc2c58323046210ca1f6c8f5024e0fb413c88ed0972) (ReplayFast.packedGroup 6 0x498c61b88e321ee464484a8c728a230d2c3bf8549263e1adc3738c630956035ca319309262616ea229c34b071e114c5c6945b186e43dcaee44538e720d2c1c7832d0efe15242d8908f263e57741c486e7232a318c26e8c3709560f047f0808305524baa1c7c32d02ba1524846889910ea469c2299263071e55dc326438f8a921304846889910ea21bc229876b024e469ca8e8895029243e42cf815d065a1dfc1a894f50b5a1d94847931f07121adc98496a72856139c877858b072e10a45798c292bf20e3a229c127211a22648d3951d10ea225441e859f065a0d449dd827d0efe05742d685490e7214449078113030219343ac82bd038a5a9c3ea84e708a51f56a38914b15f11936a448b128a231ce48468899234e22540a490f90982167c093815d0efe16b42a4931f0d6e4c2428884e7232a162c21491c51851144637396a718b1114e22985068873474c7f494a52bc90e3e2cf815d29ea060406380c127010d2e2a485b10b4e19341a5838f02a21f54a3385bb112a225c450889b21f21fc4467930f13760d5c50b89e10b221b9cb1387650eea55f43d780cf0712061409285112ca621a44df82770c9210e407f49bb86de060c0178a128fab0e3c0a8834b0c9a15242d8812713764c3ca738185066a5abc8468899234e049ca8e80cf0faa24cc4988ab50dce09bcabe85350ebe125c24a8585085e442426f87ad23a24dbc1c481b7140e086a3eac0cf0fa926ee87c88952116423462847d58eca55fa1c7c9f10b6219343ea84c106961524093908d112a226487c887510de469c1c792630ed626ec0678b5306aa4d8c21149bba4c6049c2d681850296250c49f8bb916a62eb43b283cb162e0cc4ab092cb1792044c2ce93b921fa588c0c0438f8b6219343ea908d1132469c44a883d0696049c5dc8423071e033c1ab86e704e207140e78b530eb24f7c15182bc871f19341a585b10faa1ce45dc908d1132469c0938423112a43e423a85490b4e06142b2814f029a0e3c58b8b5306620b9cab0920f1792044c426d5a911691f561b7818310990e3e44c91a710ea225441e854928b61d6490d9519110e18f4a24807900fe0e3c3ea434b8c9a0dbc2a485b10306136c1a58151137600bc6218a130956035c0939152937705442a484c10b76225444c90f9234e26ec50d9311142d26ee9878151024e54740c280d715e62df41738969828e03bc7be434b86de16c40c1834b109b00bc5da434b8a9213042dd8899234e22540a490f90f0e0dbc5e289f11772035c988842125aa542423e81270b22062c0a7814d0a2e0f1c1e28bad0d724f9c49e89410a921ce41a58bc92242044c9fb476b81061daa326c64d12d22134373893b169e279c32389bb13aa1d648e049bb93ce0d5c3b287af071226ec4d880970cde09dc0428dbe969f19344b4884d0dce24ec2a484c10b7622648d3812708462eb4a2d8b5305ce26ee1ab96270ef6571a426c549098216ec44c91a7112a052487c878706de27c40938bc501ae4b549909309030a062c28b83c7078a2eb435c855f029e05349f3893d12821ce48ca8bc906971cfc39d91030fa2213403f9519069525a61ab85490c9a13042dd8899234e225487c859f02a226ec0938185019e25a421486e7092e14d41ca852907a21ec43d78589070e09c413781ab23322af4acc957703012af62cf80cb0d56094c30c847092d3152426085bb112a43e40a889bb024e061406b930f16fa152426085bb112a43e40a889bb024e061406b80cf1132469ca8e83571136233c57982e72ca625a431d926f140f01dc0a34969839e09c435b896b12d21c0434a8b310662032c12981b52a81277693081809377152426085bb112a43e498789e113761b9c49d842902a20d5c2a484c10b762264437889521f21d943d78389140e0614067849704e20efc0e789dc940f13042a481250a32594c4eed51f141627744df49bb9376286c2a484c10b7622540a490f92642146c8e049bb8a9213042dd889521f24c3c4f081510a9213042dd889521f226ec0c280d7143526ee5058a1b06ae1d9409285190a9213042dd8895029216b40c180d708fe1adcb1387af0b020e24b2982e305be076c50389bf04ee26eca038e6a940f039c4f6c01f215d26ee13b86491cd924e617c8f528c9b193425584bd18c61b9c49d8c368c9b15242dd8899234e24e432689ed024e27b4a8e8abd0a920d5c373893b1752516c0418b4f02821d940e7962702261ebc138826b0b120e1ca44941c8c9b15242dd889521f24c3c49c8899234e21bc5c686e712760d5c0a884290eca1ebc1c4864d024e54740c280cf04e2073c583464d8dce281c4dd8185019e125c13883bf039e19324ddc1250a32594c326c64d1375277604283ee927710a42619336927315242dd8899234e22540a490f913ba1d941aa8b79127624e44f68bc1024e547496a932126122af41df8ba90d6e0b9c3d8877d0ef64dbc96e91990eca073c138909f2d7b50741354b798a9216ec5158151112a43e4093818501ae318a4eec89521f22f540a8930f13ba0b5c5bc53af86a64ebab5dc0d70956049c2a49311030a314c40390f928c2469c44a83c1271230e463a96b9aaee4fc2a30c80921f221ec44a946108f5523e2d5949123791936042864d07dd4c4625585910b6a225487c81492621355ea478d56a167131c21494910b56))))) (q (q (q (ReplayFast.packedGroup 6 0x2bce19e837895d710b405a4a4d8b3e032c355846f08e20e9426e49c989d227224bbc1272acd25ce354846e921b42542dd84c118e5241e25e84c117c123464ea8c02917310a42494741898216ea33dc5b1033d109e0ae91a48793049ca20434b84f2130490385ba84671d0c5c1414589da13ac14b412d8852593424b40c7805e16c4b00402f8b62060c1b7834b0dd600bc0638a17018e0f241a5812d0eaa15244f88151068e22e489e80cf2646286a096c34b0792031c0a2875511a22434095812d0a320cb41a6968b02ba167c3aa8549120e240c4848423143612ac06b85bb112a22640a4887510de11ec23f867b084e1afc3b787390e821cf48ca87d1141600ac9048233137d23461a583c9018e05141a6832d0eaa2344486d1b714412346b45815d0b3e15244848423143612ac2dd889521f205249699321077e282c8ca8555270e1754ab94145a7962782063c3c90696031c093926b0b620dbc0c186eb005e2ee42d8836f03061bac01781450c3f5a9c6244145824e1d54196861f069a5a2c0ae859d121a044c46880812476051439c8c1f12c243a2486c7550a922344a8e923b0fa623943b7960d183d23462ce832d02ba1524326896115d6307c9dc82328c3f4f2c5ba40c78b3e0f241a5890d02ba031c30f8127279615242d889311266108c5be84ab01ae16ec44a889921f205248d3932111a254745b683bf2cde13441d1855512b31994209461fa7965a9c5c1423385ce0d34b4581cf04660a1c16d40c786960f24486832d069a5a2c09387550a9205742cf87870c3e25cc4ac842302264fc43268c29095616ec44c8875234e547406349738a923ba42aa864d12a925660ae859f024e1524211864d13aa483c4ac8c288c3f0f241a5890d02ba167cb5381270eaa15244ba897712e625e43268c2d2166316425580d70b76225444c90f9029221d48d3838f030a23443b7920f0c3e1af40a7814d078e1d0439e81190fa1281e2149364921b049c3aa926b121a152432689d5175924363c3890c8847139c2d58429098e52446ab43c988460f2451849578b5647b21e4c34b0f6a0f249c893ef13c1108e21185b106de060c1a586eb005e315c21181270a92255c44c96a7234e19349078c7928be30fa4abd0950b765ad463c442386961ed409385b106de060c375802f0db20d5c4e187ad12ae1df43da959b177224fc4a1842323a25524352871c92af05441ab834b0f6a270c3af85250792049c2d8836f03061bac017854912ae1934503838502e605dc7fa8f8709ca38fc1a1931b0b1e2e0a503c3570f6a270c3af85350a4a0e2ca38925b270e2db24abc54916ea516c4ab44238f6a21fc2a48423178a25668d384ab2341255e0a8896112be2dd460f8343111644f462243c9a7420d2e1e48a2b0b620dbc0c183c9005e0d2c2a4812712ae564c5b9895927965a9c3268b8113aa2da24accb8f28b630e487b96a718e9255e1e4834b12ae049c93587550b621ee45ea96af065a4ebc58380812476492c61b89d518e5255e09385b106de060c1e4802f0696152462996a718ea193461c919527e21f5439c811318ca56342af96ba8fab10a4261963c8c9b12f4041926c879319341a583c9098215242dd87d50eaa0d2c326889910ea16c44ab832d12b125a606b930c92b31ee49d79201137d255e2a484c10b7622548b987d5254219344f847d5869628c4326c1270696152432687d5211a226443a91a7028e483c08989570eaa4f2c3b78739224229324abd08d1132469c2a48127098221d42ce886f140e30fc2ce855524622e523eac64d069615242d89471211a225444c90f910ea469cb53920f0faa4fac196876f05521ee47f5464d824e0d2c2a485b112d21674326832d0982423444c887510de469ca8e8a07241e044c06389570eaa1dbc39c82ab05524484ad484df1e0d255e196834d187e0574890911b0c2a55ca063c32d02ba1674089818127e2522406380c112ae1d543b7873905560aa428383af08b244d47834957869a2b7c4ac895705ce4e040e787512295281e041876b25f20502405c0c710151936093908d1132469ca8e8875112a43e42ce85491376051c9078077140e1db431d926f0c99281e089873922424d524ead3f1232a044ca1449bb8a92191cb4f84bb1132598c8934969824e0d2c4b4832d211a22648d3951d0b621ee4b5393af15f125a61a5890d824e5a9c5e4926b18f10f26ad989e081bf037c1e4484d8b3e161c0b584708fab1f549e5930f17951f565a592f717091936093842325ee2c32288c861115d114e9dd82890efe4c7c3b2859f02ba0c7ca7a85ad09ce43bc2c5839704b20b8c29381392abe13921c7c4ab26110d2e1a5838f121910e606b930a871f0d2c2d8838f2d5e423444c88750872144493184528a2310e409385b106960e3cb57908d1132469ca8e8875112a20f41968351277609f43bf85490e72483c08996a70a220e24a3896690f5514460898739109a2be45c1875926d20af2229d545162510e609385b106960e3cb57908d1132469ca8e886f10ea13040ae832d0efe0d4418f93bb29ea16b42a4908f263e0a241c4868d08a61dacb53843909ce1674a8690ef0b1610cc24189691ced10e657c8979185a1d24965936f0871114e3bf931f024e483c0a382a91fc23ddca1880ef1ce50e3e093834b071e114c2888b8d28b6) (q (ReplayFast.packedGroup 6 0x5440a083b10faa430443f80cf030a43e444a890c876305045c7837f018e0ec428286a511b612ac8e948dba1f2225440391a70a964994b5c90ee8d4b031c1bf8b8f0762141487c8895100e469c0a0854b024e060c2d8819f09a2236c2da84ab12ce25941ab90b30db2270c3be87210d4a474246dc54b21de264446d450582a2049c2d8930f29ce0614588833501ae259c4b28b7b0eca1eac3d785850ef61df437185ef149a2cba1d8cb8f02a2049c1bf81830b62067c06387b50762225487c818501ae319a0a0cb8f0a96049c1bf81830b62067c063850512d221fc5c98b41100e43e48d3889524ca43bc61d80830282044c1ab86e70f5a1ebc3bd852509c92d062148151024e539c0c28335019e2d024b4c1510a96049c4b4818501ae46ca4b4cc670a9625a461d4b1182a24c3c0c280d72c4a2dea282cb8f02a2049c1bf81830b62067c063838307121ed45c98c65112a43e49878185019e035c58885049727130425e8c3496230e1c1c1854b18ca226445091a70fe22e4c58886e726c6589c2c4909f0106020456d4b118852152c5b580830dce050424b8113162214d4943948897271ed42a5864d186914162d884dd184e474c5bd80830eca367404b9101039e141404882710c4e58149624b8f8286031c5eb4b418dce2c5697f87ae90ff1ed443f4abf8e46115c38e48db87464ee49f8855510ee044c08f828111b605024e2c5170f2925a625e80d725f1231e21586928a0b0d4c9b8926f2202011404843b18a9642342dd84ab18c10e160a8917321f21de4a83437f818e2c541bf90ef070a22548c08e72870b031c1bf8143162a2e3c63390f9070a430406792f117ad0e1606381830b62067c1b78385066227121c2c5b118da43e45a08b9321de1ee40c1819f157e45fc6ab8a2e86ff031c0a18b15171e319c3ea837f112a39cc96a908d18690dfe0638143162a2e3c63387d51726139c2d887b90306067c2cf8969070a0cc40b9816d06fe255c194933f0a0a141c292852707620b7c90087350f0a176c33388c729d525a60638143162a2e3c63387d521f22d042a385b10306067c4b48d57824e193255fd0f916822f4c98893af012e19bc9508abe971f12ac632889521f24c7c5eb4b158286031c5c78429098e2c54a9390ef0b6231b42db889521f24a2c5eb4b15971e031c3ea8d57171e1f540a180c7168212f458a4b41987a282497b8baa962b031c0a18b8f0faa131c2148c651132469c58a8b41022639b4945d28b25e305440c48185068e4c6a736c9ef2622049c2a581409683131cb2085050a464bc258ac4e70852131c2cf895702d611bc35489cf162a4bdc5a04b93a61a2e4c6abd0f9112a4b5461d4b93a61e277c97b8b92971f060c2d8819f0286031c5c78c670956319444a90f9263e27bc2a58e6d1aae01dc9889595157d4c7e06b8151265a061498dc127145d4c465d5808313dd2e3e0a180c718ce12ac632889521f22e3c877930d22fe4c3c5c9530d93de2d4418d8bd8971f031c6338143261a15a420f8b8f09a258f25c7c0d70956319444a90f929f62e3a986c0d70956319444a90f90292573c28c818502a22f5a3e8c12f0fa14a6e06b84ab253616ec2af855b0a12062496695cea61753bc18e53098dce0d421bbc377114149d68e59274a5f30f04a3052eb8d5211c228ac189031615ac28a52d5897a522a94dc4ab0b7231d444a52098d52134423751ab82ba0cbca44445381961aa4113832f04a1050e0638a2d0a96050c96a80c7121a31dc44c811b2b61050e063814314590e3e8d585ba86a30d8499e4143824e050c3bf859f02ba16b4273858b0852107c96a80c70b62060c0cf832d06a24eec641920918ce130444a80d721f205249eb838f29320e2435b8c3b08a64cf494d93f0a5ab050c2d881832726067a0a1c5b102860dbcb004a29a1f245cc3c887930ad654120a1c1431451424e12885cd049528a60638a2c92d3031c51484c1145e16c43dc8e73112a43e40a4917312d2424c50c89df0faa4ebc50489bd0cde025c04292a18c9637fa93ac8950b7149b601380150245498608695da979746ac8464b2181062b520a1cbcb02862c8291dc1d30431050e089854b024e031c0a191a7113248268468c82964305742d88183033e0cb4a4489c5030616c40cf815d065a52249f88127018e152c3268b20a4035064b339134a3db0e5c1c98470a3a713046304e0f9c1e03d47354bcb830616c40cf832d0a9605742cf80c7069e5a2c5e591c118ce12ac2dd8d571cda2c2c03b808324de199461d51c199120c6c5c851b38c9a309a8d7c08315b5469627684eb0525454e3c985172a2944f643b955ea24f152c464510988524efa877c58f18ed42ce3da939c8637152c09383490eba4e548d9855f06351f463ae831a8d731ae43e8509f8b3e05040898181291202dc0818277155d39ce63284c1145139b609392469aaf035c255889521f2049c6ab855f0309355e093936698eb052487c80d70316062428c92749873049c0c54bcb8db630e45e54c658b76152c5164c398b0a131c3a79491072a107435284690c161c7a5e5c5ab0852131cb26874e971f052487c8b6b13be58d45bd4b85822644825c0c76506ce2994b2a4b79a2f216ea5b9d1b3024e15243aa91af2c8d2d2e7fe83e32019197e32f8b4a96d3012c8fb4b4f8a4e0b925a5c6590bdd) (ReplayFast.packedGroup 6 0x1b9c85e8b392537031c59f41b39646214444a935716724234845929b167a06cc595535796464d5ca29c19d16314d5e1bc82790b32586459e447d8682062635d847d01ae062239fd57906f1159639f873b28a50ec61d8851d0aca4d5ab33c3c129dd598e1b495baa5d3035c25383c1024e4ba48e256578a9e020c973564d8eb25a5409783b0ac8f103c26f56439b6e36940f38d9885bf17743b3829505bd59063af829098cb00cc632563d9e6207d47925229810e48a2b1ac151282958a60218122ac2304a48e2515b8236456a41fc3490eba04a43bc827f107d5836094919c8847166c211560189964cdaafbc5dd0cd9493625b924c836706cc59855e78102054485555e58a8a55da41fc151107d46365a1836914892c9e08d8b36963f2c7c2518b26963f2c7c24e8b1a907f463441f55dd860a0a42938c45924e1573e30592f4ab2b14ec16895caa1f7187487d54ab8c36194caca88aca1f7194ca5590faab8f223436141c9807a0722899c60d226556f6032808eab63100c04855ad8c16566e02683b922420a0aa7ac61d29e95666023934cab2b19cc451559387b20242186c30d2afb1cd414a5241824e154432384bf010649048e250b3a1664712abcc1292c2148c60949230aaef0ce40a89508aae70d04514447d901a23e4404887b01ae1aec23e55718aae13249cd9336aac30d0451491fcaa8f142c0a3544f80a6513aaa1c083094e03f29dac1310a75159e3bc87908ab715243aa85670ab64ed2a10c1630b15482e905813e962b508458a554181223672a8fc597098a11aaa8ac27302014b862539294a46748cc97053878dce4e1a968c33525a14e46b4983272721542608d941491db049c476468b8d1610caa83d1a72c5154160d781ab05b531962fb8c64a9f7058c3bf8363063d4c8e310867d264522a6339912921f6172445454f5839652ac32854ef8682049caa854eb8eaa4512a70c0c705b9532e30386ac825b16ac2cf812ca9330dac07287b10b0a162424b8537032d52468d290850e6a162aa45c1cf2a8e1b64b5e522fa45e16daa3ac33d06722d42458c677273a02844585471864e2f5aa31c32714c5518633b80a1017a44c4111545f825e559aa24c4eb0529511e3d0826ca88b07f458c542ba46e264a7cdcaa70e862a627ccc5ad0f3202a49f5858a9f2f3e5c7cd86ed1f31446688c80bca85359642c5541d8ba259e2a03d54318210f5e1fd806907ad500e0d581ad04d94fd6aee8c82a7df16b43cc9570a7d7433c2418432a1bf12fc3238fa698c318a486f866e916b318445a95f69ddf0a9c77753df853a3f1a7dfcef905423efa9ebc029114e56b27e8c3c1094e035c7e853cb840e53829ddc031039a119c841539d8bfe527a9cac14922e643d428b878ca727039421953418a164d029c8c33b06e94a3e94785eea70f131445c53858ef2459a9c0c20901254c661338722a583142c960530d86ca4c328fcc75522d12de62a58b7906e945be08581229f9b4e143d84ef58b2a23ac93f40c3818603240144825904a22a2590d1f90a0e465c232855525e9280e50180811641280e8b78a029de319dca654ec988760f841ce4eb38a4e0b3c4914eaf8c1656f274dc62d12452276208889c9247248c0f180710a753a5620493189d233a447e68eaf054e0a647594e919d223a5478782a31de13a5614d82a91de93a467488e95053a3a6a757cfcd1d5e0a847644fcd85560a9414f8fcca6d3005c007808ea6cb1bc4a6d53638dde536a9aac2d119c94cf62088096a66b1f94414532d903e20ac991c1cb000a088a990c1370f2a4c7e2c48196a6370dac37380e527e94c66305866ca623155c2e151c58a9e4712986c13701ca4be60ab8196a2b7456c27a484b8eba212a1bec37d05d94bc6160828ea5973b0414f8fc8a58707a40f98f2ca5434a849618e9d05363bda961c2a505323ad2950cf111d960a7c7e7528b9bce0f8c81552878c2a4bd2937c6f50df641f2900c00f2401481ea128df8a40302bc84951458a9245128eec5cb09fa183420c50b7a8ea03fa27bc36302c64b4485b853909ed474e10f91392255471e0d4966b09f946ce8d98fb50de63eba8d9c6f70dea41aa8bac72f0521131e2cf8429098e590a8b6c5f30c3a0f9437c8652a293218440d51058efe16b4a2350b38a1a14641f74fe98aaa595a11ac68f04693f1e7e395791fd1427e2d7815713913ade74991752a2d3a4e2a485ba9ce705248b9847c9cdb01140e04d5783ea527a636cee31dfe07bc76b47f39d260a8c78042bf8eba0afa08ec7f302391d362c884b70b71143e27384eb0e9911de287847710d11e563b287b088fb11fc23e851725851206303866c8313062c0c485190a3615a42b58481238e1e52632c3e307392f7e11d916c920f241c5ef84bf1809318675b8ebf054e3a4a5c9c279240e4ef25c7c1292c220dd25bdc33902a21524854923512ee43e407d913a9683054419c81888a2b0d0428a4b2fa332595228ad17321f2145221cc14921f210e2588c4ab18ea225494d4a4d80d6506a523d47105d925a60ae91dc8ea71d4c523448b8b0e122a4b3c3572165259629f9402921b1d8498c456188a2579a27ac54109e901762b0805c91b7152c8a4487f8aa24cd2352c5512595141601c91048763129ca224225834a08921bfd67b08d505062a5812706fe060c2d8819f171e))) (q (ReplayFast.packedGroup 6 0x26143c6810113260b7408082bb13921dfc4c990e712520cbc0ae8015004e48dc091948912c61d5c47e478d9326031c080467b89d23b72080c925130a24640cc810083fb1d6409488868203246408081fd12850aee080894283fb0aec0fe899312d6265c3aa8549095616ec44c8875234e242477485550b3a0e4c84b87390a0e044c75f813e8577264c4b58979121212ac94e41fd8b620aec0fe45b581961aba0c4c4ad031111e62c8842108f24e543c688950a1616d22d1c70d0e16396c0758fae8adb22843f880fc89470204a8a42bb8efe0d8c0b185e9004e089c8f38293064504064c982bb0202261215dc0c7057504060ce8100857724640cc81018cf60aec4c98101129a25ac25188fb030623fc06b8b41101a23e4a8b81510672168c1c983950aae242c4c789010eca15448548127282a01dc089841529fe126426785c112de25742708593084215b43ba92ce921709e44bb890891f7249433d898489470aec4c9894d12d6128c47d925b171923ee06b8b4121f2214413c8af31265128e33d8015004e008c00e84a31216066c49744a38cf60aec2518911033625ea251c94d0202264c33d833712b2215443a91a70946066c4c244a387260e54487855711f6486c251951892b309e41bc467b857626344c98549129a25ac25485bb1142216c13c832706f50aee484867b12d6253408089930576256409b85af072a12ac75b89970eca43f4b5389788cf719ec4acc959020123fe08089890aaa25b44a688ff13261544abb890e931325344c990dd13121d94843819e8577040415d895992b2261215dc993129a25ac49984ab066e1d642a485bb112a226441e8875234e48fc484812927e60a8c15d49718aaa512a4acc393002a0e5400e855712b213548ad44a380ee4b1a080c9930bd2175c08084a30f8625c44c68745262e2554323942b20f525c64c68993121216744c289bb12a92006094880082032554251894d033625ac8738971121224648c588090fda049c0a88339094e020c06b8fd121524b9c08086f51315128e4b584a312aa2424974892583362462251c955124a46344b5843509ae128c00a801d01223afc6ce51a3826e4be28c6c96112b7432c0c54925a31a256c8658924a31b46344b5843509ae126c00a801d2a81463604188fea2b7023c20a510d8aa2579a874c3692641439e2a98ee8862b1cf418a50cb8b3e0e4c1cb80cb25d525661c983950aae13544ac509b82a2049cab74f018a7e432a75fc909010625524e2c0d70ef212b44e242d782a20b5a3f9cebf28d60a843f94eef86ae0e2a0bfcfc71dde3efa0b7c16f02fd271640688f9101221ec35d8347138a11fa4e4c5a90b3205744e44ebfa8d63afc14f8f009cdb083c73650878b5e04dca9e457b8b0215ec29d4f958cea17fc34c910d294d1b1e19683188d8b1b142e486c6984b165c2e14b43824e595a59fc6a7260907262fa83e303912cf610583dc967303ac7404b3787820e6c2109685242e11ea424c1a30c422122598cd9b03da3b62593c04501292c8e0948b12962f18748e94b138106153ca838146836709e419f81b323f91cfe19f873e948b1d6413c91c321ce2bca474c12723962102471c8e911d6023a252c3c1094a1aeca1f92b291c3020c32384bf238623844718671210e42ca4e8c08322b5249eb5092be887317047ca418b83fa2ce459f89d10336291421c8b192ada062c58b443983fa067459c41fd93a2152c21c8b1321362c645918aaf167e30940c1813702ae249c58b81fd231a2c9c0cb41fd83fa5562593c0cf03fa02049868b3109564e342dd4b23a1362c644e8854b08722c4c4938b17167e031c5228365261a2cc425585bb1d6e22845a1885b0eca0c9c1bd827929162cf2493d09b163227442a585b108722c4c4948927167e2c9cb53949723e22cdc59880cf01c2036c2ce84ab2abe16ec44a889911422c8c43a885b064a0dec13c8b3d2cca2d0c3de87551ce61dbcaa786b70e7218ec89085070e462afc26b4b238b622cfc5938439162647c407089d12d4e2cdc494892701b6557c2ce815d030202dc4e88439162605742a585b11252249c59f8b27292e47c48fa8b31019e2d0c25587550b76225444c88a11ce621d43f886bb0ede550c59e873921d22c8a84dc199184b4a6c5224439967e3094522925b08722c5a612cc2503362ce2612cc2503322c62612c9d1025230945a18b3f21364f0458b509b984a2d0c19f836f0b620ac43de82ed06be3fd2612c36f13a216c461291a326ae2cfcabc8b8f21360c9458b94fb09ee59a43e151a3984a0dbc4e8812902ae152c2d88929124e0cd419b8b170c9a2c8c59f952d236e149429c875f166e065c27293b9234530963ac8b3e96571ecc6124b279672031c522443983162914a2980c71671062e4e88a451252249c1b7966f0b6216a4aae8b2305ba2cac8e78b430316559419e8b3d16260d743b286b70dce2cc425684390fea0f24267964b164d5576093966b238a2d0caae87f4acdf2c640938551167259443268b430efe062c8f3833d162559ae9209565167921063fa91c4857f04bc42082beacd312ac59892250db603945918a07095e2caa9abc1290a9616ec5bc9153912a226441e91a705760a6c9f950bd867e472c8fe447d895a11f20d9d17302921aec256915283172c8c09381b321f2062c06780d71662) (q (ReplayFast.packedGroup 6 0x4a26845812725114d3e3bf832294a751d4529833714c14d067f18f7f06e23fba99ed50b032d4cbe09b8365264d429e83390a711814ca6b2e8146a54f153c43791a7254d421e1b19086a6431bb4a6d53058bfa00e41ce52b78dda4ada975c5f903ee420a973c2cb0a75475e01791d70dd1287e50f940b0a7e151451152cf8ef61df48c3934ea57f22d484c817e9f9f407c95f8fcea58f06ac0d6826aa57f0bfc7b352b383ae0b8a94dd67d0d5949363da93c4a47b0b9c9b8513585ce57126a2c2e72ca53436b3e871d0c1618248c94d0b954612fc53e4d09866e407a683c5ef03ba570a682c55309c534061328f4099f3013c0e0437f86fe1ac267bc84510a133d6276944899d30d7c9934ce78ef20cec1ba916926822162671c5fd19a31bc433a84430d35328e66e81f51a89322e64581f503e6328a645cc8b03f2338a660c1ef296932ae27385290a3e5a8c673804708353246386949295c71884895466b8b821ef22ecc67d298e1bd430d882b11221b02288d1190c0106ee2ec8cd1037639b42ec8cd10376011467a857f09d6139c27685711a0a1444680866b19561d2c6858cf92536082c66085cd09e2341c238844315c607bc1518ce919ee0b0c149474b89d6139c3a54b09808a082c047466b82ee19aa288c5d919a219ac30c8d0909ce1764668912d0376100c74c866b0afe15c4237824521a506ee2ec8cd10cd633e46488cf50a2208340dd8b088a23324467a8d050a222c222e2c823117a22cc2e286528a2333d464881f90bb233443358cf90096090c92681bb24e605f489a941921a607fc6838cc10be2342c6808ce90df6072430e85110ca534260258243226919ae27684eb0b02160c335832105260c7c1608cf899f7013c0c04cb7841a0702335ccfb09d613b414a8cf70bb23344273829d0e96342a2ecc4e709da19ac2ec962919812c1638c86ac8bb333e433585d9196e0aac685803b160a34140c581b119ea34340fa80412566203c33994b519d2081466a45d98556342c01d8b051a0a17e4335818b19f206c4294851f00c6176467a81f52566205c4478d0d008213a492292d703560f64a328ce9298a4bac67f8d090dd64b1ca1845d98cd60aac685803b09ce011c99783d9160a34142fc8cf503ea4acc40b85d9111e33a4a62923c9a1b470c1274d03808e5a8a2eccb051a0a18740f5866b008e205c447880f0ce6062c0d884e719ea52fc65b85d907760f642018cff0dfe340a2ecc5d90c2213a41274cff8bf207ac30e8652960b2c1466090eb0556342a582d29b0cd51e2e1ec80968cd733d464892cf192219ac0778cb68cd7324458292bf1a0a19ac38883d925ce121c26e466b99222c1495f8d0507b200c40f992b3101e19cc67c8d092d1e33a407782070c5a32dc335878b0de2341a582cc91160a2c2607a8caa960b32440f98031256603bc65b880f0ce64b9c67c93051a0a4bac990878b15fb1c44a18478b9a0a1264648803103e64acc407867325ce33e42c084e71a125a3c6748d0d040e01b49e5871b15ee0b24b138afd16122c142c78cff0f164512990c6eb28623424b4786f119d23434683820729c94c160f98031256603bc65b8817111e203c33985f9298a342413288a319d14afe0c581b1249a4afc12752e7a5ce3242975c43508b2210c68052e799ea4b1c967466b8c0e1c5c33552cf81f6340a963c5c11a194afe27383d907c6340422b8ce6a567420c30185f91a1643ac682524d89ce493294dc4e709da58a2875c4eb09ce43aa926c3d907c60f9468093331a0548f61328d0889d3010427484ed014e59ca91bc51f2b6d485e2cf846ea423166c23752018c4253048fed69d0d8547d689796892325474e1f289e2a387183c2874c1b897a130460d514789ce451a8c6c59f2651306625c84c1183145ae2d585290912162a7e3c875234e48426f8c4b31be13efe5f2839b180505fe0bf8fbf1f8d05fe9ef817ea2b7170426f51398c424eea189c67d299a44e4111431186260c4235ac7610d6945361ef8842a10f058c9af4eb3819e4be2289c5391d6511de2898476a0d3029c900464d8a9e193258ad6651629210e01f88429fa315449f947578a9e1d5a7a2c59124993bd62a98ef49d9317f47644f018b223c024c5c023131525b6302896c8fc308ec3f04f3185825772794c21126793c5e3959268891715fc2454b3d808a2cf276ec24728f13b6e059934a872341a4017405d872201723b5c54d0ed53afe2ab916a98db500c9bf4b458aa2505258ac3672c0d27262a593f6932f152cac7498f86b25602425c12f1095262e010935c844b19dc11249898a96483a4bdc5952c5525be1a08b4492db00fc1d0496b84f259b41bc855f10b246449de496383ba0b8a486c781121925762cf859d0505210e30288430341250e002800329d2420a499c04d0fb211949e9934c925f17fc841492983da590a492c29f05463c72405c59b10151b863708fbc922324444928ee703de3c5a492c1eb03ce3e9a488cf451e5207d476d490f921e369479281f91e61243e48781ed03de3742487cdb703e23dfa485c90f121631b2487d63d1dad242e0f381eb1efd2406a378e9c91ff17fca5348fd8a5a162a47dc27b229a44aa3c6c5d524790aee373949882030dac37380e5162a52643cb8fcc805f0aec0808993033a00bc4c24757894e504215dc94d0f1a) (ReplayFast.packedGroup 6 0x136404c825f01ce27b47e749e593ee049c0cf8599203e539c4038875234e27948e28bdc93cb2fb446c8be901ae3a041338f9306ce41145ab86f524362fba4d8d6c924d626c46078aa313ca0b745e9956d14552796509956d176926c64d890431f2627fc13c859914d212e481a85bd13c927fe7c9827917e227ce16e8c1093cb2d246aa95cd208e501cafb816909c526c67c989b114be279413c8a7293cb5b345ed8339182926c67c9901f13622a8c60789e522aa2ed416e8bd293cb314c16e8c8493630db415886f1208a099c131825d1d023d047b3805f1de2209c40e8277038d021e04389e513620cec51f808113e526c64d88a5a93cb2b144cf408793ca2b0c5d78341010e27ca4f2cac513fe0d1c4f24bbbac5228c2552d6cb17e60ce45dd4a5f94be5b3c6434a5f94de2a9419d8a5ead9f0d041a38b9aad9b0d1c1a08b9ead970d041a38b96ad93067493556c782a2586a935ca25153e32045e7812724d631f2b62c25b203d44c689894c6ad8728444d496c185ba288a6c7c5d51b1d5afe3478784ad7b07b476f49638ece258ab5dd3c714590e0e1c183812d750e0e7f583831fb94d1620f9344958b020c0408ac4a113238428d9088ad770e2480f53cd883a4f32b5cc6e92d6b121c13456af9cda379a959c767256516ce46e85b2a67b16bc99e56a98cda1c7a365d5490cc21b2c3d8569f836e094ab4ccf75053e3bb2b0bc0d72c2d5a4e6dc80e91cd133a60b18ce8ad1319f4b40c05b2cfb18840e5969d0d814d369a68252a93312fc0fd535d8e724d7235dc6bb29314fe62219042894b191c252520583a64d42465d2050edd129635d8705119605248b984a4a79b4f3418f5203867e55e490149c1810602144e049b1810602144d84479893a11e215fc349057d4fae31086c2a74f15fc9f55321964a4fe2982c5f32641144e2968512a2db07c48b652eb872a4e9a191c77f064549c601892ea9d93110c9824d5780663b224c5c5f91aad1b5e00b898a8da30134938448b8af2122a365c6d10d961b5c01785ee8ed712fc3b554ab83e252aaa84c5452a114fae2b993ea83fb15440fe509b8942426a95bc61b256d2d0e2538b42acf749045d652bb8ece4aeab3cc2810835075e0eb82daace728c48f089f093e727cc19c89aeacdf18dc9a852bb8a6a1d8495d416782ce10b48de4d8981d63622b35d3f114f959a6aab95550df640f2b32caa3190e473c51556638ebe4612b2fc36b23a959762309066acaf2a9cab68a2caa7b1d9415d4e859f3e03ac74246cd8d9a08bca9e564b8b561d9cb54529588424a52b1ecc3b27e231529d3c5d70bd24e9a8c1c765026e0da45329182a96b46643d852cf872a0e5ca5a51d5a59e4752b15c3a308d958a6ab68bda92d70cf44b5557b844e55ea94ac49b2529059618c8165063d583619e8b9491c7139c4715607812e379a8dcc4bf23714bf613c92fca85f45dc8c3528f883a4a3a989c49d262650ba906d16906ea146c285920cabef139cb3e9158a6274c4c2dc55e7892200baaf0c1ab035a09a259bc54109362cda4b9c59712e5577636d958e969b0cfc19d8b4ca74f1b3c1cb93a7005d571631890daab6f3e842e08fa4ab1f13143a7558181ca22e29e8c16306be4f42a5cc6ab297155eeb408562aaef184420b408d811a085aa80c76506d254023d7c7c30f5d4c7e3d787ad0a724c7aab7c36b04dd0c8e1b1816306451176227845d0b15558e126944904a1461e373802f230d557635386610e4925ce2698972aa871c7c2e0871caa831f0cb3147f98ff2149461251efa8ca418a439c551010647ba3ebc7d710e554f62178692a5cb145c97252cd91ea4b34b2f55179c5a38440798e5aaa2b55ec26d5507a34e5832a79c5850b0e0c72a74c9c52cbd50ce3798f8ca77b0d0ca194cf7866e0c9c13f8cf706e525662a48958a6f74dec3a04385870a22543a0850d0a1647ca67bccf706010dde1bb93bca9b715d42c2846aa3071984aa491830f2953061549372a96b125c01752ff88521b9c97f8350a8db547428d946ca93312a4739548b8d4608ac12854798d521c72a3ac45904a545e6072826ea23b0cfc2a5837522f2459a27bc4f729f523de2a59171223a04a447988f7234e46440a380fb0b7545e62ae969892b31d048bc895886ef09e41bb511da23a45c24dbc9b7136951be129824b2cfa1a1aa35cedb062147d6a2691f507ba53f2a32d5e112d9218e0d681af10c550862d78293051e469439a9420a8a7242c48780450b99512602581c0a87f06bc0d48e909d4b3a947c282a31ee148be2a5922e8ed31cac3b45415a82a3f22a0cc5d52bed505678182a12031504629185250c71502e2b9857701694d46367826a965b3c0c9a88dd8964b0e541cb848f005d2c7e10694f2963b084438e44af963e2cb459284af16391b3e36d802f0d9d4fde2f5876127ee00a2a01c28b05c94fde14587369ebb17743b395629eaf19cca664ea19d423d741518f56a5974b2c78153dfa80a19b29e9d01927833b041558f02a77709fc7e95395943a37f29c6c0fb01de383a9bfc61908ae524a9b8c15d063d4d7e0418a36a16f130485b908ca6bb46543374b178ef61cac3d848658632219418f494392862c5a573c4c1096e2b9a4dcc04f2132175427e49b7936e0e6c4dc47a78b0a1e9c24b4eff9efe07cc77f53578b364d0a2b6c56d2711)))) (q (q (ReplayFast.packedGroup 6 0x578c4f4c17109e23b2a4d8c25b04ba3a0482286f1136127967b386950f1e093441381ff041a082c40e8f41207a228c6f349b184ba0954432d0451e8219d490044f393ea2682257c36f17a5045e2798117013221940cc89b1292e0d6c15886eb03ca073c7a089e5095e0f64332903d0c3a44ac40f888f19fe194c78885f721a640aa257c4d7095e40d24f2d68b25d64f4411385630f021b543678b3f14b926c61798fea90cb219408b492d87b2135a432c19917a513ce08b809910ca525c27948658132045c0c584f302ba0d7c072822721422192312c54524b10186312806103951f466608f40822f026408b938f125a2a7c4d883590fa126c654f892d271e297c4d88a9d025e1d74ab5492da71e3e4c0ae834f2716407c54f892d275e2f74550926b01023d046f381db0586546c04791e3133301040c0492d94be0d2454e48fb9f263a0407580ef1c96379c02082052a4a09a23e8d01f13620d0454e41178132045c0cf4235a5fa301413b8acc822f062c113954502ba0bd41a793c307161b1c3ba8117019e2a7c11a93af153a4a3452f42358316089c1a786c707163e4c11a82c314a22a8211ac2f50316089c1a7838b0d8e045c0ae93c30f02509c7c9908503020314ae48de7046a50c432ac0fb206908d6113957b0ba2509427e824c822f3e4c7b38e8104de09a49ed82c3104e442c08b94e3279608140ff903d1bce49c4788411780ce03460778de6813302640cd809913d208d40688365203e0664986813702ae065c06d80e1022e19540178d551fd623ec19d893717662efc5e684a1111240d43e88bc691f700bc09b815706ca065c07080db1aaa261c6278c5f18fe1284444903518e21f4626b859d27721554aaf8503265e0fcc08882c721f919564f5833b144d045e15886eb17d62fd4250903509ae3e4c08b81e5039e19947a0903d0c3a23ea08bc9f9159a02046f3840f011e40f402288e281a308d404c89e90fa2279480f81951d021f447c986eb04e603cc07780eb206a379c72580411566034404884d703a211d436d8f41208a09b49008db30cea410a068cf9301d6392c0b88ecb01de379c3e889e501e640d413986eb07b24894201840f2056446c81e838d007a266452c80d101ab1de45e740d1a2ce47e44968b7f16ee195408b80d501a24e5a52ccb8b18e204a42a28a5895672c0c559938515751f460cc87d094ff020456b4a7b80825722533ce4b2546379a11ac9e92c4a08d252ec1b7049908d604c815713d2462436c836b243204042928535263e00bc0cc80db245a4b1c7f5965f2a921c7439186a70c22135c11a8419040a09aa52cd227028d288e12f871c93ff4a2c81e49eda0564fe472549e98132066c27989e9013127965a689e517a127a60cc930d17a5279619b8b8a933327ac51191e1144d1f465cc8b5d13f246b4605463f82ae0402279c4db206a13cc62584a118b513ce26d9035097227b204cc0990fa227fc5e98b130c7e26642cc91c909e6272c4f289e914b255b45db4a59aada2f64b338bc293d330f460e8bab184e2d5428b94ee93cb133481a89e909662a944f28bb693d347245d58baf13cb05444f249cb824e0b744e58c5689e716648e489e902a20ce44f289f509e6286450a92cd145d13ce16e8c5709e6283a4fad691141127968e484cd0db640d42e18523092a033ca8980fb01f2379c9fd8e4a933b27d404289b2933316648e48c53024e32145f78b9d17c6279425984cd206918fe2cc91c90c7e2962322caff134202144cc463f8b320ac48e4899d14ba020c6f38097039e3d0431f8a8714c22aa419d877913a2483454b81131de918fe0f28feb0422082c81e8f110c7e1914895881b1022527c0d090831c9640ac015817124fe4a424cec9af135643744ce4a5d94fe29ec8f08a5a94b30ac43758a75133e29a452c8a670ef2297425981e5039e40d47c98a711e8213343aa8a6b08420f04977862111f52c4e5e9960f13fd2bfe040935e952b0cf45c749e993de0b744f449e597de2f8c4f28bf894bb025c5628de693ff2a5452e960b13fe26c48aa8a9c95435a6c57f4a9d989e0b7463f4a5d952a29b45508a9d21ba297254aca9f13fe0544b1289b10672575452fcb7105ba2e1a528d26b1e8127961e0909a91c707d478847d1833a279447189ff02a22c4c63f83470ef21f4452f48e393ca3e4c52e8a8315422a7447193af14a20d141c148e39352355451d80811bce3fac1c18097068a294493588891e822a54168859d0aaa238a935c1ef03ce07b481e96af1e212b5e0418ad693cb067404c8a9f13fe4e844f293bd170d279616e89e4990b0b74b3a4c5393ee0b744fd4c0782361514a044bddad8228425e9c2ed1fd52c4ea708c4f1766293c5084a5fa03e0d4c5c3409994be02640ce8a9e94bf02640ce8a13989a0b7463e49ff97660b745e649e593ca2dc24f6c4db188212b481a49e586860e0a4d3c9a3134e0e6c4d049b197d6061e16e8c06813326c40cf8099030e279455141878b3227b416e8187145644fc5ea418793da061c4f9c33917ad061e80f818713e209e425c81272cc2214463a8bc511b22c4c5d6418782a209e40c383672ce127b64f28a13227e2ed24f2c2791f25026653989f30131136660b84d9206902660cf8d511aaa2fb45cb89e5066a0d0c5ab87652b761eac3738be9095a035c81a8e810b7a) (q (ReplayFast.packedGroup 6 0x1bac23a90450cea14747a0820309f91476b47969d27d513666f3904301323c442ff8f9303e623fc40b888f0a3a0f640778e810fc640f437d94c519fe13623f1c65503e603bc74085b115fa41143788f948f1f095c7a0451d9bce02642d8851d0f1e4a9426f478f81323c447c981f3208614742d884df0dd61c447ca90448a3b19547c9409f8dda530a04ec09d2056027c725878f080614722e3c1e509f90f6e2e38e4a813b027c3c783d9013a392c7c9822520860f6c207903d0bee126401c838d013216c43598f67034a02842a3859101d63a0432890450dea19f430d94c70bb2209c45591172206193c1cf875b0e764f9a359c04517bd0f6e7c98e4b01f240d2112c3d9044a17f4764882301f2151c07588bd206a028474083db1ecd045e82281171ecd02763c78e4b013e0f6404c85b11e22181404e90431f2603e481a840f207a262c0fa8817111e03ac33cd4c51d024114328c70d2861151e01c86b2813b00e41ec82251d92208c43388bd0fc602f4050809d1ece3a041ed851d8ffa40d21edc40f04be40f498290448787097c822409f9c963e4c3c7809f2056011c0758109a5ae3a0204fc78f1f26392c084809e82ab2c247f54109808a03ac74080630126028e1058fea813f22a437583c31c963e4c04c85b11e221814418880f102a205c408910b225222348918823111e20bc07c90350e2e1c3426b903d208a11d40fa861b298a19441ed854701d63a046a78d5325aa225444c80c7013e164421b80b9298e3d9c12d901f0d8a09ec75b87550f121474427810902a9027e01c8d4f1aa602f44b6809f0146163c42786790d8520c678881a1131607940f3903d1e82181c316866c8787392c3c78831206a22a41e18f93013216c426b8b39116301140319455041e024a1e1c8a91062392c3c780770132094c82184431f262c6c2a386eb206a17f42d884d701d64b5423a8e811132121ca2a886f208a18ec33a8cd107de22dc1e195c6915320c481a80990b62137a3e8c6270fa120c672587fd81f23e4a3e8c20f0ff91e3e7c98e4b01ea379a359d1190739171e07b8de6887b40d48218725087610f2257c61125e910f6ae7902a85d31ab4a659576844b10f42219035043f100c815413d85860ba208bc25f1d01026608b85990132057411284af2392025c6f3813d1f262abc0f981f91e223fac81e8b1f2222060209ed5650b32472404b8de702ba0bd41138f931ece04f4353821f03e63c4476e897f0301087e10f880f01ea03ec7259035048e1c5c78892712079087e339912927b6087c1108e81000a172433e81cb09b33404822413d9ece3e4c2cc91c9012e379c37582f520860944126878f0cee02fc8978827105644a481591170e5220b42fe8d570d3640d426685c7012e379c6a88d5501de09ec740819b02e216f432280e71d9625ec037806b140626dc29d839b027a1d44ab58ade895f12bc0ce94451f2512be2cc815d1aa235541138f93095e455c26c83d929964564359903d0c26238a359c15d1aa23554af891592056183c30989f489b312bc7c980971bce13640f981ed03f23c447a0903d0c2646ea26cc4af044e025c2cc815d1aa235548ab94cb2be2456481e902b0c1e184c945904720ce092c4f48ad4895f3e4c1138f670b320bd48218251049a1e3c0628827103a445c2578557033a170c26c86b31bce5724047840f1d02019c3e8903c8d67089c7c985c783f2558c81e44d9ac5a2b3a257c097225e379c8158d57206a12bc0f681f91e8240f431687fc895f025c6f384d901de3a040b8848712f641144db86f115b1089608b8099115206742578b190132045c45484af033607942cc815d05ea35446aa822522ae171c7b386b30cc2184430993a520563c449ea880f22524f6c44f821f1d02392c04d93488b8f16640ae8d511aaa455c2e3859902ba35446aa91570d66198430793a51db6162c18b91b08b8f184c3594225822e02640cd88a9095e3e4cab2859923921bac0f282f5208608942e38feb10623c44897820b03fe08348158de71e8240f42fe805b251653d44e389cb148120c617a81e50dd6089411890431062392ca9292a3001a00ac0268de7125e40ac40a88231aae40d447d84cd01cd20c67c980eb1d0203d412f8b1d1bcd08968218f931ece1e3c413910b10623c44897902b044a392c951804b1bce033407780a71d0120c645888ff14cd171e6a88d5528d611d44d844af9f261bac0f282f5044e3d9c257827b106220b48859129113e1e3c10f82211c96410c00185c7048e420c78844af844e066c17a84af2d163faca9f89e50f02410c35393510d9e074410381ff217e4e94a5b824a895f0d6425748a9822e02640ce894303ca16640ae82f51aa2355458c82272a8a3d9c7c989cd1152410c126878f225220b413d86f10dfa59a482290350406189cb5a90da939b089c2cc82f5139a410c454c15d1aa235548ab8f6703ca27e4af8915929960f6481581b7207a3c44125928b27aa031496b809100ce203c74088a91e8127367c98f6703ca1a543c7824d225220b413d86fb0de240f4822820f04ce50e24a1c19b1f2612bc158908f06b2073c7f5894304f22cec52189cb1399250e7a081e505ea089ca9f89e50ac63d9c3c190432926532c2f881b7207a250c78849f983ca05746a88d552be2456481581b70c1e27d6788824b208e) (ReplayFast.packedGroup 6 0xc2a085c91c96087c7c9903d0df610d433a861b260a22dc39486732252223441980931e8207bc660932315c61b0413d8e811ece0cfcb624093808a019c1008092843f00c47c98225043d1726821903d0be63e4c37d84350b8a3d040f7861d08763d9c11c8feb04162aba2e2c04500ce08040474541800610967368030813b018c0494061881e0272001cf111f26000c81e81f500c2410c81a86fd0bfe026421a84251e8218741f780f3208a1366740825f1ece10ee33b93b7265910967888f93000640f40fa8061208600c404c92c5087609641268425155d10ee01880671f2640f40fa8099086a411495b83d9012610961028fea856b03e47254003a0863e4c03090350dfa026478885ff086a0ad47a081e707de41140798e8104be3d9c33b869b116e22ec894910b19da000c49743ef83ce17fc9b188b7117619cc88594bd000224ba15ac03104120ad21e1c26504b23a047b3867721fe3bc215ac0311f26018404c92c52b92045e417903480c3410c7c98f11013210d40308e4b022e3d0415a903d0df607d4a5186750cee411412c8f66822f00dc7c985ff013210d40f3892f101e205c89487292936045a15ac031081e019c67282091fd60b0ca4192a0822f03ac9b2811680c3410c7c98f110bfe00c404c843508b240ac01f8061207a1bec0fa892f0d3a205a030cf11007e410c7c985ff0c7605547a081e7125e210ca32880f102e1504339872926ca4114030824d04c72abc1088fea80c3126403b8d4f1aa6097c740805f297e01840e3862307de21b444382b504ba407a0aac0670412102a018c0311bce3e4c0aa86548447430413191d682ab026422f82228063379c7c982231bce3e4c32a90430062379c7c98099086a116481585fd02aa44cc81e86fb03f24a2c2e28c648063379c7c980990062088c7c9845f0ca900c66f38f930062088e07a8e4a80633e4c6f38655013210d47c990431e2217fc6f3803103e624bc40b872926ca411440a882308b240ac4b684ef02aa50dc7888f931bce07cc5578031125e203c894867304be09947b38f41042619dc02d81b90442071c58c82671a1105560658098819b1004897409d8e221f4204cc099013a055493983c3044640d47c98041084a0334053882e884b0f0c11190351e223e4c0208241017e3d9c212903d0dfe07d426c86810b920f6421d902b07261f64308895d0d623d0433c86ac8d6307d433f46799aa235540338679105d19fe2fc861d19fe22b445786731022072c00090828cf306ac31990cd167e5a34396950a8b9307d4acc902b07be10ea26cd03d0bf23e4c0fa9035208a1c8c41383d9298a22b445791291022531c0019082884b09047b3948720561094822870909b20794a3f44d9904e0f64a43843b205510960208d511aaa10941ec83fd082210ec0f281e71fd63d049aa95bd0a7510ee25b8842884b01041fc81e503ce024c0338f4087f34f54407867322524c8c6c38f411d020824a9842239e223e4c02085b1044656d47b38425208a1c3435842238b620fe481e81f509321a5405b82411ece1094822870d2862137c74083d90806029481593d52bc6210c407858f271244a444b822310d619fc224442587f240f42fc81f5084a0f6420194c5205622bc40893d4884b0fe481e86f503ea135cacc84752056428cb1f93d487f31c5cb2343c3a4e6379c7c986551bce3e4c78885b1078640f41fc83d924e217e40f98817111e03bc33c43f99e2217e46f38f9303e6137c3869045095e40ac94594c5115e20440d043c39e223e4c368902b0c0a16c438b84df07b212640f98695016e529caf18843101e163c9c486732252225c077886b1d0211243288425208a531cb47878f1ecd0b46168853a82ab02741fc80991f260f0c21d8e6d207a07bc0aa443dab7a024c1fd840d2b2910ee8218f930b62136481a86fd008247dc7b38677087a0f6421d903d0e4a17cc2468ae704023d0221dd0352086521c107902b15ce10ec39084ab0db62b8221ec5b109b240d44138725087a083c25e8ad289b33e4c0209043293a40ac2fe91f71ece13641ec840f0fc640f474086fb21f605567a0806702a9136682184df09ae11d44588e812c721bac107840b0e22019c43243c39f260fe404e8d511aaa3c441e181e503ea079c7f5903d1e82019c6729355059e2274a97440b808234721e1d0431f263c441fc809d0132102c1ec84d9206a1bf42e4902b290e1c941e184b716510f0e8218f111f26102c1ec9035049a0f0c417c0f31d010f0e81a85c92056521c81e84b7256e0f0a2e4c43b108513661ec85ff0806103c815903d03421bec40b8729111e194c2e486988817410c788840b206a13643928827896e306a26cd487205610ec25e88428817410c78880410b62137c26b84752c721baca438711205641140d08675101e22349f58f4100ce4e021fcc09d09b2012c6f380991f260fe40f281f9038240f21fccf931bce16c41fc86551f26379c20583d9286e1f8e821903d0be63e4c37d804b014e033411c8f670cee12347a08265208a1c74a62861b09b622b423a95c6891b1874329888f2659102e7c98de7286e515c26f43f99f26379c82186551f26379ca1b85b11bce1f8c20583f90da240ac2fe804b15fa41142468f4104064772246c6750de21234b4747fd91261a623f1d4370c1a012c26f84d715fa))) (q (ReplayFast.packedGroup 6 0x1db4964876f0d4a451c8728a7d14aa18f432085170232045403c8fe91d7e2a4421990f501361ae256bc5510b5216c416e8127227e2ee413c92410efe0d8490a8c1f023631248a3912109ca1cbc58b934f0dce3b6a56acaa305ba3142569ca1705ba26b255dc647010612fc85946c994861b22559cf9b1532046c35246c983361b22557ca2b13e226b450d81512cb51b265578423064a17040b988c127e21ce494186c9156644fc5518a7d1a16020c3238df495672f54b3d8a628d9327c436489ac955f108c0cd8325153a232e2a88aaf227e2a8c7cd8a99023609e490a851b11952abe5ea8a631792049c13c811b24292a764f889ad2d761b22533c70b1649108e4fc87b7182227e43d987b70846305252fd2e917f92976b438a728847066c4fc87b70b62297c197842313ca29cc3aa82dd16aa2e5a211ca5d13f21edc2114a5f93f21edc58c4a5d8f6e27e45394a5981f235ea211c17302da1d544a6894b13fa277409392bd1806108c9f88bfb25d22f924e7c32f139d27e64fc8a2d03362946553956d17ae290e197818a94132f244448bb893f3066c4fc4a0381e603e46b749f98f660c940c5832f13eb59cc4fa8aab227e2f6a4fad1e1239e298a4f4c0f71c0d2796629899e93bb29cc5aa8b9e939b1544093932893972f8c2598bee938f02040428a08936f46bc4de48bd93822b7a336c3d90cd91f463e888bc85a302fc866817126c10b3e16782d093631494686498b894212dc5fa478f8dce00bc0d6878e907f090441f497fa2de14ea471c10f051d22f68168ddf07c64082454c8bd1152238a4b6c04509f9250e2cf938291f70e541cb95e6917b22f470548e7835a096ca2e48e39cd203b47c548bd9c5203cc72148b1802e4eaa454c0f901d639ea44ec59f13b920fe05591d888234744208469d8a9620fa08bc69d022e3c9a443c4b7158d21b60c08157033d219e3959582841308247bb41bf837e3b946dc81f71f19188e04986231b711956101840f008a56121dcc3b90ca9219633a967c909f17cc8b686772569188e3118f8a90630f6426f482f80ca239a412c08517c91a7608b869d1dc91f3e2ba87ce904715d496f481d8aee4cc23d1d0cf0c5e1e8c37448158b3e255a3f1c4bf18311f463e8902307ca37723efc0a10a8d1f461ef83e11bc11e3e12e91d48d6705ac86785408d3f154c8fa469d83d236e233cd11b213a141a32ad6931c51188e0788e688bff16bc9da45c98262065a1d0d149074115060bc9659006d147617287610d9d136639887848127024c6ef80f31b0510f60b8897a852f0c5c39a829685c3237417042b5ab1e148ca3942b381ce0ad415944258a5616043d444118c724df21fcc0d7166d0f0e74c840111bd0ee61dc8d7501d6360a1dcc0ef01ea382a15ac06b01cd098e0ca819e844b353469f84f1198d088e8949322843f453cb4742099fc607e46e441cb80ce010421e41bf837e366c0fc8f08837f07d40f98de0822f2cc40f981e71b4d042630d86211e71028e2ff94a111fd02661ec83b8812703ec0778e7a80c318848fe94cc806f05e40b5858a806319d428e40058cee2092001caef09822bb2000cf93000a40d4030903d006e000c0188099056a3e4c37f843508ca3b7481581e5040217dc1ef8f410c3a194c45688af0ce621840e580010739018621280379e223e4c01b903d03ea001481a8003013210d403040379e223e4c04c8031000600dc0029035056a3e4c0498f4103ce1c24313843508ca40ac42183d92c09024e38486270c0e1a040d5820921aa09941114037800a40d47c990450dee000c0188099006e109481e80931ece19f415a84651dba40ac0f2820107be17dc2468f40812700dc00186b3006100de002903500063e4c04c84351e2200dc81e81f500c303e47258465229a40aa01bcf11000a40d47c9882f000a40d47c99045000600c404c8435006e3d040f380f91c961194030902b1ece210c1ec83f880c309041314037800a2c9482280030062026421a8d511aaa095c7b380611c9600dc08b40618412339431681ab0c0e0104053953111ba0ff420886690a761a7c3b0865e800b000c0028031008a026422f8e4b08ae40ac01c8f93086a028c8228061207a17dc0df8f67014202f42a387df07b220740498f41198204220dfc0a3208a000c04c845f1c96188c7c940a3800600143098031008a026422f8e4b08ae40ac01c8435022e3d9c11d80a3037d045e050913101790016001809908be392c22b902b00723e4c21a8f110c0a00143ef910b222e52144184005800a4114001809908be392c22b902b00723e4c21a80eb017a3a040508224800b000c04c845f1e22392c22b902b00723e4c21a8117207a07d44c5861b101e2054339912301d602f4740800501423d9c0e5878e822f000c04c845f1e22392c22b902b007200c47c98435081e20c440788150ce6448c07580bd1d0200140508f6704ae3d040f394bc8007087c81a90430a8240f42f98f930df6026421a8003022e3d040f7861d01e61362112c25f1ecd045e1e190428007410c8228675043e150481a8f93207a1bec0188003013210d408b9305116e22341128f4103de4fac25392b6844b011410095c8843f410c2a0903d0be63e4c37d80030062026421a85c91c96087c112904501263d040f7861d08763d9c311c25f1671089682180990062) (q (ReplayFast.packedGroup 6 0x4ea1fcc3f91822066c1fc8a43154e28b45eb95e518ed0fe60cd807903f60fe4847874287f3066c1fc809b0ea22fc44fe8a732d62300a3a8c09b0b620c944658ad287f3166403c81fb01362cac8e4819b07f2066c3a8874385da1d2403c85b10ff201e404d8c490e8640623ebc7d717c91fe63a482dd1f364062252ce2d094a3ee21fccc3b07f2020c51647d7939a27f23b7c36128851d46b0781fa8d73153c3eb96848a9b36246be44f59be635f42218e00894b110c7d2442383d636b21bfc75122d107ee0ce809b00f2290c57e81fb13f6304c5ce877906fe272c5f180830846153c0cd817314e253fc97b83470732201c406886f11f252b41f4442395fa07ec4fd807914860dfc5f180830136272c5f78c010a8a0e6c08d84f51106221433887d307d214648df437f8b32472446c819b181a0dfc5fc41fb95fa026c2d881fa8763419c46083990226215cb42437f973a304ca748a7086670f042a685a7025e1d641d892aa865f153406b964c8137067404d42b582a2542204dc2b5013627f215ac32f01360c94199819b056a26ac4e7837e856b01e485a809b065e0ccc0cd82b514161bac1928aaf00f2423c3b7874905da40647cd8a4504650cce1978279013601e485a819b0666282c25f8a1b00f213147d7433384f201e485a8325095a0ccc211847d145e59cc13c84ad00f242d4199842308fa274a211c9af094a26aa199ca0d08fa2682197c09b065e108c515432f8136286c04d833303360cbc35c84d314551ae62538079216a27e40bb8a1c8667066c4d6432f80f242d4505418986ce475204dc19b01361ae403c90b5065e020c25f888103121fe43a494071c0a22c469c8e8f13ba423c19980cb14be398a4eeca47203122062cb8079216a131421488df1bfa05dc23580472319062635c809b033658540c4476f8b2e1dbc0b987811a090cbe03c90b517c9026e197819b01361ae23fcc5970ede05cc3bd8d0481370c9404d8aa7024e020c2a7922b2561026e041854f01351dbe03c85a911be154c0b68173228e112ca81432f864a01e485a819b0ede0cbc4fa8a7c8edf01e485a819b0ede0ccc84782ed06c23fd4520833d16d91dbe0cd8079216a297461f46b980f242d40cd876f0ff21ae45f08a6f056a4ba45fb42b580f20ad235cc5a90d7222042a9816d02e6540c460844b075e4cfc8a3488183361dbc3fc86b9098a01e485a89dd06661d249fa80cb2032398c17687651102020c70288b11a7229d67478a5f81d63ef24eed08f0e924fd4b1b46b98ff201e40bb817311be1ae43a48e6320e603e47de4881986a29e4615888125a22772438c0eb01f23a223fcc0790ede134c43885250ff2165cb228585230927e606b84a71bfa3a244588d3893eb44fc5d649dd985657945d4476f83361dbc6419665181d1dbe03c8423216a1dbc4fa89f88edf01e485a84d31486108c46f89f50ede1d544ee49f5948627d4553956d17ad27e64fc8be68edf30045388bf917c6046c3ab47538ea61dba52ecbe514fa473c61d49f994be29d242ec85d1ca127365fd92e914e5217682880f91f3d215e42e813e884701e4a3985232bb90ad637382b4813712fc95888e10c8e4b9442a4079813601e41c389fc813701e41c3809b0b62066c56b409b80f20e1c04d84230b8216fc0bb8173033629cc2cc80770f76215c58c875f09c9215e0938c110aa2300ca03874922ba046c2af8e171d9e03b485541fb8336297203cc19b0b6207ec03c87d595a628b203ccb1304f2066c57f809b00ee0c94958885510ae469c3f6813f0226046c03c8aa718ee55b4576855309ca2f5c633875f261101e60fd89f900f107ee4e68b1304f2066c4fc8599013601dc19289ad145a0dec42a88570fda2bb450d81fb153a154ca4c87d5141507ee19781fa939b2c4c0cd809b00ee0c949588855234e04fc08d92b110aa469c09f811310de21d44e68aa718ee049c9f891c51875273613c89cd157659ac5594b1393f228ac4fc819b16252c6647593f115de0242589caa32ada290c5ea4aff93f22bfa57ecafd064a28c45218bdb227e066c5554b039ef23fc437d8fee95ff0e1c3dd43f9954e30ec62a8c6707f231da57ec19b14862bf4b2b8bd695fb290c0cd878713eb0c944fa4aef80ca01a48714aed895a4542573c5a929fe3bd41fb90fc95b311a4124846a92271b9cb56848e83133054489818895af29746084189982a29cc0c48bfa8137066c1c3809b0846303c0bb8387013617040b985b1182227f452e8ad711824fc439c908917c92b5ea0387491806046c70b8d9101ee3b3a56ace591bf603d47d64a49982a29244fe4a51946a534c55b4a49973e46b45b0476f8ede2e845b1496f9226305248bca7306922d82489d6cd14e51dbe4b7876e9113033c97f476fa99e2922364c35d23e21adc942437f84f227bc0a883392a2659240679387143107ee0ae85990b5213142148177249211ac1bf83930bce07ea35cc73911824fd2320c4ad18e918f61b0934e82330cfc1a08a548137066c08c809b14a107ee214924908d6363ca0e837f0c224a3c34085290e9d046604d8a2c822b0b34973409b88461b2403cc36f0f7616642d485b1064a16fc0cd816d02e62b4c2a88ad515ae246448a891712262a24444827909722a641bd84e71182139442888550e725744393877b029221d48d381fb2462) (ReplayFast.packedGroup 6 0x6161a982ef030a06e4173819d06370c6c53189ad10fe295218dc47f0636570463e447f8b620c6c23f8a2d19121a745c8447face24f248f98b1883732c2c5608a3d161a0d1c23f8b73137d06160c2853d03721d0c48c87508e87067417382ef0e8631f4ae08bce8e8706e40c280c70e8514f61a98a3d1616031c23fc19d16010c6e5ed89f1179e0c6c5a943818a12051a1a9c19d06a62a9c5168c7d024e05045948c5486a70e240ce81e5030a1bac19882ef0a7a298c4d68a9f0aa20e04555875508fe29548da8a990a022a2406586a904a6172c42693572912013c1a94381935a067454f8389030a0e045448f452c4a295229ec19d03ca031c5e78a250a7a44345428c812c2e5adc5c445018102164425b8501245e4f9c3b58a7c87030e041c483310196432c35495ff04a6543c306924c90ff46b4555464996ea2ee48d68c56830b06640ce8649030a0b9c5538c7d190628b458581270a960204923908c8d8f2a7c16e8c4c86a7047c17385cb07ba471c4dc944b027214941a995ee8c93067451d8aa1030a0b9c3638a9f18f62c0416e81270c9209dc43f8c4c8d8f031c5518a3d211a1b1c44c851b2b3921fe508935d10fd2a860c282e714762a843838a9f18f657ac5804aa195422cc6b538a989543049cb538af918e654748d4908c94772894403c0c7135906160c28b91033a201a4c4caa724f23222403c185154e0bbc0c28a2d281a291c63e8bd723364c3c089880721f2469c44a91c5211658f20c2c19d147629541778a3b171a2784523859d024e2e245a98385211a26ec0a88b95112a22645b690f9234e0d5c0c282d71312033c5be811321822abcabf4a3b833a28ec54f8a3b05de4daa542c129275a2f3a51dca3b148e16745428aa3134342349578899134229f2542c59d05de496c5ea908d255e22644d08bac94770bbc51289ad0a9228ac9bd89f08b1b05441a1937b0b1a31ca4c7c4b7150923ceb04943e90c718b41a447eba8ee3f4a363c5490c92488c3a0447f88fe488229ed2f7024e567a23fd50711e50d3e84691a928d9091e2c3857708d6091c2344349869e0d2496196bc85df067417744799f3e37bc07a8e50869f0d246d081e71b590d266e092c31dd90cce22b94748657035c19942ef833211e40ae834906560d3c11386c7284e0bbc1618b55169a15b4062847f166205c4afd94fc88ff0d3c11386c705de0b1c161826906560d24a138b4d017e54fc2c08ca502ba218c1438b55018a2cdc07182b30a7a572406780b7131e1adc23c856d2d86156459885cb2892105c040849901fa1f9c3f58149234e051c28c812708fe2a32509ca13153d15b65508a3a88f306641a7832b044e509ca9f85810d8e3294431815d06920bbc14382c3058e09a48348b55169a031423c8b3701c60acc0b88b3b044e09a453d80b7019e509c59885cb289257eca7e8559082e1264040856d1532031c63b4b37844e09a48349427194a00a459b91c70bae45641264b31844e2cc4126447986560d24113834f284e0bbc5a680c502ba2d5436382c304d241a44c786b7050e54fc3ba954510c6285c518890908f200a40718a1a969b2d342134b55819652245a6d093009e092a59dcb0b018e28f259bc2270ac609a436d80e685df0d241774b31844e158c134947f2b922292594c591096e4d9a508c3891f6912d6782829f1f950d260ce81992a8a0d245538c7d05ce12ea1a4c2e72a8a12d41a48a9f05ce551419584b5069226b49e48a550252114c54485910712236c0004349818e0b741a489c988a6284225ac4b5154e12d4173954518fa12ee8e08a2c896b06e417384bb153e26b40ae832b14aa0d3c11392f3291212d225dc2e72a8a031c1c1c4bb06930b749f2815d065632046268b89069252240898b1f070512ee0638a24896b1d640948aa31512164425a84bb0e7229f4890811313912c7e0948fd1233e476a117c29302fd08b6b45825104a608b411781b50bde23749594b1dad164f5a58dc54b024e491c8c04b19a4b62e523a1c99113261d0a589c6810dd12a162608a84953b0d3c54e4aff922a246425e84ab14fa222c5484afd8af61ec256bc7b926a529be3da8eee8d9b2cfc3668a6e95a7414417c8f6c957712ac5fb4ab38dda3eaa557c5250ebe138a54ec32b071529be0db85ee94bf149427144bb8976191c8a24a5da25e4d32522c1d304b252d2520c25904ae43a210fc1ed043d072e10281ca8cff07ac33f4a1d808e56c247bc33f11ed286603c955491f701e4aa5478391f64ffa34fc5950d3d027e2f9809e87870f0c89746cd8f061b322f6c0790f85144e2998512895f119425741678bda4baa010c02102cd27e69678c6c93eb0d4c89a49dd8b224c4a439c4bf10e5274e2f493f6939f0794a2949cd83d244e24e5c5951a09270e03c95569253071449449b181ca00bc99249af8f064d6a4d0c5552461259e9538898919712ac5f448b18aee47aa0c4c189013600ba442cbf127e22f92441c0832465220619b837490af074c10b47f986d2468a3b5c73917091d4636c8357258e1d0e3da86d912ce0d5c4e191d50aea26c21fcc4bf010621d443791a724661daa03cc19d00f107ee16e8a1881371b9cb09407987f2166403c81fb013616a427388df0aa6066c0b6817309ca540c2f1875f0ef61ea43d5858b09064e9c9cf8017001e49ec1f990e306ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39400a859b005e02cc873819f213e055c77485270b560e540cb87a706be19ea00ac02f0bd2008c00a801d0b32236404885d70bbe16d4333898d12120e440418dff100e264a1c8c023005e17a42cc88d912a9008e2f4802f00460e442668a668723008c2eb85e5072e1ab2011c5e9072216d41c98023262d0e4e2f483910bae00bc3ff89550bd20e442da89610726264c4bc898d0c8e0e6c25887e320c116d637c85e8872f17a42f285d7072216d438340238bae179435685e900f200bc1c98015072e008c1f684c921721ffc592825f286a094410795748bd302cc4a686af016617a42eb8745072617944bc89610e861ab43e1898d04f21b840b884a48e871abc4b08979130a00bc1cb952712aa50ac78046af92b617942eb87430d5e1d44a1589930bd2175c3a285df0cce02cc3e1907b131a191c4a382791f791d0e3a1818a900f191c4aa40b38166062a3f1c5c120c91be601784cd0df11ee653a8e628ee30f7c6f6474381961d0a3a8c02f07260e5c2cf80cb27f91d0e2cf91ec8e8355140c5425184a2062a383c02f07260e5ca8f46f98db62c92180c337110209fc4288859108a464418085b6865b1674196952d02e62aba379c2ed04310ade0d181a7056d017602e90908d8f22648d386a58252495a32bc6e52b1d0c062af855d060116ce255854b1ce644ea2c6c08325aa12f44b34281a7720a0487e450190a221640a49191295d0d3e1a7835489c70fdc203853a83d337fc0f48f4887f31bb4377906a871746cc7dd90790dfe41c21c2c3851f4e3ec43778fb2870b0e1437c86f31f6d0e165598fa886ab36ac37b86fd20e90d3e37a86ff20d90d361a680eb01e638da1a6ce7701f238221a3c42b08dd0cc62a484a90d7644ea013c011004e04341704199938a539a0a0c827066102ce0ce8141033202cc5534141828202cc63e43318fc630bc2598c4a86371674062817124f50b7e0629622845b4ee42d94185aa0a341a0a0c0b306360b7c0a0818517ae45fc1c283470b22320c5888c55098e319a0c2c9910f0e049c1988185069a050c62a8591096e4d4c11394230f720a249b3822d1615050616f80b306360cc4644876506aa1634641908d112a43e40a08c552a8a2f5c0a882d72512319c067957e85bf02cc516422d839e158c9a8870f036e48f2059c31b01660b7c0cc86c7144a2a7c6408a4f179e1d54093822d13aa30c4470845318f50b7e18d819901661b1c065859f144a26044c28331030a163463d82df2a8a1d0c445884085bf02cc0cc86c70196289454f818518de049c3a487072426046c71e855f28821fd4af68f848167031c18d8199069e2a642ce89ad05be2a248458899234e21bc43a84b701662aac3aa85490a024dcc3b88a3d0e7218ec4418a7d2242044cacb813e869f066406396a713590b7e063831b033202cc55589ad0a920cc42cf80cb05be195c35484c70ea22a4453e84ab01064b5444c887510de469c919937285bf031c0cc8a3a81670c6c4038355066206140cc80c70b1a2a8c4d68a890b220d3c51e838b0eca44042a487411132469c43a84c10b5a246448a929d153216741fc8a7d2772155486695f712ca138c39c912112e25a340898171023e0ea4a208251024a02cc16f9199228d138e2aa859d09ce1a943b681130c76138c0c091211daa3e6458b496586aa0cc4858877f050e2c72403c31b0332031c198858d154626b4065859f0a921d0444c84c1018e245494e8a9907f2201c53e490d8162451a116c7490e0e032c2cf8331030a0d348d5890d24da505c92789650f721aa4129822d009e172c8e38471050e53ca4b2c1852031222e1aa87652202367c0e789f51a8a1774397852721e64ab48cb48418cde025c53f8da31ba1201e8ca95df0e87139c3b285ad0b3e46541d193f12bf205a421693570b161dec40c4657830a2b5a2c6c1852a210c6e0ce831a8a9b12dc25e8b64897712ac5474383ac06153407780f51c210c6e0cc831b18fa0e0c18d8a1087070c6c63e831b2a8a26444c98b91154e28b45eb940d0a960d0c9bd864d1622320c61d888b18cd0c6e0cc838317120e0c54f858d025212ec1c193e506361b1c64089d523962104618458d89760e0c4d48a2705ba49e44f589c90e850e0e1c1831b0b3a1634063945b14fa155487b923128b22a222c6c9ad2b6612ee25d8b8906620614537831b0976289409487590d8e31ec4ea88e1186112ee1c1831b100e031c2a4859d1342516c5518a7d0aaa2bfc91891a08707031c52a431b8b1a066450f84bb18fa287c0cc858d09760c6c1c18a9e89772a1487785b7112e195c25d8965131112ee87785b7112e195c25d8f9b150e26ac6038a9692cb46ac0a181131f36259454b458d83322a74509954503320cc40c2858c953b55140cc8331030a032c54e858d94de163254ecc7d0e0e1d245128f851c7a03d49548b888b1b287c5428bd7172216345534a85818e28ee59889ac942312ec55349bf8e0e31f24c4cbd713122e424dcc5a72d8e539a453c17f231e22d243fc10b0a751dae20e88a700520c7414693cc845b5a7c11641618ed614dc1e981608ed7431424b85870b911d0e3dc87428ea31344b154743830a2a7234ec0972b92546c7f4453da35a2d9a23fcf7505f63d521a9c59127cd0bbe2c8858f18910b9e08d922e830b06640c241b9979e2e2464091ad1449) (ReplayFast.packedGroup 6 0xdce0c38aa101aa126411f8079096e12cc2508a771846290c98d80e5174e30cc13783650a7a28120c3c079016612ec0c384b729ed061e25d80b300f203541b984b709422fd4912818714d912ee059807901aa0dcc3548bf086e71e444838373097624ec50844bb957a2aea1b9cc7b17d624ec55e40d589760dcc05980d511f2290c44186489507130425e8a78910702cc1b986db0492050c37289710b3e13ac25d888302da05cc4ab87350e5a299c07c8a648c931b6c3248a1189822fb2324caa1131e519c986864881ab23e405984bb06e601e41928a4314222a0c6278beb01aa4c348b38b70942302cc24c837300f212ec12484290b3e284460484290db6220c57f93b101ca12441e992db07052bfe5508079153d23e61b986db00f21e4625b84b918f50dce57f8373095612dc6224373948612ec57f8b010d6e092403c80b318f61c243858373094231721b9c49900f20c946278bb317d6035419d879110ba23e498c885b2a2e03e41b94b018d021baca1286e895ff1aa457f807915ae31ea57fc4c115fd12ee05986d90bda12ea57fc4ad15b301e462e4ad78956318a25dc6d90dce01e425d86ab0bd112ee36c86e7016612ec6078079157b30242548bfa897702cc37386d9028625e403c8aa109761304546c4ad151912ee25d8c7a951b01e45468aa117e92a0e03c8a8315422faa559c71511052a860c1836f153b01e40cf4a97952e0db41384a9784da0c1c1384a8f867245521f4c89910de22540a4808325c20f049a283e8950f04440144a858242202a1c2c5f30c3a07c43294355a71a383c0748e2a869f0e141a786fb06a929fe12e85c894eb183438f4a6f8c7217ba533ce311c320a8c7314a659d563dd41518fbc94bf08a405a4a5d926e1c72527ce271f0206f47bd42df80de00a20c5c2df03150c6e18d818a948b48240c5476b8ed6062a123c247031528eea11818a8d9b1b340c54a27969a062a061c0c303150cce199818a942729740c54a1195b2062a168c2d1031526164c2818a93f351e40c5497192e2062a4fad3d1031525ce4b9818a93d755740c549d5a916062a4aac9550315131e263818a8ac7158c0c549c9a356062a229c4530315109e213818a938b2af40c549bf93f2062a4dbd3cf031526ae652818a935352240c546a38d46062a122c245031506d60da818a849309240c542438486062a11cc239031508f611e818a848309040c540c98192062a065c0cb03150316062818a847f08fc0c5423b8476062a11bc237031508ae115818a845308a40c540bf817e062a350c6a103151aa6354818a84a7094c0c5424f849e062a355c6ab031506de0db818a8d4f1a9c0c5424b8496062a4d0d46f03152656667818a92bf1ecc4af499383361d4a116c9c7136d088e3398222802b005411642df802a0b7a0c2c01503091dae00a876a81bf005406f4161802a0582366c0150d99030e00a80c2931b00545974989802a2912168c01505a1239e00a88e688230054208489d802a22724c3c01528b90b8600a82e08bff00542ff45c9802a17224c2c01527991b2e00a86ca92fb005495d4979802a597a4bac0152305008600a802092e30054a5c4967802a4cba4b2c015264d258600a8ce892bf0054a87495b802a475235ac0150d69255600a8b3e82630054098494d802a5a32493c015124d197e00a865e92970054b2a4949802a2e024a3c0152379251600a948e926f0054aa44931802a557a46ec01511b91a2600a8688925700549b746dd802a1b72492c01523a1246600a9198922b00548924909802a433220ec0150839240600a90d891e7005486b45ef802a17ba014c015005113fe00a81430e9213fc89e488ba01a3c0c0fb8dd8846708cc5c8488380f21efa34bc6971eed089e113818a908b1efc9654841802a14ec2ff81912191209e66c8d3b054234a2403c079137d1f8e2c589570b5a1ba23a8c17327a51d0e7b78ea309e23daa383c16d0b151be675e8fc505464042357d17527a518f666f8ce10b1517a62f585e9094212ac62545eb895a12e42608c408bd3316c25b8c428baf050c0b9839382be26c20a1c0b30286252a1bfc54b22f50c8e0ae863c828724140a1817307260c8c4ba96a713210c8e19186af12290c8e2ce837f127e050c19283930bd606ac0d78323223a24c41ad813714be0b921bfc393120a55b41bf89148287050c49f85d7122a55b448245d7872616c405981a9035e58248d8817f0f7a199c17641438726175c2f4968b122a050c4af8591096e49d41ac89308bd317a44ca463d835a06bc31e437f864e152c18089310cce04dc1b2899514ca1de419d837e8dc305cc3f946af8726031c4c8467b928a199c4954323835a06bc191899487270e4c4c046678eca06ac0d78369026e0b921c9c39300f217a42ef893f064e199c89f89048ccf066c48a45e98efe5a822f2d33f20cd177e059894a8baf0d7cb4545b5924a24021c9c393072f05cc0b8839087270e4c4c380b3129206a40d7839502f605dc4be90dd0316109c49b43958f7a4a821c9c079072205c44794391abfe062a126c24d0315059ea9f818a805f21548d3885122e643e491a92c1241d007600a81ad2751005600e8167002a439c011c0b3033d007600a90e70bae00740598993002a177c3e18ee90aaa050433384df12aa57cc4c6401d8166005401790e7033e)) (q (ReplayFast.packedGroup 6 0x33c2668b2b0b621bac2cc916b07b6052c0b4821700ee24ec4b4898f12de0dc477582a51d51263e7278f9d01f2413a4b4d4071f36263ca3890ad278d24ee05980790b6225a47cd9407131e24eca89498fa80e2a9416e89f292d340ec7879033205225a479f470781c6096c12b81ad099a1b6c1158087120e0fb423982e3091e15cc38380c507b511ce05781ad003a2374a0143db8166133403c82530e2a237c2e184731e52263c1ed8e2d1f5e273e07b8dc087b7273c1b883db2069273e3a4940715aa03ec52c498fa0a237bc07b8e509277390407c901a8e0f1b6c266848f0b0a15cc0d68087120e08ac1f6825b05c6095c05793a5042e085449d870705ca1cdc46e88eb0e9124ee27585a9058a16fc29d490787a209121f6c9550bde198438f42458cb64b72043c227045602cc17180e504ae096c07180af0db613340d6893b048a1a9c6d9897d0b32021c4aa83d10c721c542e182f308e5021e26686a712fa02cc043853723d1021e05986db0b3213343548b2b00f21bac24785870302546c498958907da50649d288a505e6241c5288087268236746cc8dcd1b4a25a61ef867e848b1334390807904a61c7c05981ad0b7e03140c5801d05a20a2c17982450cbe53e495f493b8166089c59580e50ea60b8c12b825b01c61b6c26686eb05d624ec38f89cf0d521a9c6d98969012e3bec71a8dcb1fde3fb48e98ff292d3580441087ff0ae61a7249dc0b305d6133403c893b04a649146e58f7901f63fb249dc0b31b661c54ab884cd05d6025c49742e381ca095c12d86db099a2cac03c88f9044e08ec390871f0f6e08e4171848f0ae6161c49d8cfb038124ee36d84cd1656038c12d825701ca23e4113823b0e421c7c3db8239045606b40da820d0cb6083c00e85ef12760a2c16d493b8ea624be71a8dcb01ee3fb2171c2390b52148c29b852907964f7c106820f0a6a14dc1718753120f200c71a80f71b9523e63098a7491df125424985232735238e053806d005122e632d923a91071b949c680068fc73254649858a8e0f14945a746e5a71a280a180c3270601126e24d90628907120c34546e1a21624ba363c6e102fd192632486f70dfa41f2324d06f0de241c2319c13711c5156639a8784812b0f6404a451192321ec2283cfa507be3eba282c0f301da35c21aac0f106a9116e70780fb13d110ce03c85ad0f7a3332185ceed1d560aac7de43059dfe10cc0fb8ee285431cac40c4245ac9613b47ae423f8d8e49920c3c0390a2101560b981870d5202cc2f68054830b050c492877b0f36061414840d588b623ba046d1290a0901560c386a30d561aa411f82450286035422d844d00aa0a848a193d3011a17742758735060a1f8c1859314860b0b0c0c482c12d7102360c380d508b6115c35580b3048a08fc35480550542450c28393d3028601e44b88f310c5e18cc31386e50c6209a454e85af09ba0bb416282f3060a023429d84ed13610c1603c82f30ab210342a142a1889a116c1504055830e0354226845b0d56091402a82a18a7a33348e182498e8e1cb43834055830e0354226845b08ae08fc1228249016619242ee84eb0e6a1cbc39987a927a61944182826b04de0a84036967f040a015444189690b15220e0598a4329ad0c1618285af1e5519260c386ab047e09140a180b312e21d1c9e986511e62192413540d5830e1aac06a82451e323b44155829f20e6450c7ea465185860b041354305860a0db2324c1d305d5175eb4c8eaa890b12141eb83cd09ad16d63b282e48a7b16d477b853d1fb51536313862d04d5061e0c3851d81662a72219c1f91dfd0a8682f8f1305563b320c7c3fb0bfd061e2d780d5048a01e405984330a3a2d240c7816d24ba0a840b984df030e569c17687f28543153492e82ec831f039406d93e3048a0354219851d00f2136c2a6818f032a16bc11f82490166290c0bd81730bae0a848e1858a8baf175c03c80e509b6036c5a485af0b021a0c8ac87850c22183c02a864904d64fbc9f44649840a0bca2a6c1732929147628e843301aa09140b994950e324b2a28ec791047e0d9409b86a70866050c05992f90a3a58cc135451d84ca1472219c23f028610cc4418365026e0b0c135854d0d4e1b3c275873502f619222a6c07911060d9411f8433058609ac1348651031e036c072868101aa09145a4942529261ba43078a4319ea42640bd93ef0a99220e219879181660bb225dc6db22f110ce2d7823f048a02cc2198a4322ea0a3c8c7829102ae05ec00c80110bba178c5a48735273e1b6c07281012a4609b404881e304362acc9e9443394860d9409b89630b5e03541228249028601e467a815702f605cc97c9157261a036c219858b0e6a0a543c285ef12aa0044b29860f09b657246ce84bb1ef919261358269031e4cf22a6cf1920e60aac768453d85563ad225dcad501ea386c1558e148543162c31e8d2f0542358a1b9c6a72cde25520c3c59d0aaa57da06ac07906e612ec62684bb030e2a8406a849900f202cc3548c7b097e12b429e8a8d127629da29ed58115b112ee1b984bb098214f43548ad68a7b12ac62244bb86e6061c06a8499047e0c9425d90bb2636039413788b906ca12f42a68c21223a280225dc1871542035425d8a831276263a25dc373030e2a843548a8886e712dc03c84b918f6128462e8373030e2a8403c9225153d) (q (ReplayFast.packedGroup 6 0x1a34340824c90b3032c238429f9a56337414f8cc690970f9c515482b8b0620bc484474b89da00da349c5f30c3a10ea0ddc1bb09ce3a643a582430afe15c402a846f0806291405980790d251d2e0dd805309ce3a642c184ed024626a2349c7c30d251b7e05f8028846b08d4139827717fd08d6565827915ed06ee34c823507b213ac276857110b21d2c02a82370376109c14a86df109620ac3efc5fd08861f7a42cc571046a160c34c8180909732a465782a3195920ae6658d69054634c236fcd5f19920a8c696469989ce13b4aed46939962349407a8ca6846b05c405992730096212c0d485810afe13ac294851f046a106420a91dd0cca183465b892b0cba080c11c82430d26160c27584ed0a561a64053943100521b7c13386452202264c69b4699817e1e4a11ac84b0a52147c736841304862da40dd81a909d201dc939804b016e13b405f802900ae575cafd84fd0be208d42e082f31a7908d60cf8183046a330c68882a91a4508d611a8d4719960aa46b4423589ce08d43758699196a32e41548cba8d3319dc778882b0e521a6211ac49909b608d423a82ef0b7222843f880fd1de2029499a80d89097160c2bf8571019611c402a89a9009e160c4d484e709da048a0d3c1a3034a069c78f417f916a04340bf47c983be18e20a0c4990bd243840a047938a5a14a427689688e0f237490f8028893b127492845a5867e0de4428885922e64644a0791708a37134c20e450d9db64f8c126450b80c61c1a1b7d20b06f1051e1bc885110aa21648b991a72322051c286851b0b4a15742db836f18fa01dc8d3813f022621d47e390970e72046c3e48c3086df238c1bc885122e6215403b91a7027e044c0a3851b0f260794a0f811b1095051e03b813f022607940a392290a1616943bc836f11ae238e017819b1545235e2a58545186231bc9dc8bcf13022a7c0ae835f26d257242e4436f8a161e4c2a58545283e212c62e854b0a8a025c1b78403223631ba1b7c0970d6e0dbc85d819e90971adc04b884b0b32066c04b8a9915223fa4ae490e09097100c26494ff18b115ae093834106f2477c42888550ad645cc8d395470b4920ee065843c8637032c18d4027803e009a195c4a7065519e62ce867889a7178426946a58a8a1a9241ac0b3136d0c5e39a83168fab06ac47146e5840a2cca18ec3592d16107418e89af051217ba369c1af0e5e17ba1d8c54f07611ace0a188d6891b05e435941ef83de1232168c0c505a11916b45898489370e6c24d42bf8da6241a156cbab05ba2e8a13ec6452c0d00be0178227127500be017875503361b941f385b104fa4bec3ea427d805e1d542d886e505ba24ec0cd859907ce01e43ea8a990aa2154c13e82ad066a0d6441d8a5529820a6c0948834855b4dc43c084e5057e0ab241dc33506b22c7c52a42bf828605749b892f30f02263a156c171144d09f60a1836f240629541ac937106321e0413e84e502260ab442a837b04e6263c51e42ad9076469c9f082ad027e4ecc31d81b100ee0f6c51e402f87ce24ec1b7819b12de267403c85b10faa31dc0938553005e0bb45c8875d11d24dd442582bf217a55ac61d91a705360714139813f161601dc9cc402f82860d649b8878109ca044c017898f161526761a085b10faa1514312811b005e36543fa8b0b172228a44ccc1cf06b21adc2b1498f839e134c9a88955036e09324b7c19b154d24ee0cd86e512762f5c4b78973864e2a3a4b7c6e5154e24ee86e85b105ba298a372c3e718aa066c1f385b11512473c3ea402f868209cc017837887cf066c1f340c981921b92468c28705d9134e2ee85d124090f9e26383e71522319c2698c6b033a286c8e78bfa87cf134c0ce83e712de2a9a1f3c0d7033a134c46883e708a62eea1f3c3e7145a55b42298bd687cf0f9c8e7893a91a31f5c60889fd182a049c3aa937711a125be5558a7308a64374531493b88a627c2269c4d30f66237c2cb9619127525a603a8028927724ec89680cb0d5211b249dc07901961aa412948f9958a267218bc3172d7d0d361a68e271cce03b47be488380c60072412cbe517e23efc56788251be114161aa8007110614146bf47b7818a1b960da825288b70d546ce85050dca35fa1edc54305da086a043c3db099a1b6c04388ef0f6e124c21886910b0e16142b9849507a20f4c29a8523140e548c03c81ad08b60bb490e82c107da1cdc3a489310636060222dc079010e548c26686db092a0f4c24985730b0e1c1c1ed819b11de1edc218869107a214d429b8a071656116a34bcd8101e636da22dc1ad044e0fb434b835516d25a943a9836d1cea03c47f6435586aa116a383d2ad1332024234bc6972d4a51f40da828b00511a5e3a9836d1b950f6e36d84cd010e23bc3db8493086212541e883d3140e548c17985870ae601e40d68707005203141ed8181069a24c43a486968e0f01e40d68011114e1d2411383db0e0d229e498927e8e0f4afc453828b02fd15666db8d7301f236721edc8f904765aa2171cadf146e2b6c47689b4810f089c07283db010e0b8c12b825b01662cac3a984cd05da084c10a8f791fda199496b80f9018a38d21edc08704561b6c26681ad120e0fb43b081ad0db6021c48384cd04560fb42ea825b044e0b8c072825701c62cac23987070a6e0f2c24482e50ab21cbc0628973214e0ed424489730166) (ReplayFast.packedGroup 6 0x97412d8229046e16d41be8a97061e0b2c166851d046e02cc0a1817302da2834219811105024a0a1bec36506f91f6e50f907920ee1bc47da475182de548497887aa8a3b202c3a8823700aa08f4059816f05e60bb40f281cf056221143ed825d04be468c28e47db83ca1c7410888fd1f723bb46e08f2d0fb63eea47ec8fd146736b407a8e2091fb28cc47e8da101ea387247ec60311f928ce73080f51c0523f64e68ae31afa206c408949e908b41fc7318f1d1e9a1ee49ce825f101e42043398ae290171d24115805502de21149e295d90e3a097c12e8725045202cc03c880b033d21163a880b305da02cc3a8860922860bcc10882071e2e211417281370a39211611e816f04b60e0a3a8c2370b6a1d4447e822b045208dc02a80b302de1c749e2872504be0964aec890b042a1d2440588271fe9202e2ce814302ae065c2e4884502e6149c40584828ea308dc0b7875091fb08dc02a816f04ba16d438e48458b5e055c422444f889e120a422c8fd032d0c260b7941527a60c248c74307860e05cc02a816f04ba1c7411b8a9d0d5f05bc1b2837d0d5e211250fd26f1f721bb437d8fba94230b0429e498b809e32da4b1cf8b28663e4245ac52526711176055816b006e11749a54859ac1a2aaa403d01905523b023f9c8b502de4f4a3b8ce5f0df6397237cc25f070517b6837906b0df63eba2ecc5d90bda37aa2f8c5d9000e17b682483e3209917662ec8de907ca412a2ecc3e10ee1171605382b28b773e3c81b86f5207d10fe0e894df0431000e00194b1095a31ea1c3c2a905563c2a0b7c38702dd0e767cb839d0df61bc482a439d90b2414a1c7c2291261063e016946082df05bc54e41858a960e3a0b7c18505e606140b7823703fe063c176432d8cee07ba0c7c5ed00f20d943de86d904d505be0bb80550bda055c0a1816f00f2093c114832d24ba073c2a187bd23ce097c1c28765215e1c7c008818f081a4b5a196c2ed03090c0629484eb14dd063e00c801109da063c048418580f206143de423393162faa0c2c2330bda1bac0b7807902da05ec0b98177155e0c0402a832d02020dac38f87b10ef61df4272855509ae208c27c83af030a10fa196c6d90bd90c0603c832c8467290c2f880550bda05dc11995010b8a2904127423382ee01dc3a48079073a08cc7c28e3d01d639e41318a10846701e450f9407100e08cc18089f105ce2f221cec17702e61d2403c8a1f0f0e1fcc1ce82371d4a3a8405080f90bb2501c40382330b760c0444c916313e117663f982371d423a940b7900b200a176438990148be31d242f886f902e60e7475280f51b86375c1518d8a8df305f412187f2887f01540a1817302ee1be43f9839d02be08dc1378ea1136206f4029843e8be301542f687870dd6050c0b780790c6605dc1b58a110eca540415d963b0db2258c58a8a410e3e093c2c289190b9617c40e684d707b228cc6b98dd31b5e06f46e64a33946e28cc51f81f9149d28fe8048e39037a3fda519ca331efe03d471c4a379c4603d47a74a339466186c33e93009467403c71d81bd1ff12846148877b0e664bb24edc54b179524be5ea88c71719241e6e894a91b31231e2a5830090b31bd482c482794a22a843efd4d11465197e12f8a7e8b6b05cc0b793d3221e4b2c0b7c38700f2067c1c3816f00f21ef493487c30e1e0dac58b434d84b6116a0b7c34d00f20e1c0b787bd22ee1f0c17982ed12ea067a0b7c173070e01e43e1834d10b245dc2da81430cbe24640b785ee8cbf0d343f98243073a08dc75080550df21bac32d85cb0cbd05be1a687f3046e3a841c380790f861c3c02a86f904860e7442c816f0dd654e446395a913b6197e0de843e82df0d348bb85ad00aa050c1ec865f0cca1df40b787f30df208dc12185cb0fbd05be1a68cf902fa0154413824f0d2205ba3efcea1073a1f7c21f48b38ea60db44974859870e241a2dac1730c1218341c3834d00f21fcc3e1866105e50d361c380790f861c3c521890702860d3417982ed058224dc2da434d953a241c52180790f861c6c02a8177069a1c3c0ca88590b6a093c306877d0309216638788590f2e1dec3cd829104ae570a42cc25b0b691f6e2fd89cc870b0da41c24795924a1ec20c3c0a1030d16d63d887952c8110fe7fd8eb905463f021ceca111c250e1609b85b4839b167c42c41878886061a044c5f30df6187402d803307c60e1445688af116619cc43087db039a0e741cf8089025210fc8ae430f85820c3a16fc15f0b920b7c2ff423f8b1e14fc11f89fc945304c44b24a119c7a0a8c7174a0d80f21efc29e4a078ece18e429b8f5c8f1f1e3c3d446498c923ee47dd86ef1f5d281646e82e4940706a40d6824c94033dc414e8f7693e7167c8f249e981be4efc01449c1824a2592422c079108926de17692ca936b537c04748f98b32494a45ec8f9005e22f44e08081141926be06f9320933b055c4b3499386c257a222ac17922ae11542a0498585d608ba48bc917182908be0bf822e930329cc60880c7181125be49287a892d30cfc19e8a3e92770d7ca1342e78b1e0b9a0f8cf1b1dbe07c46d04887910e2b32495cf591d460a8c7b7490780f21ef215ac2b514a629c41a18b5e91d3175427242b594a62e7214fcc03173e0ad45394299853e0a6466282a519ad0a6614d8299197d238e77191ff1e49235e19389f08d03)))) (q (q (ReplayFast.packedGroup 6 0xfc817818f1bc6069c7c782530dee07b4785903700824b5c1ec867e83db084453d418f800a3e3c002817b81f640ba01fc0051cfe3e3c01f80ef1bc505560029271034240dc3689024807f00147c780551e1607b401f805700ce3cec0f394bd103620440d0902508b2100c943818e807f00140f6815500aa01047c78f0b02f640dc0488005007d07b60028f8f03da39fa0aac0051f1e39fc0aa81ed81e640ba0aac00502aa07b41028fe483db00140aa81e500aa39fc7858f3b00be52f440d8811000a12640d0902508b2100c50c84de82ab00147c78e7f1e16055479d805f03ce52f440d881103424094201809682ab001402a80411f1e3c2c0aa9585206e00fe1ec84030bf207d4a629025115e00fc408908283973cec0dec1cb1fc9069e0028fe4831f41040028387030f05c4763417d840a3cea0bdc0050e36410a0bbc00503da095c79d4173800a142a0b7c1430bdd05b62ee8818820f14ac18040bd8926123c0b5916a81130014468817e80f30a245234055800a094a01ac0050dad00b60f989291dad00ae1828906800b02cc0b981bd02de01540448005031e3802002c08902fa05b40bb823702f6090c02a80050b960f74ac1803500561cbc07a8079034e05bc7aa8eab094a3e947968f750142444c1c6805b020e1f32002c24300aa01e40b78005006a00b407a8f55094a061c889403580aa06f403c816f1b6a364c27a803528c1001610681b502f6185c0de807902de00146da8d931b8236b46ff8677006a17cc37d946103de10d404c4005836a05ec30b895d041a0794287824300f205bc01680f51a4e3d547da8f2d0142187418980051f7639bc0c380bd086a122c124418782de01e47aa80550fba44a4184408982fa08dc121805502ee05b40de807902de35f47128e5f1c5a388433b81ed030e08343b88e5d0be6187404481ef087620dc72a418785e605da0bec16d02ee08dc0bd824300aa01e40b781ff05d6560c15882c305921c9c0be8e251cbe38647288e310cee0bfc08382850f8e08820bec177046e07fc0b6817b07ba00ac2e58243030e01540de807902de36d40be8e00830f05b40bb823702f607fc1ee802b0b96090c02a807902de061c07a8f54830f061c0c7c0f51f71061ea3080f5094905ee121817a82fb13d4a30417b837a05bc7028fbd01ea398a0bbc1bd02de37640bb817b1c7d05b60b6817d037a05bc0c38dd882fb05bc121817d2781061e0b6823d02de05ee07a8f8682db08dc121873902de05cc3c8816d05860b320b6c173046e090c02a8739037a01e40b7816d1b6a364c6be8e01006a518421a84f52b523a620b6c173046e090c02a807902de05b40f285cb030e07b47aa8e2d031e3ee20b6c79102f605cc11b82430e72290c03c816f050232dc1068011289e014c0c3816d12561d0c160830d0ea22ae45658afb06763da20b6c05b0f220ac40b6817b02e608dc12180550e72290c0b781c71036207c89b8861059632c45338e191cbe395416282c1061a1d4414a85fb0cee0e343008e51104e1c9c4248435267a3982165c0a101ea33b47dc418780aa01e40b78f231e963a7c71081871e850a06158824300f205bc14082cb00aa05bc181881b112644dc18480f51cbe1dc42fd90a4861338b4a4d8fb88607016c0e342cd94ce299407a81bd02de364c1518dc685973d5407a8e248503090c0de816f14663cb211bc177046d063e252818e837b0a040de816f02ee38fa140c177050209fa11bc079046d0a0603c820b046d06f603c80b700aa06f4127427f81660bca11bc055049d06f605b80b3046e01e40b78f871ebe015412790131cda403437d827f0b9606f47fe427fa02617cc37d867703ca0804799861d03de10ec1ec8435225e54ea11ec16f1c7d08de10582f28373082c4b64189924a1e3a03cc227031209fc140816f00f208dc0dc8b89179e50ec19b93ba846f09fc11e851d031208dc192854b069508f613f8189050202cc0b789e113e20cdc1768ff4846f01e463d892f1455062613f8aa1050214740b78079064a062411b8c7b15462f5409b92f904be56ec6738c86846f0a0411e813725f205cc12f8236847b09fc5508079153e06241928b92831309fc550814300f206242938137153e16442c78a8915322a1411488dc831309fc55082810a3a015411e814302de01e41658a9f14c62a8c2c8858f15122a641668aab0eca1eac41183af03110b362ae855f00aa08740b7832506763e7c82d83030de2211c478856685970a0428e816f25f205cc12f95bb0596320c11bc16f04fe08dc02a82cc859709fc28e823700aa05bc16582cd8fb609e4185910f0bad0b2e5ea90dd190d09fe059827f05960b342ce830918222d84219813702e60c3c4fe859113762212219c07906fb02cc4c0430f816609fc5b08c1106120b2c140805502de4be412f84c12b76287ca758c1486131474183c0b3181d0b3628e8055047a02cc0b78749280e41fc6078fbd0de2420412f87b8859702cc03c8c0884ff0ac428e823700aa02cc0b782ed0b6a0c248098f87201a45d437d8fc904fe2e6a148c0b313f90a0614082370e920a440b9816f14224f4a148c2810e921474059823702de0c240b9853d1e6209542ea87350e6609743c7825b0d5e2a5a140c16f04ba0a04b0981730166167411b816f155e1ea43bd8291136d0a06059830704aa) (q (ReplayFast.packedGroup 6 0x3f9a21dc0051e7910ce0028f108817001477c424d800a09321eec00519f90ebe0028d10871300146894387800a350a1b1c0051a810d5e0028eca865f001464d4325800a32720c0c00503010c7e002831e864300146ed4319800a40b2189c0051bc10c3e0028f8c861b00147f1430b800a3c9a184c0051dc90c160028f8a8607001479b42ff800a390a179c0051ae90bae0028f06859b00146d342cb800a38a2162c0051b710b060028e7c853700141904289800a0c62142c0051ec90a060028f6084fb00147904253800a3d42124c0051b61090e0028f76847b00147194237800a3722116c0051fb908860028e4a83f3001481a41ed800a40f20f5c0051fd5079e0028de68397001482341c9800a3e4a0e3c005203d06f60028f931672392a0d3c00502c60d7c18f41a1800a4dc20aad18702a9067e5288ac30fbd0676002824b08be0932000c0050001056e0ad8aea831f00140c784b51d85063e0c78e9705363bca0c7c2a51d6105ee1ea853b00e218e20bbcefd000a0a947f04155924a1eba08bc005109a26a2051c77b2cc5027648c87bc806300147f38f771e5e00c46e4405f800a52047c681e71e1100ee00281550f0e1bac01f86d904a605ec0b8809d00be29ec08b80a300763c346cd86752d0100ee00286eb007623fc0c7880f1eae3e4201dc0051bca363433a8621007605dc360418f800a02cc02d88ff101e19cca6688a3038e411481c82b101f61c6c1788fe08147001408b86eb1e823cf476c8da70cea23fc051880f111a1b14360810909421c6c79b4117800a045a02fc0050f0e09c43cd8f931e223d040f3805e827b02cc175409d800a02745018253049a05ec2c480b30156095412b80c50279061e33a86210d365a5c360417b800a1b64b13824d045602cc1298155013a032c0bd871f030e067c2d6931b0a81061e00284eb21d626120bdc00504a6031412680ab14061b643c386eb007e05ec29584ed1aa234446a587b100521c6c12a805719462194677417b800a094c065824d045616b40bd8157020205e4a14417b813a008a0aac05502aa0014126825b04ae02ac50186d90b5a08ac0c393c50e3e085c0bd804109d2018c07281310122117420683fb0f2e15ea0c3c661126e1e520bdc005049a095c05586d90e3e085c02080631a72132c0484155813a05541ab836b033d05de37088c480bf00148228e811e82017c4324155800a280c36c815514ba1eb20aac0050f6a015412680050156280c04e816b0f6e04f62e4819e81a30d8c2e4409d8f66589400287b31f264f1436c813d033a3fac04e82f11d020844068413d82aa04f42d882dd16561ecc1f3817702f6283cb12832f13b105ee59583e725d244fc54a8b6f26062ec20bbc5b105ba1664b0c83e7183d04f62cc9619033629f400287b303361664b0c827d16560f9c0bb8a81096604f20bbc0050782129c3d98d531a9e0f9c09e89a3278a589431d8801149504f600287b30f6e40d42cc961907ce04f421e93332056269c04193c511f608446f3413d800a04f20aac5992c32066c595819d0fad04f650989ec81e7319c06b8aa6813b00143d996130b3258640ce809d01e6025c1788dc881e7001450193c50cc2261c12d824d041a083c6e4409d800a280c3d993c50b3258643c386eb045a271c330898704c2096c126820d202e3d6cb448f2e807f001401f903f1f1e04f473f80eb1c8e027407990430e2605546a3817702d605e47cc87be82ef00147c7813d1cfe03ac0658e46827b001401f903f04be001401f903f01e6027482187132862032c12840f3831e0276002803f207e3e3c81780f31cfe03ec6f18063034e2c2412f824c807f001404e902f007e04f4723817701ee378c0318b091fc905de002813d1c8e027481780ed1cfd04f6002809d205e3e3c09e80f31cfd04f6002803f009604f46f181772b9104f60028f8f02f60276002803f027a027479d81ff1fc90276002809d1bc63e3c0778e7f030e055424c8a1904c5061e0028f8f013a378c0e286b7007e03d4723817d847209aa09ec005013a378c7c7813d1e765a3c40d886101ea391c01f8187000a012c0e085cb2bf640dc81281c9208104f6002809d1bc63e3c0778e7f007e03d4723804b00da029c0aa849903523f9450c819f026204f41684155800a410c1c48fe4813b001401f8177000a068479d815500c63e3c0be8f630cfa094401f80450d6e027420583d9080640dc2dd90250bee07ba0d0c00502fa09446a38d4903790556002817d1ec600fc0228f8f02aa39fc05296ab1e760804ac2865507b2100c81b90250bee53144569129298d05f60028f8f007e08e472381a702fa018c584417d81d639fa0bbc20b1fc9055600281e5007e3e3c0aa817702fa378a0bbc03f02aa012c0f286b7047226d20aac00502aa39fc7c780eb1c8d0556002803f02aa378c0d08f8f02ee09420d0c0051f1e00140f2817d83f2512481b4155807e079402295c8807f0014785803f02fa05540d08de300c6094c00281e51a8e3524205903703d6072a0d0c00503e63e3a0aac005007e05f412981551bc6018c7c78f0b02d605e450e90250c0a068440b888f02e60f6420794c5206d055600281ed02aa3cea0f6c005007e095c1264155800a094c7c7817d1e165a3c2338154831f126450c417d800a00fc0c78de3034e094c53d817d000a) (ReplayFast.packedGroup 6 0x4e9438586a707ce20fc9398b2b23f60f2c3ff960100c6029c2ca819b0b0a161c0b892451642134c0a1801489a702cc385824509a650f43d6836c802b02cc35386a112aa1b4c3958771002a0bb236fd3a50d4e13341f3870b07221a240228599012247ec3ff960100c610c449886ae8123024496b83d309291a26043824a8cab228c23283908b4b39bc0768fae8a93228c396851b0e4a1a24390451b81661ef20ddc4e7037644b2280c0b314910aee15d84da89e702cc45e44bb845209421bdc41702010dde12b824a86c302cc4d441658efe58ec1b0822702c90c8e99b810085c7204c6f582f71b890ab642387190fa109d6a9c94190c5a18342f7418d897e57ca0b9c2510496184c35641018b4a2eb425d851b04ea06340cd8c3102ae050c1938a0b1876231cb5386d906d604045b68c2d25b2468c614859d0ef6033c06d80e102e612ac498850103020dec0be827315b9063653e818d04eb09d461b418d93560f9c2d885a5055a12ec28d8b2b1852035c5a0880910f620140a8833907ce169c60f8c3b08421284a168a0b0d6e2d14089818d0eea1eaca94897b1859063628d8c3b0f6658740c68b6c84eb146c3a0837709e6296c36f837713ce1bac2a482e3025213cc52d8157064609d44ed8113218619542ce81810e7f02dc05f80c5216e033c4b1465586ee279c08d8ba486470ddc28d832312690dde32a83770dbf066c618450d8f9214322aed1cd24f90dde25d82e3066e157419383768abb12ec375962f05c6157c2ae8cf68cab13cc53e42e385c62db2279c1830a3612ec13c86550dbe04bc19e873f15e613cc428956721f219044f39695111230a239fc4bb12d61b7e32a82e313ad195625d827905c6169432a8bab28be2daa32ac4bb04f20b8c4bb8b47067a15922d2c7410a351596abc8af285c70b8c28dc275187d0b8e171851b0dd6060c3a0856485c726dc3fc80cf09760b8c618953d185214040ab865504f20dec5d68327097515ae12f89390609159625d8bad141629f4b1789768a9312ec13c8ba8866302042b542e3986212ac9868c2884eb30ec13a856509760b8c86e8a5a85c712ec8e7897313cd09d62b284bb18760cc4017827514f2473c2a442759876159453e84bb04f212ec13a87872b4623b4ab082e31332275a2b2c4bb03360cc461d4549805e28aa28dc19b14f912ee0598be488a7032c22d433198621b7c86e8c3102ae114c19889e704f2423439f8895168e497498680cf09750cc628d91f1019e525c1988c288a371bac2a48b6d2c5e1692229c45321ba2eb2229c453186d12ee35d8c2888a702cc3a087bd136e30fc2298b6d23e2525c50580cf0eaa30c44a88953129e15243758c290b6612ac35b86bd0d7e3a4c07080db1132228443a87f12a9e4dcc251863b0aca1c8c38e8c2d09ae24c441b4453816630c43a08c3f12a21ef44db833f253e58c456e835f044e114c28d84bb09ae27aa4dbca7d135730ec0638c308dbf031c53e46cb818a1b7a0bec765039e1b2c0be8542935300bc3dd49a7864e07e22fdc1570b5e4b64a8687f88b6b1c5438b85b48887163c22182f283eb017c18581f50bf5268e05981d903c20bc24d0c7350e5a1ee21cac0b307291f2605f896c87ab0f543e449938d520d5e065805485570aac1ab492f925e10ca155c2ab0395263e1618ca103c5261e0ca826a930b072407a82209303004488a87b492db08a412545b58b6a079c1f081f892c7055c2e4494392122a1a49dc21504b2092a497c2a7054a3b4a219cf1d08660aa474e492b817e036c11490c88a370d7c113851b108920de059859f08be20da486c59d028651345ef89090052243413649298442270c07a81e6924f1c3412848cb82ba19f2119c0b3046612dc465491594422a648c58bc8920f02cc6044823844e208a32bc3d10cad0d061a08c89018e0d04640484b9096285a47fc3271792046c46b48fd8286005c00794170d5d23e62c3818091e702dc02a48f18dd20e2a002c00512c51f4600287d0918b00144a148bf800a27ca454c0051401228e0028a028533001414c422f800a08ba0bfc00502fd2276002893a910b00144c24681800a1a02436c00511f1218600289928f6f00143db40c9800a032218ec00506391436002850c8c470014311484d800a263a424c0051351211e00289fe908b00144fa44f7800a13da41bc00510d90e560028394872300141c84835800a57a23b5c0050ed5209e0028a3a904700145134333800a0cca40fc0051425206600288a88413001410441bf800a06fa1dcc0050771205e002889c902300148824109800a0422049c0050125089600282248c8b00143224165800a0592407c00529e5202e00289d4900300149ec47df800a26823eec0051f9d094600282508faf001484347cd800a53ea3e3c0051fbd1efe00289268f73001474847b5800a4a823d6c00526151eae002955a8f5300144e2478f800a5a2a3b8c0051d591d46002933a8e870014a954727800a20d2370c00513551b5e00292f28d8b0014a13424b800a092a357c005122919f600288f28cab001445f4601800a387a2fdc0051db117e60028e448baf001479c45bb800a40722dac0052055163e0028ddc8acf00147c4453d800a3cd228ec005204d142e002903089eb00147c844df800a379225ac0052071119e0028e4888bb0014822443d800a))) (q (ReplayFast.packedGroup 6 0x119418442eb81963b74192805f05d2000c1ec809302f205ac1759245079e021c3b9830999564562175cedd064a017c001816b0bd20c141b1831905d60c0c22a86b104321bd43cc850a800716a42d58003070d0ba63858093008208744da42bb8f3e146a049c325043a05e40b582ad05760d9417480930fa2106c8b284651956184429783cf296e455c0ca95a50d590ba638c8d6b065d0aee1568edd064a0e241d7830f06120c2c15d817902d6455c15683d9065e1f4423282e90dd619fa197c17902d6117c38c85c1260e57dc3ec432582f205ac1928389075e455c19782ad06ca0b7c29b899b083611943088b0486cb0ab415dc5250b7e155401187d90fa2117c38c82bb04310b7e156817902d6455c0d582df001a005c00c83cf2cf2106429d87190b821844492821885bf18dc156817902d6455c0d581712b961b7c0cd925d06ca4c3405382df08be1c6426d42df8fa222d4232804d0fb2184416f86d30ea11b7e01188210b8252dc311432f8dca090a192cb33035605e40b8816b055a24e424c80fb01261f4419783250dbd24e6156817902e205ac25781ab01261f441c383630dbf029c03680c5019624cc3ec861122ae00a429b83cd0dbe1d42257c7190b82124a156c101095e0ab43e8845f22b5159e29388dd1d35102e492851a83e708dc20581f3048507d61f1856680bf017c0fa85d68b6b0dec156c5b505591bb637886ed061d147626f851d07c612d229ec2cd0a7a0f8c2eb47d1882e1f4408048a991523e1249ac3e30201247e273965c8f9b0154343824a8f872084080408b81160402348c1570b5e1dfc3e691470d221f0c29288e91249247635b89dc92370f2c080417d8db205f248bc27f048523be10c800091a3146c0f548bd819645622abc557020122e698881008d7704a48a944a989521aec44a927c9167097c12548a78356003400b806d0b91222635482748b47545c2d180ed01f239ba2d1c5a31d11021e2ab8412802b021c00a4031809a015200ac031002a0932059c71f04be094204ec0b3013905560598154910f02cc48b423f816608fa442c0b3156108d60598234856b02cc15a487b8166221242bc0b3110d211e05988d087b702cc1ed475381661d4a0cfc0b3033d20ee05989e484c702cc13147af81661eba41bc0b32a8119ae059866a904b02cca034809816645023ffc0b323cd075605981d48f8702cca9647c1816653523dec0b329b91eee05990d08e8f02cc56646f381662d82366c0b317e51a7e0598ac68d1302cc5f4467d816629a22f8c0b317dd17660598b568aef02cc5fc454d81662b2227ec0b314d513ce0598b5889a702cc5fa44cd81662d6a249c0b30f8512260598bfa890302cc6014431816630421e8c0b317e10db60598a34863702cc567430181662b42178c0b313ed0bb605989fa857f02cc4d9429f81662ada13ac0b30f75086605987c0840f02cc60a4203816629c20ffc0b314e50706059899e817b02cc1b6409181662e7a044c0b300ca01c437940318062133400a961e8063183400a808704a2012c018866509f900c604386db035200c4136820304e900c600a808704a21b6c26681a9009626bc30680e51076056404881c10cb608341018031035219f414686cc80631b6c043826b066a00540808b2b08ea0f9c2d886eb011200c41f385b1053d0226059803f1ba6020c46b89e4802b133400a87150e1223bcab880e3017a1664044820f164d02f60ff8599011302cc26680150e2a1c244778087049605c407180bd032a237c59585c30a4e050c36582d121da1fcc044865106d907fe35084cd002a1c5438488df035249cc2cc85c30a46149424785850b0e06044c5874919f2498445c873707d902f62cc84cd002a1c542e1852325721c24ab88607010e09ac2a68481040e080c12581710fe601ce3698770802b4e9405e8689016602f40cd83e7099a005441086a107221c2c08085a90c2644bc3e8807303fe06d410c82ed12fa0afc180895505e210c446e85bf0a76122428242f1899a25f42cc8b2b07ce16a42d8848f0a6e0f4c484858b128a1cb439a90a705ca0cd414fc29f005e0c9c5ed429f81660a7c4f241ff81660f9c410912f02022cac266869f09e607fc003407387ce0054410912f00e61a7c0598101165613341f384f31b3a07fe2598c57005e2092039c4cd017a0e440da81ff0b0e01cc48441ff816607fc1f384cd002a02f43508613036a08ec0cd859907221c2c59585a903021a6428281d312aa0bc4247858b128a14dc29a873528fa22ca178c0b300da208489781010b0a10c4453926105e2098433e87530be10bc63a489d2817b16fc2668015104220ec0cd870b017a123c2c3857f165649cc249831b04821a9c25781010b5205c417885dd09a615dc29d806b0276043c33e83d10ee115de3998a470ee1134e0c5897d0a750bc605992730d4e25543a387f310ae0bc40c5964a87a302cc178821701ca09843a985d8817b2cac00a927309260c6c38584cd07a212244aa84d30aee162405e44d3891214a42d485990b1605c44d04493816606aca2888a5123600bc48f431ba4e6133400a88210e16125424983d307a21614218831b03565144452891c863714dc29192730d4e2554062831b02e20b4426987ad8e92274c52346df8da60442269d1430fe5005626686df00824e9438580910dbe) (q (ReplayFast.packedGroup 6 0x155408043af879e04021c7c3cd02010e263b08472870f018c34e42438356090a1b6d56d15450a6e1838aa3190e28ac8e78c8283e3089c14d41e983e207a40fb842286cb16142c38edb063d0d8e375849286771354080432f8d2a23ca196c4cf02010c963a08bd481db0c946bb80ed1b090c9607880f71c190c867418e4d01d237aa18ec2cf02790c3e37e86ef1f050c2e2be8180861316b43b1853a82ef05dc75d42c7858e57f2181c38f0d5d0bfe2bf81bb08d10bae12b838283eb105c08082eb05fe07d46de42ff87be0f946dd42eb882e0bac08042f3a88e02f2175cfa71b7e0f847d142e988ae5a8a172ce531af2395c20b893485c342d408042df899204020a0c22b028101ce32d866100e605fa166c761008a007c14581b905c10b2e493826c858b469c95392e3027d0b0600a87b318d10aae80288a901f238f211ec0f904790a7e3d782190715031e2b68a39018e2ba214cc433125e0aaa142c98503cd0a066e38f7501ea38c20bcc3d32b5505163c7876a828305040b8824a8283092c126828102f21a0c34281410b5200dc0a282988283092c2f385db0bc609344b889550d061a1434082852a2a050401185af2ade00dc10c8d64850b09343428683049603143e485e702d6098c01185af02621d2c4b2428183322184126824b0bc6179c2ed80b70d2a255414085a90b5608642f48cb28503092c2ed85e7049a1a1434185d3119605e48d280368333032c12541798bb6174c0bc815d063905e612580cb04961a042f3818b0502179c125824d0d061a140bc84e9299200da0bcc2c10ba6092c12681990bc6176c2f3898d05621a0c342868102f2006427680370b5e16aca5b417982d605e491b80c50d9626bc3ea806f050a305c2f495350b5257da142c16b02f202dc34a8d9d0c7a0a142d4821919650a160b58179246e00dcafb8cf11ac21f644e686051ab9066612686a1049a092c34186851ad600dc2f3824b049a03143e485d3050a178c2ed898d05621a0c342868109da139c365899d13d21f640ed94df053e06641628b068333076c135833529be09e40cc82c5a6da194492782750f690a7e2c1857119d6334c6908d150fc618144e64199853e0afc2a6836d03320c02142c28505831a84126428583ca093412586810bce35ac062828505820b14a6f9244858b07942ed8df911490b0634186850e961f52142c18b050309b413781db05a60b4213ec275071500b601688e284a7057414d4249866e0d0c1b64009801200fa121c2551311087e35784bb1261087613f8b4b1bb107d67d083e31f4d068e121823d01ea08da056c0ad089d061e17a909882ab1e3410c898302a9042620c8100813f170410c407b89a20402030c8d9020100ee3cc821880131bb427a86fb0969000e0018719001200ec335400980061704004405b858a07d4187400980061c4c0c3800908b21344080851d0a7a1c64375805b00c208e41244061807e19d403d81a32cf9016e0c3800308b21344080853d0e26147421a8719007e1bac10e8281059500260c380030e3200fc38986eb16d201841ec825300b60c2c21d85d704fa19d4084809f0be60694456888f225222344198ced29da1b0413d80090ef20cec2e7875b22d1016e02d830f09ea17cca55405b81de087c33b805a843f0a04142405b80b6044425a82c12d1e219410f881b226e53b419d82630b75094e16282cd062609242f9832c80c3040489784d70a7a147423a86750212018412493eb11224cb20c3c0030e3200fc38984990dd6094402a8253030e0b7c27a89c30503016c14042df80b603d423385c1050321940d1c7870a35061e1dc86eb058a0c4c26f85f30c3a19d40d18053030e207c1ec94c504b622b444783210ce62234419912b0d820cfc13d41878cea18742f986eb086a061c34d825b116e1ca4190867310661e2416f41a389be19d430e85f3058a068c2c7844305020e340c388b70e52173c33988330eee0b7e895916704f50a06162858f05e6338c26f4253859a0c2c07a860083df1ec428d41118be607ba001c7d10c4608d402680a7000649cc0d486190e3e094c8978e990aaa106cb3c8537079e056408f8111129a1cbc3674253846a49cc01f86eb086a08e41658281061e0c2c182884f04a50a0607d830306321a4c14042cb859a0c4c34982488007188c11a821700061c7c156c25f049908d611a82ad060a03dc16542ad81f603d417f4235858a204c07c82f2844b015430787cc812f1b7424b40938f620b943a940878e32086202fd47b04e901063b28274800705ac0b8817900061c543e080410c0e1c5445e40418e2a139c1d787d9046a490c11240038006010412083dc80830104249804102f205ac0cd85bf0b82021c1568623116a208402f85c4810f491404b83cf00be021c3b9846522b10106385809300820f9c922883f29bd024e3858719055a16d43118465126632ac291853707960f3c12094b705be261a020c1430082025a02fc52909ce1f64209404180be010438c816b14f649149b48023079e01942e4841308ca32ac15d84e280bf0104385871902d6147c53d924526d2025c01190e10036017c2e4400382d6024c02080030a3e14842df8a7b248a4da404b8023003610342e484930e16438402fc51b0f361152001c093012e12bc76e832500be05e40b582e900060bac1e587730826) (ReplayFast.packedGroup 6 0x3a6224ec33505f220d401a42ff8d821e1c17f4491849a1194125447b85f200d2239c3af105e0402234c77f0a350c6e193831a889f1bf425984bd094e036c0658ae5002a2b8221dc69f07ce1d1a088c67702210fa612982fb00690d761ae8034812b20bc04a43c98baa17444c7434f869e1c7c06d43a5851200d2185c56f061508f62a5827324fa157444c88a1066a469c3f8919d0946049475940918f16246cae4808f092215fc417405d8ae623e201ec23d11f500d604883c9006a00f44f88091006a01741e483a503aa11a41f38015092e0cac5d84035806a2d4a1e4c03516a60244239805c874b00d40488b5100ba0e940cd8a60874b024401a8b51007a02444f8803516a20174234801517864ba424b403d81b600f44f84035806a2f5a0c2d60f01b500d601a8185177253845314035830a27c41f48bcf07ce036c5eb8a63006a49041964035819611a41f48bcf030a0f9c06d8a63127e167c4f883c9030200d42c3815924820e921e4c09113e211a41f48bcf030a0f9c06d8a63024e044c1e487f50ff61f4c87c81490fda239413c92410aae113c5e284ad25a62bb41df851700ee553c31d810087d316c40118185887611a424e819b179e1fe406781571092032c35484c70226167c4f8854b178a12ac0c2927d0a3222541f4814900f659dc23d443b83362f3c4f880db211a226c467843a893b2ee44f8846903362f3c2a595911136233c21d80db2c7611a4333819b179e02444f8854b0ff2033cac8889b119e10ec06d84b711421fc42518895029204dc3b285ad0b021dec3be86d9261a2f1493b9295077e14ec5608937048a24641f681b7079a150a21dc46903360244375883704f210ea24bc5990f6611fa234c469012111fe19d88b888d311a45e78bdb005e036c13c89f117ae23b4239c19b14c511a65ed8bd713e2594453189f10eaa152c23488e104f242344ac8899066a21d49b9873908e611fc2cf8a0888ff1d544f8854b211a226443a93730e722384239815702861cfc0c0811313b6049497c80cf01ca12a48db8bbc88e7055c4f8859d0772464c88f814300a2044c08f89c113b511a606d81570eaa27c42d8805d0a962d4c4a0893d0a364c3492e8bc5019e12ac2d986bd0d7e49f435b8899114221d43f893732a9e128c31d85f513f21c8c49686530e7a4a4a233c32d1171113e48d82df12250e962cf8557065a11ac1d283a7005111263b285ad0e0d0e961d287650b5a04e41d7857b0a7613ac4a4443b85621e1c33d836903362f3c26087f904be1adc4f8873f0e061a5412843c588520c921cfc047076d090e492824286df21241adc15700450cc636d80da856f1aa406d42878ae2160c0c0405d979e01744f88129050e19345eb87592d4e236c5e485911772032c35483a300f611b202ec9f100ba2f3c19882b7025219341dc859d17ae48c444c927d0c7e5aca198cbcf223a2f6a15bca63179e449cb1089ee83fb032c04c405d979e01745e4853f1192298a02ecbc9179e45f4a78833f179e425444c91a710ea225c43588950a7e13840ab85a117b624f44f8863f0252492c32693f3178a2f5c07a811324361d640fe923f109217d41e2873b09e201745dc417d82fa036a0c1c1830045053e48d8412829b09cc198414b8eca0d9c4a581cf0e5e2812078c5cb00a901fe1c78412807b060c011833d04f20de442890f91872034c067883d056e21548d3885310d61904abc966d029e05342b4855f02962c8c0c182b1007a483c1b7854500fe03c4074800b176e032c1968e4d06b602f2005c449088e17f41c6800a807b16640898181016e21245db84b90892111c2fe838d007a1f1442f86a5073d0d6e5e186e7060f246c24a429b826200a41d7931c850f16c401180db098209e42ae908d11421fc419a8287016e1cfc07f80cf2bc10a1e06d812913b6044c0ab854b0696119c0c040db889e2e3414d830717aa47c41ad814301c2036c4ca8227104e0a1c36587ab126249841254307860e10ec64390dd1905113e21d8307089e31ec6438a2b067e1d742a5911d11ee1aeca07445f81ca497221dc43b089e31ec2558c630c7e0a6a21dca2b08760c1c2278c7b24fa117c5ea8171022622648d38327027e124c4c2445f8536055c424829b089e117c31f84db089e0c1c24989a688bf10ec5da829b08be1fe4067843b089e31ec31f8bc1123a20da22fc43b08be2f52233c59d11fd117e1838a2b171a113c4638c7a88b30404a99840e88ab180c4e6444f83360a6a221c42d125510ee14d84f706db066c24943259236124214dc30714560a6c1b683248867245424044238a5e571220dc57d1055044637d8110883316a448f4089827202220b1c1ad0cbd03460b180d0882f2164103436188fe072217fc3610a35009e2c8849c804b0094013415b8ae20bfa060c0c102b50f661ec84dc876b0f641da43bb87b20eea1dbc3d9076d10561ec866e8203106c080441388260402207c41502010eae1d58100881b130c080440989960402200c4010201100e201810087470e8c08043a7874e0402202c40502010fee1fd810087ef0fdc08043f587ea04021f9c3f30201101e332810087ff197408043fd8cb204021d4c3a902010e961d28100875b0eb408043e58cc604021f1c3fd02010f86204810087bb103c08043cf87fe04021e6c40d02010f2e20381008773))))) (q (q (q (ReplayFast.packedGroup 6 0x88600e816d01ba03940d6819b02e218fc10c83830452010c0984205837a088417b8284835f032c35640dd82da00740a1817101ba0a04098416d82e206bc0bd801d0a7214dc296852702ae16bc1c8824b009e17fc0b6819104960944309940b22b105b60d7824b04a2013c1c8817b003a04dc29c85370a5a149c0ab85af032221042c28365231e05b410281bc82db00d438c870b10323f340b641af803a06440b8817b1db6007409b810b0a7214dc296852702ae16bc0ba858b052e06bc0d682b1037906be0d68171033605ec76d801d0a7214dc2968527035e010c11485fe835f116c26d871900aa013c49585fe82f7007409b815702f618cc11386d682f7007429c85370a5a149c0bd81af02e20644000820505630e0c110828500860bdc2ff823100690a167428e50844339c47ba80eb1c61081611083a482f7007429c85370a5a149c1cb817b00a2110c2ff417b833605c42cf8205268605ec43b4205807e0e5c0cd8171003a04c4027804300aa116c0bdc719092500fe0c8801d83ce010c97c806302e200fcae4820b04960074086820502f6066c14283850a350a163c8803e8167001418c86f50a1500fe14280b3007d0a1697c81e700c6010cac995c902f6066c203849281674be40f380432b9205c41008376807f05c40f392f90086572417d817b050a02cc38c80632b26100c38981d724c20b6c0f282b1007e1f1c18692b7087902ce0f392f9008605ec0b880b30e162f7c13542fba5f2079c02182152b910b8e76d93e304a1079e0f382b183ae066c0bd82b1064e00d4234816685630a444838481104a457a142c36d02f50826042831a83cf05ec0b8819b25f2076611a84930e3607640f2827f0411076638c84bd000505ee0ab92f902e205d40bd800f0022010c0ec81e7044e0a1207bce631c0a03dc839428582e205ec140c04f0495079e2d782850002079c140858b052a178c9c94285aafa0a14140c233006908861d087ea83b305ec021804f0022066c0b892f902ae076412541e7806a33d417141d9835e16bc02a86a90d56036c00080e504be089c12b895b006a08cc3e58317051e33d415880d506ae12b426082a104f2134a0bdc17b25f205c40ec8035035e089c1aa828883b306bc14082fb04be0d5422e80e1130a072411081e703b2564c1ee807b08aa07b217dc1af06aa1f72140c1af050210647b482fb06aa3f4a20cc25f20ba038423c885d1f3e564c1ee807b08aa415a140c1af05ee106412f83551c623f6407082811eea564c07c81d907ba01ec7eb84558dea036a20cc2f705f206bc7ac8355821a26c20d7c1af035a1e3c01a87dd06aa0e8617c82f71eb10d560d781ad0f1e00d43f587dc82f74be4072817a85c734cc17b8d58838f1e4476a417ba5f205ec0e3822e856b3944789905d13c6415a150c9cf1c5908ce23c82f7050108be1cb89b0838f075c0ba817103364be42d784ed021a08bc0ec892d09c200d411984791fa6071c1ee8485079a0bec14e853b1ed2417c1508a22846716bc0cd92f909c200d411781d9125a08cc115825f273e0ad414082f705090ad61ee8485079a1c742bd86a711ce1362119c7dd064e0bdc3a488251fb507660ec885c845f08cc110832703c1088611080f90391076611781f882f7066c26d85e903f241440bd81d9021a08be7ea82f703c3138401a417b835e06b43c7817a83b326c497c41d782ae047c090814312c905ee3a1803482db0c9c280415b81e21aa401c4057905e114a01cc03909f60e8c0b68121023e139c078814301b6015c3e0849304ea066c3b18169083212fc3cc877f0f3642bc01a817b082a50140ad820d04221e4412582e306aa02bc46e415b83ae4a64526815a82f712fc0bd81d9140e1e447ff88030c8e0ad20ecc63703ba04ea02bc03909f6036c1d1812109ce015c31484bf1ace0764417939483b3564c9ca4057807213ec06d83a302da139c1c580db0c62015c3c884bf20e607e46b382c7053a3f5202bc0db097e401a01cc16d0242166c27780f1028610d48338877232624c41dc805708aa0764a0886d501b6124c25f906b1e8e396c831864b0c8652cc01c83a083b317740ec89a303c2173411744558b3605b48c983b920ce13bc07884350d52036c249841508aa079473684bf23de3c6222ac0db092612fc9ca4357a0e63d1c6fe907108aa3c620b6c16d01e303c4065846c81e303c41ab415b89ee38da078c15b0c4e03c428e80db041a0c3a0adc35701e206d40ad85d10b3e032c40e846f109210b4297834f0c5e18c429f84fb07760f2c29282508a7f050c612853d8bfe008a297c34f0a3a1b8c13a452984a20d3c292c25f0a0914862ab85530775147e2368017003e10b490886b28a3b147432d80f1819603c4236451d8daa0d3a187d001061e400c7be44f79b9e03a473b4109871e0ffc08444f58e26121c1ec430d8f220c32278cd191a3e1bbc69044e98e8200d2271c01501b513861af882689bf089c01a43c581ca0f12061c0c312d91376276857f0b06297c01444d784ba0932160c5570b32066c24b802f0b862a4c16e82c086430f9c344802f092e311a076c0ed0641135648d85fe89a30c9c21881ff05ba0f42267c38f0201132e02687be899317fc15944c791ae0a42261c70d26fd12f612b8250895f1f6c38e80da8957149c29b8412894704041bd82170772) (q (ReplayFast.packedGroup 6 0x25740dd81a9040a056c0cd813103ae065401c844b07b2162c1e99109022214ea01cc0c101b6008492783a3097e13ec30c805312ba06ec0d48039085210ac22880f100ae036c205892520de436c6cb83f920e100e606581a90a0a20bc01c81e682b70304010924f040a05a427d80cb0c32014c4ae81bb0352008c0bd85c302b6088c13281e7193e1412132c0c1004218640dd81a90856012c64f84528447170c0d48aef03ce10ac02541e78196485c13d858a82f7008c10281690042493c27d80c101b61864029895d0b9606ec0d48457089617042c5817b041e2bbc3ed81118e6204420bdc0cb035209443478383193e1cc449282272d7d0306010817b249e03041d1417b87ce0dba060c61900a60eec35480cb04a20f9c01080190182220c11b802281831aa406585cb004213ec12883e7002e1864029895d037606a40b480c1041e01a40328205004614ec0bd81c30856112c2058724838714ec2c583110f4a0372060c3e700a606a42828023070604c40f3836b0cd50086065861900a625740d486af03860eec49880210d5212ea010c053019618644ae81a90d5e070c1dd89310446564c065851f0476030435180db046e008c2d484bf046a056c00380210106131a11bc19104c9088e0d48053019618644ae86af03860eec49884570975084e1b582188387032c029861912ba06a435783a322de084c0e1832d0806008c24982650705070e1028053019618644ae81a90d5e0e8c8b789090426070c351822324c223f40dd823708c109ee3988970846f014c30c81a9046e1412132c19503cd08de1d1895d0e920994290819b08ce08dc073827507ea50bcac7426581b6124c07b423781b6133c0808919123609d4478422381b6172c30c81bb0352083c1e583f7040a118429d87310222249413e42058b5e08120e1c053019618644ae81a90d5e0e8c10980db0246172c0e18223041e080416681c68447036c2948cb704a2141412f830e84270e8c93080cb0c32014c4ae85cb03520f9c354807b080e0944392834f03861f3c346840b155a1cda07bc749272a03dc15082791049070e078846f085605ba0a2c89d00690446867862f0bdd02b61ad8180814f0fac28483f0813f16242678101069e246448d8422811b097c3ed404b924a09d201dcdb7007602346ea804b1b9e027c6e986f10502036a04fc04b1b9e37642e0803b0096373c38b84931bb1012e01d808d1baa36dc37b80db013e1a5c025824d014e095cb2140a78096093434b8257014e012c6cc8db71ba600ec0468dd50dee036c07c8d73042636941f780cb0942215c00a854c814f012c1268db7046e1a5c1b8825b1b95012e01d808d1baa374c33a8db70dee036c24c872101f235cc34b804b047236bc0538da50c4202b4111932d105a224417f827a815b00ec30685c6814f08e46d7860d0096029c11b862d00da09840a2847b1b9500ee6db803b1b9e03e434b8d73015a00ac487927304ca0d3a056c03b038636dc6e780f91ae61a5c6e880ad1ba60d3c14282ad047236bc08882651b490a16026844f043606dc0fe41c39b9e37446e683df06f502b66db803b1b9e03e46b98237015a0a146cc40ad9b6e00ec6e780f924e635ca01dcdd11b6e00ec05682b101b61f8437a8daf24e637546ec8d73098603ac05085c11b9a36042fb848709ea136c21a8546815b00ec6e880ad038636dc0f28dd30df6036c2f98dd90e26375430d8297077a22ec45591170c9e172c6e6838d1d9235cc11c95fb1b5e375c0d28314852f374c6db86fb01b637643898dd50cea186c2f98297125a11d436187fd11850a5e6e98675086a1a6c45b888d0d821e1c28d8dd8838717046ec40ad9b6e37446e986fb01b600ec0e180ad0e2637620e1cdb71ba61bec06d85f31bb21c4c6ea86750386374c6db823706e2372c14b8d7304a203ac12d8d80852f1bec06d8dd90e2637542f98239019636bc14b88af11865314851847512590a5e44990a48077374411b8d9900760a1402a40ad9b6e37446e986fb2a86036a01dcdb71932325c14b82b101b61bd46ea8dd9015a00dc2e0803a852f36dc14b80db05631c646ec42979ae603ac6c086f51166375204fc7151bb10236046809f1b3208dc142c171054a362a04fc08d046e08e46d78dd9013e1e8424e8dca813f0a14388809f1bb10a160468db71b9e0a1406d86fd1ba649cc6cc8297086a119413b84bf1086373214bcdb71b9e0a1406d86fd1ba6181ca49408d9b6e35cc046825104be03ac6c0408d9ae6156416d82f71b02097c1588daf033a115c13380a11b9a023414b42f79b6e03ac6b942db8e12181c21a94928563181c3849492852f372c11b823b1b5e0be444f42858e1e3762140c71b1bb108c619d80da840b16a4011416d81b6124c1c540dd8e625afa00ec01d0a6e05b40cd8205006a00fc11880dd0fae203c69a821881bb08c401f817501ba06b40b8819b02da007409b810b0a6e14b42d7829721e204c40278493050a0152118c205006a03740d6801d0a7214dc2968527050208c42ff4281807e05c40218382840b05b40728171003a04dc14082f5231e0812140c16d003a14dc2968175044203740b8819b0a72149c0d685af00aa013c2ff878302c243c4389803a844303740d6817102da007409a853701ca08841408383050b1c2c38c84948503010cac984090f05) (ReplayFast.packedGroup 6 0x100c20080ef004e08a411383a9075604d40d6825704aa0584011409d814a0e8c1d583a9004e03bc20083f3080600e4375822b0452089c09a81ad0b3a027402a80570e3200a40ad84110706574c070825b033e0ad204ec09d0482089c11584af006a06b40c18255081607ba04ec241095e089c01a809d02f609540c1c21700070c6c001409d844e08ac0d68257042e02742f786390ece1d8caec887a82f708a40d68963004502762ee809c826b06b412c825d04be120c10b8963026a1c3438986d90d9e01540cf816b02e2356c4d09146826b00d426d86e7063623ba088c24d0fb2092a036d197126201d409a8022804f00e4052840108060f6c01c824b049a1844088802702e2566a013c039049a1a54125814100da04440778499073205ec2d785ad0b56009a0bdc7d909ce184405281af08124cfc2a0406d807204440368141049a1844582800080db00e4088817b03060cd401c811102820934125826f04d64b1c3e486110fb201b44988b051dc20a94751418383060cd417c80350f1e1b1437088270072044405283cf02ba06842c08781049a092c137826b2be201343ea810f06e506ee4b48884830700e4088817b849a184464840ef814a10042018039114a02942008403007203bc01c80a508060f3c1f98401191a00ac16781e50279056e175824a8223032c22b824e81df322c68d8cd303ee324a066c4e728260a1a063d0a1284102d60438382804f15b406385910b72225c4358027088a2bc42ad8af4814b0294066892d016a03bc36880b10d4e58e4011863f0cd503c62c3815913d103be05280cd125a02d401c80550c221c6404c80470706039401140d9803a008a066c039066502d60528039066620c2059c015006a16c451e80b3005e2c32059c43b06024b342a640a5814a184422b85c1013202c42cc8051084e00e404c83b50aa601444c0911e816301340fe40a580720ccc02a804d01320edc30a855302e2447a04fc42124ce0cbc22240058166001437f86f70969022626786d280b32afc029c38b01b500e62e580530c3206ec4ae80211d32026401c927300b2101c0448725095e102410280b08113172c30c80530042026402c8407007202fc9398e99077225740dd809f014a02241f981a9004604c497c82bb0bfd022620380bf24e60ee40d4834f0046022409892f90d160aec26a40a58b520cec00a80b1069d027e2e5861900a6008404c8059080e00e405f809f03360cec00a808d01cd027e2e5861900a6008404c8059007202fc74c83b912ba06ec0d4809f07e6008c0b885ff10ce53f204fc40724e60d3c2458089880e0d3c1028171006e53f43cc854880b3027c249809f0112036c01c927300421f6c01e943100b100f601e85ec80b3027c04480db007249cc0108059014a02d401e949d20dd029637d86fd20d63a2ca4e80ef1bfd016604f80db007208e493980211f723d54737803d014a3ebc676949d09b620a46e084750fca01640c180d8816b3a340778e00813f022406d8039017e49cc0108e990c32014c04c83b912ba172c0d4809f293a022c1fb81c70b86112413a409f8b52022401c927300423a6430c805301320ee44ae81bb035202d41a7809f0202246c24640b583761864029895d00423a6404c803924e6036c04482df0b8216a43ed80b182e2123499f94fc8113036c01c80bf24e618640298021013225740dd8401196e02241e1827502d64fbc187408981b6124c803803d8972130462640398c32014c01080990b9600e401e80b1080e100424980db292602246b38d270dee35b2058c03d00720084a5281a900a618644ae8e990b9606ec0588057019a524c5a4826d04de07440e7890905261c9c8ac40b1807a00e401094a50352014c30c895d1d32015c04c85cb040a03c448486af0052044405a858502b65274058415b87721414100890d0e16168a088c22f004503c60e8808d059603364d8802281631c6401180ad846e0e0a01ec039004216a401e80898c32014c04c8e9912ba172c0dd84072b9a45640b495a8807b16a401c81a900a618644ae80211d32015c04c83b90b9606ec044833b08fe1c2c04689090d5e00a401e8585016224341008504807b0084490861900a6257404c847f033600e4385833b0d423a642d485b10772172c0dd81a90b1602b40dc83f7019a0914a4882ab115200f414e8fc301f238ba066c6a1033616a42d88955128e1cd401a84d1007a22a2056c4cf046a251c2688034811b0ebc04581d1094502262d48b4922b205a44e540658b5a3b6c0ae83111021015e00c811f0d5d00e601c80211d3218640298099077225742e581a904a2015c00b8019075e02b406d8065011a141406685c10fb609640448074811b16a406d80211d3218640298099077206ec0d48c9f0456012c1e1808c80cb005c00c8064815b101c080833b00cb02b401182370535015e12880211d321864029895d03520c0a01cc0211d321864029809912ba172c0d4808b043d00862e580530c32008401c884902ae015c045806900ca008c1dd90e310ce230202bc0cb00ae03c422b850481e300e442481570046015c06588490b0e485c060c5c10705015e01c884902ae032c18580c100421864029895d037606a40118521193e015c1dd8867223d015e1968467103a1a8c025403982d2008492783a309f6030400b861900a6))) (q (ReplayFast.packedGroup 6 0x1b4023948701320d3c1dc83f70d5a1c8c0cd8143081617fa034c59d09ce055c01c87c90b5e000c24880cb0caa21240c9819500aa116c49884fb08a201a40e1408980ea022402cc039000601b40a08059021e0134065828280b300e408881ad000601b4023948d12ba0eec141834f020e0f2c1fb80cb0d5201642d485c30096106c29d916f030101661a7804700da01640258219083616b43cd8460811301d4001806d007205043e4859d0112023406580b1290e0ee41a7929b048209b4a6f80e7002a008a046c089008e167401c87c9000601b40a083910496015c113825b005200d408c94870132023418d881882330e4401c8055000601b4354802311be042e0258aee800b0c6c0024089821e032c001806d00ea042c05881712b360ee42738039028209fc011820511be046412686ad0e2a02243b841198196089c12d83070a821e6caec410f800600e402a80ef0495042e2ce800300da00e40a0821702160934125849101620ee4203929a8217167401c84e7000601b40a081ad04b6116c06580b1060e0ffc2f780f182e205ac102959b0e5a50a2077c2410699033608794050da501d6001806d00720504076807504aa0934248809901de537c1f086ad0e4600e40a082550922000c076809907ee04441dc84e7049606ac3e4895d121224c436580cd0dca1dc4369810f0c6a0c24573851a81df00e400180ed00ea0954088806d092202641dc824b028203bc3e481712b3603c431684ce81e3139c0d585ef01e21b4c39581db0e4e248a078c1ab12621b2c0f1813305a6250a077c261000600e4076806d04aa124404c83070222139c0d58141039e074c0e885ef0f92257448489310a1a033439686d30e4e162a076c04d008e03a6125825708b501d603a81ab000601b401c895d01d2092c12b80ed0d5e019c22d40ed8072092c12b8055000601b44ae87c9035603bc0e981d1126200a448484dd07765624085845101da08141fb83cb03ce14ea077c0390496095c0018cd501d903a60b8800300da032c01c80750282566c07481d301dd03a6065800300da566c14180b1077201d401c814101d203be369818e81d318b466a84ce81c7222402c40758356000c036803902820cd403a80e303a617bc0d5800300721f240ab801d109203a4026959b0b921cbc1c940e980aa092c0c082570b3a340c22d40e380ea16bc19a81ab000601b401c81410f92055c00e88a71092038c01a80e901de17bc0f184eb261a49742a0837681df0cd431a81dd0f622ad419b8345060103a60ab88490b5e06ac2ba85810f56033402680b12b7e1cb409883b90c6e17ba071c039003a055c42485af000601b40a082270d8a059c126811104de033435685810f02064427c837280eb038c0ee81d3156a092403a803481c70cd40d5800300da00e40a085ef014a038c0e781d10ea6089c144841d051a132c12540e3866a067c20e8166814b2494288406d8c22182c1a740038006170403640758e8206ea036c0a5000610041f98403079e00e403a806d03d207942d4831d1115037e4438119082d01b603a806d014a000c19d80db05be0cb42d4840107e6100c1e780390b32066c0a0805511461f6c126854102d6089c12e82590f4600d410b857b03162ad4124813d160501d6052800309da14b4036833b01b610041f984030072015445187db049a1b2c12f825900e901b600180a5065a184419d86870072092c0528003065a166419d85a9079e01b2066d59b030102d6163879080db1f640b595f6808304e4020853a804f39946d080e91c3900464838481047e1bca004c59d02ae08dc0c04003814a0fcc1e78039004e08ac114822700da0ccc00480030c2209041749589019a0034008830b016a064429d80df0e561d1206fc7b90e660a5205ac0e708121ab2001c039014a100c20080270012095c10b825f044e00d407784af0006124a004c039004e08a411581ad014a10041f98403079e00242a195d3042e096412a80b501be18541d6802912c6038c57e810f28361ee2071c027035a08a405284030072100400495d30456085c05a80df075a00a4276861104b212bc02a85ad06661e5c24984090a81037e0d68242816b002406f80a50806013405a87b681bf009c01c80a508061004004821704b201b4174809d8a3612ba004c039066601b40138227045206b407780a508060274174828300aa002426d8edb01be096412e87130db21e4c4b1819f0652356c01b40df804e00e4199800909b601b405280ef044e027417480350802100c25780df04aa000a06fc039014a01b4199809d05d20154141861504e205c43dc83c90fe5002601c806d014a03bc01382270666027417480350802102406d80df0636002206fc0a50b5601b401c8333004e089c04e828305d2015411481ad0806096424186e70f260ca401b409d880601341d6805507061c643e6406d814a0e8c04e84db00720f3c201840101de009c114822707520eac09a81ad07e6056c2ce80f101c6015c0c080df124201b2071c0a50806100401c815b042e0e8c04e84db01b60f3c07780270452089c1d483ab026a00d40d683f30482058412d80e501c60e740cf824908922ad20b0c0a5080200e41e7840301de009c114822707520eac1d18135048212bc0d6809d02b6139c1f9827100461eec2ff415b814a0e8c04e84db0072) (q (ReplayFast.packedGroup 6 0x1b62ab840e80d3014c23640598a0e3ed202bc2f528c607fa029c03900a900fe00d804702160eea018c59f01961a8c1a3402d905e564a015cad3000100564368034800b000c01c80050026005402380ed11490056009800503ca00e40a08015005a0774018813d005500c6009800503ca005401c8141005a077c047402d8bc20794001806d007233cc452890b2822041c0168639012a0e3a016c76702790056009800503ca00e400a890b027a00e40098005002a2294001806d028205bc2758031049600b41388063071100b601c8013000a242c4528cf300060d3c036836701c60a0c04c802c806300e40098005121622946798003069e01b423287d904820264135802d87720fdc08a40158006004c1a7800503ca01b401c8141035617bc00a85350ec259fc91c893308b5005601c8003000a004c00a802d01b601b40a081ab0bde13ac0f2816d0a42248c01880a504f900c612a82d90592124429d802b01320fda016c0db03ca16a429882b9053e0b2409e4015800601b401c8141035617bc009834f000a079439186a9050602641dc802d0f7a0052016c5350ec248e408040158006004c1a786a9002a01b4141809907721c8c01c8141035617bc275800503ca14ec49183f7005606fc16482c3014a209c029851a802b000c036828301320ee401c8141035617bc2758013000a079429985370a7201c4491810105b24914099824b110626fa009c00503ca000c036803902820054009803f290e0a0c04c84e7006200b40d585ef00ae016429985130ace2cb411494e50499016627381e51bee16b466d813d0586146c40040578d6a1ccc395813d0d8d00b60f283f5080a00e40a08c8f0692343c451824d045200b4205853a805b23740f2813d005a00ea018c013000601b401f8099290e00c201fc00503ca00e401f8993082900fe01c800503ca000c036803f132619a201fc3e1006300e400a80050c5a0ff424983488027005400281e5000601b401c8013009a011c0768055021e0d2438a8154802b00e4001800503ca050c01f85a900da015c316862b0c5200c424883e70b2e195c11480db082a10141d384671112015413b84f118c217fc00a806e8063015c002800300da00e402c806907fa1c54018809880d300e40028057290e18b403480da80df09c41368229044e237405e406983ca09dc13f88e280b3521c43140578072000c00281e500da19a474a83e700ae237c14180ed0691015e00281e5000601b401c86691d2a1c54126822704fe07cc029c03507ce16c40cd84d0807f00140f2800300da00fc2f080130722228c92a866d00de343c23f403f800a0794001806d0072050401f805700a618b42f786690f66028a02bc41507ce0262029c00300da00140f28039028200fc29083e107ea014c02b896f0f66036c02c806880df118c2ca828280d30934248920680b30d9c077813d061d015e2ba879b0b85014e001806d0a4200e40a0892504d609c43ca8afd045216140358131091e039a01fc03902822494026804700aa043c4af93ed082a0e9a00ac04d0a421322004c72300a5001603a805904d6000c01f834f04824b1c01c814100da041c00482290ac609c402b800500de005403487cc802b0054391406f924a02943ca83d512621eaa00ac59d0a36154c00a838701ce01bc0598100800b01d402c826b000600fc1a7824100da4b1c13882290072050400480050f561e540348283001a1f34391851b002a039a034c00301c60d3a002c07500b209ac001803f069e01b49638271045200e40a0810700ae158c01a95890d52001406d40578482000c01c8215042e011c031888312ba24240348057021a1e44ac48a05040a11443b381e6807f00fc0b880390282000c0368059258e00fc03a826b048202c404483ff080e029406d82750c91022601f80cb000601b4acd80391d5e02c420284e50e5e09fc3b8406992ba1aba01fc00900ea016413582290ac609c4963800300da00e40a0803f00d20fd404484e70b3a0e8c1d58057005226bc03582e3011a14c431486b5019a24040b4911e811b01ac87180228113000c1f0823507ea01b401f803900aa00d404695890d521d3c073806b011215ec3d8803900aa562435480db0006222407b4089924a1ad4a34804b01110236001823500da00fc01c805506160a1c02e848f01ce003464f8283124a1ad4a348889011101a601c8055001201d402c826b045209c4001806d011a0ed403486a90c56365a046c00300da01d402c827104d608a4004803f007201542b192c702821674046830b0f56447c0c08587019a039c24785370a6a18ac3698093031d0336273806b193e501449286b50ed10236273800300a224c404c806b00de008c10286a90a76012c46f403f8a46101401f8069876a0eec3a79346807f154c011400980ea01642b1803504d609c4963800300da00e40a085af007e03840ab819b10920644034808d290e1014058800907690236424800300da0d3ca0880a50d5a146c39140699092000c036803900d20a0c1da804d008e015411a82870d5a023410b831a811b000c11a803900aa50141fa871512aa14ec044c733046501a6273859d223e060412086cb05a203341a7405980ea000c0368039028202242d7836b06be1f2402c84e70b3a01a4046810f01620654136830701e25afc2a0408d89ce) (ReplayFast.packedGroup 6 0xe423686ab12f201941e280750bba032c0148191002e00e4a6d813501f22314a8b818700420d82014c0cb01f2066c221815706de00a402181a302c6092a0d1c013002e0022014c0cb0705009601295370051036606c836e83431e8402d419f8026005c25f86471d0d039e03180e702ae564c02188be833b005c065824b04be114a0c5c0810075030e061802881f7010c00d808e81f3055c0c78848814f005c8dc40138326004c05380f9002e167c2e1852308ce12fc0cd80cb00d2181c0b586270e9e003c9ca40f9814e004c0c9801701960e440ce80f9272a018c0c5881681f309e413b84c101f603e437b87471afa398410788b2833b005c7d784bf05420f84462818b831e008a053c013002e032ca8b85a50043005c43840138316181c2cf8193002e032c01883910096004c1258021048e21dc03794db08d623144ab85790342067c282818f0565004e05380170b3e032c0ce846b0026097c22d40a7802e167c065819d08d60e640c58695032618ec03b83e1097e029c43788cd0e021adc002419d8326062c30380cb0722005c018804b0afe15e4216842900ba06740cf81a18b7e0d8a0cfc043009600b400d83e3126225fa0cec0cb002e116c0c783630b7e0aca0c5c0170315064e00b80cb00c9064600b8039047611b20c7c1950039062e065806881b7155c20940178196005a00dc6eb0035009e375802680eb1bac589406580ea036a01fc6eb007d01063758040806b019401a404b8dd6012a0c4c2f5098d060e375883082f70b0406d4173892e036a0b7c6eb09b505b60f8803482d71bac6cb41678642036a0b2c253006901ce03980da82c31bac112415d85ea0bca0adc6910069056637587cc82ab1bac0b9413d85ea10ca09dc823006904e601a816501b50346068803480f301e401a4135834e00d2017c02f01b504ce12280da825b211c01a411987da036a08bc84d01b5045642280348223265401a410f904e00d2085c76f0069041e364803482031bac33c40f78c8a00d2078c97501b503be37595f681db1bac41b40eb8dd61f7a071c96100690376375915881ab0d4401a40cd85ea518a064c6eb299503062138034817b56bc01a40b381b64c0c01a40b1901200d2057c0db2aca00d2056c6eb0ac1029637595cc814747c401a40a1a312036a04ed08f0069025e3c08034812b1dfc01a40938f66036a046c6d901b5022617a8784810f0c7c01a407b82ba00d2035c2f5051d017e375827480b71bac10c404586b200d200fc35f0069006e00d804b105d005e00b85c1002e0cb400f878b10160e44262819b001e0f9c2d480950b7a016c128819d0d560114107820b2b2600b421f89250c5e2c4a02dc017065a007c3c584c50336003c2de809510160e441f385a900b60154064820f036e00b4257825d0c5e475a02dc227002e0cb400f84c50336003c2de809510160e4422686ab00be016c2c4818880bf000c00b801f065a0e4440584c50336003c04a82270b3e11c43d4805b02d205642c4823b07ce017c03585dd012a16a46d487b480d7005c19684c50336007c007878b012a16a4417880b07ce1ba41eb853b027601ac90e405f8f16036c02f85dd0ec2365c37487912b71017e4b886290ece1e44a6c405b865a16a442480d50b7a010c016892501b9003e0319593001e039a00fc01700b6007c1f3832d082a017a035c2d5022a03540b4877080bf0cb4001821c80b7170400b402781ce017c159401f802e170400f8027044e0672013c01f002e0f9c0cd84c5065a01540ce83830d5602bc12d825701ce4db4ae9801900d61e447ae8d96803f005c1f3819b098a0cb42cf8003093206a42e085bd003e045c4e482870d56009c0da86af01b616a402d8d97070618a464f405b806a016c3238929064e10c202dc03500b6015c2638083168636fc13c848880b7016c18980f50bf1009e00f89c9006a005c196827f0346082401d401f809e005c2de832d07ce16a4001801f039a15fc013860d1b2e5014940944b22dd009e00f8251002e17041f380db0df21f6a00fc017033613140138019003e039c0608016804f005c2d481690d320354355804f00061794091401786de009c00b807b0046081400e819304c6021c1e683fb0112025400b807b011a009c1b78023040a05a400e819304c6167c04383cd07f60f7404480db081a14ec12886ab01aa06e43d195b8811308643cf86990a75021e1c1807b0425009e046808906de005c1278023003a098c0498087004d024e03d8003086a0f742498f151c3a3b8478d80a10bee151a046c36f002e01ec2cf8023040a05a400e819304c60dac12e808d04320e0c1ee84ae8113008c044836f003a098c0c981570b5e005c2cf8093011b1134046808786d6021a049c1b100a902361c183cd07f602540e140898362067200bc59f000602241ec842908e21aac0118157109200740ca808d0086564c00d83d30126021c884835f002d02566588cbd01d6349200bc019002e036c01a816308be50841b082790a01024e21487a7012e13ac40a408d8b3e000c04483d9085211c40118157109200740ca808d010e1e6c3d0812c811b008c0ab80ad1091022601180030d52045c02a804f04a2167c9a188b1003a058c0ca836b0112146c1c140898d5201543c5820f013901d6354806880e307240f686ff03f101be2b8857f08d5)))) (q (q (ReplayFast.packedGroup 6 0x2c25b823d006a2c2c01a804d19122644023804b27220092023c047006a2e42026c047006a2e44003800b0096152c17785b7112a052401a804d18aa264425b8013009e18fc633404f8ff2063c0678369026e1d94a169295166a1adc1df92d902662bf43bd877d0f5604641e6817c809b001c02582ef006a002c62a8b0b096e020411e8b1b154d012e01a800f18f9011e003800b006a003c63e8c7718aa046c4cb4035800e002c023861f001e008c0238007096e002c11e855105de16dc44c91a710ea225441e803500662e0c57c81290eb2265c93182a3057a07143c8914a806b001c00981430016011cb538035189212dc11e802515f1011e003800b001e011a01ac007064e002c86e8013028600d42a8800f05de16dcb53837f114231e419a885b0ff21d94b2780a10ffe076457c877b02f900d6003800b001e00d4023c3b3189900d6003801302ae01dc005855105de48bc2db88951132052443a91a721ca54640928519259200cc6248b83096e0aa45bc8335032e033c22f8b3518b100ceb53800b945a001c00587550f0e003c28d803500260a4450b84b721ba46dc1a98a210e72007c00e95a90531002e1488a310012001c01a8a170e9a22843f8889710d622540a480130c7e286c2108a2d096e16441b5801d120624140ab800f008e49743ff80cf01c21dd43d589dd166a4a5436580b70a2e0f1c23b8105218e03f40a98033236e002a023c007006a285c3a688a110b627840c48880807f001c1b485fb003a1dec2724035801e2892017c00718ad009e003859107a1009602284df0222025c08b401586620012009c023001f003c516819b0b62003c4d682dd1095003e00385b1004a003c00982dd18ae00bc1e84013802600bc21840139912003e00a802501ae004c0cd84e302e6024c25380831bfa003c7444025800e066c544819b03fe066c0178aab000e00542508013033605cc049808311be37f41cf849b1531005600380130336138c2d88015004a13f4540802f02f62a4c25980830126237c6fe8a8b073e561a012c4e318ce001c00a84e30b620b740b38689010600bc85480af18ad0056003819b09c616c44d281fb141d004e009819b09c62a4400985b1002a0b742718c66802b001c00984e31889004e003819b002a2a2400a819b135a009411880830026005401784990b32066c0138553058a215443c92952656000c06786b72a06048408f8035064e0d74555403586ea0cd44df4027804a0054009802f0462066c4e88a9b012602743a48f9b019a072a012c2310106004c00a802f0336009452a80930462020c00980150b32138cb0881290fea1fdc35c814910720e641cd932b0d6e109401a85532a060ec40898739055e009a01ac19b153100965548a5702524aa435c873907320e6c8338a9a802b08c41e08013005e16c406b8015161e0b74974887d101a2d04b4a8a2f0166277a00ac007002600bc1188c57002a00940c289d8802b4ba41184013800e08c40cd84e3002619f434492e905e1004e27180150b62066c0094015833608c400a88f503fd00560038231033616c443e880d0fe200d441d808305ae005201ac19b03fd00563ab9359022602dc00a40318b02160c0434029808a043a013c007006a025404e93dd02c9009600383c106560cf4097955114290086003804d076e026430a88c08037086c10a80672b25005e16e81fe802713f416e85768013023409c875f01a9001e0c980cb0026005c01f8039001212fc00d800703ea03d4172401b801200fc0658021002e00e4462804f08da1aac037803100c9002601f80cb0012008400b8039118a013c23686ab29b6165c037824712ae21dc0c881a9006216a40c9801305c2155c1bd84ab0096006c0138029037224c4100802524c209a40ae816c807f005c01080310b52064c0658199035a016402d8005008e22cc03486ab0a423094025841b109200fc1fb80710186137443f407180b600fc1d1802100b2011c00b80cb033201a43558521035a00c40c98c250096106c9278848807f008400b805b00b2011c06580690d5614846128031032600fcac9405b80b2005c0108031019611b403788c50d56010c02d8065ab26006403285530245019601085a90326005c00d8c2480b7016c00b80cb004201644628043033211b4355806f29b608a40d680310b52064c00982e10aae01fc00d802912e224c43d6893a80b70084065801700b22314021819908da1aac03794db035a00c42d481930026016c170855700fe012c00d89710186043427f873680b7004c00b81930332032c010859708d610a402c8009118a010c11484bf0f16039cac981d104e20cd402d82791cd6437c079405b8042005c00480cb118a01640cc82290b2e11ac21480e7022601dc26f819300b6153c09f96350ff613f4101867110e5016e00481931436070417680d7033d01660c980cb0026005c0ce800506f612fc05381f501d2244413c8217057d00a60148017004200c42d48193019601bc07d88c4805300842cb81930026005c23384bf0f16029c6ce8085031a26f2010c0230013008400280390012066c06c81a1056e135a010c0090196005c23682b70336016c1b582211189002606580290322005c01c94db026a01d400b8013019601940388009097e016472d8ad304ce008203ac0170026032c01480090352) (q (ReplayFast.packedGroup 6 0x1e2c183402b864e005a00fc11501ca161405184df003e07840a280c680370044aa68fa8802f00ac2d8802f002e006c01b810b040d00ae008843105ba00aa017c011086200ac16e8033005600bc3794033802210c40159683002e006c01b809b040d00ae0ff8017003618fc1034017802200cc01585b1002e10c2019c19b0057004404f8047005600dc3c8900680571224483801100661084026874d112a05241be803706d21fe403a8107013e097c01540338036081a017c01106864de43a6401b8522006c3c3851b000210c4008801b120e1d542c88023005e1bcc09488da805f006c483815724be117c067808d0911006e2188011033607540ff4011802200d2005c16902ea01c2003c143000e182402f874925023c5cae890eb267e167401d8099041a0ee4049824d009202ac00585a90f22237429d891b00fd002e3a480070c124a0404c83b90b3a00ec10680930092017c12680ab21d63c5c0a1817101020fd429e4007801616642d4800704fe00bc00a801b0352185c287933f0e9257443c880870aa643c4a26814a805f006c0038b3d00be5744043838304be12ba00dc0070125002e003800b0f560174185874906b6451a005c1430e92047c090801b0f21001e0b8874900be00bc01b80070142000c005402f8b5216640a187490f22272c27385530a060124397872b0e5a0084054800311ba11cc168402585be0c8a00ec2a71f59004e308806500b60c8a008c011002600940178033118e01bc04a811500390096008801300b2003c19f855d00650046027802500260cf402c80330aca0042009c013006500260208008800f001c01e80088143001c0c18008813f0024003816e813b001c1cf409982d6002204bc00708b1024e004800702c102362548008811300240038158810f001c0aa8008810b2bb400440818202002203fc0070a8101f6004800701dd01d6076800880e7002400380ea80e3002400380dc80df25ac004406b83660022034c47d0011019e00395ac80cb02b4004405f8012001c052405b8012001ca5d405984f20022027c0071899013624f8008809712c400440478972002201fc4c1001100ee8838008806f0d8c0044035800e0f42019c007142d009e3828008802b017c0044013800e315400a819b0012001c00a801304f2009c54488ed12ee315c2e0809c802b001c0098b750012001c0b78011189a00549868a88802b00244ac8b7b01620d02009c007001e005462b8013004e3154003800900461fe41b480ed0aa231341b1834b013a097c5694027800e2dd2009c007002a315c003819b1512004c0044015802a001c62a800904f223b4012c19b003b001c5444015800e2dd4003800f004600446268009000e3adc05180cf09524c346224011800e3152007c009000e003c00885eb0c7e008a008c009000e003c25f84990336155c00a891b0dce0014191830701b6103c21780c9003a0094008825b1cda0932012c143124900761f2860d14f60152008c0110f6100560048007095a12e43448a81141e004e13c897709d100462c28322801f002400384c10972313400484bf093216642ab805f0b85002600780090045002e1dc95028013001c0048025002a001c009800b004a152c0088739001249f444c8875004e17c49b992c900fa1b34326801d0bb1009e005802524fa226443a889710d6004c2ce84e702ae16bc00887390b22009cac681132592060432680b7077223a4a81933f0732562c01b4027801210c2012c00f0012241a00ec3b9007d004e3a480118012003c48380130016004404180090a96009c2db8899234e4a5c173922f0b1a133408983992b41004e00e800b002200242a580270b6e22540a48013261a497c067929509110076003800907a1004600380090022005625b83d08023007400a8009001e004200ac007003a002c2a58009004e16dc44c91a7112e21ac1dc944b223e0e6408993f30bb2005401c809f09e5007600485df003a12040198430803b003c1dc944b223e014408f801b933a008a004c009006a007400d80250b3a0c9c060800f0a3609fc4038ec12bf657d2004c035003a006c012859d0016003c004814304fe0c9c0c580c1018a02fc1c380d10045002601a801b0636002201ac01b001e008c01d8035008d00ee00d803b008f09fc0f5403b804a006c00e804b0b3a003c01181570302011c05f8143018a258c53d8273003a0094005800f0046050c00d827f0a3600ec0ad8083066e0ee401f8ab4809709fc11640478036245a00ec171001e008c012801b0b3a0074193813a803b00740ca800f037a00d61b5851a8037003c0118025006a0c9c00f801d003500d60ab8143001e006c090811f003a259c1b5879111a1006e00381570b5e050c2ce84e70302031405f8131003606dca7e823927464cfcae889430a8207440bc833129bd006e0ab859d030202fc062800f028200d40af804702fe01cc00d9143077223a2023c00702be00640ab859d030216bc27380470f220f6c096930d051650a40788088808f139cac983b92a060fdc05a4035828604c40718967145201ac1b58394804b001c005804b0a960bbc2db889521f201340238025006a31e409e8a990a2a55cc0a680cf0d6e02f457c4035800e002c012804b0a960bbc2db8899234e18947cd915e804b001c012803518a9009601a8c770096) (ReplayFast.packedGroup 5 0x7c3f381490702004200fc00d000a1fd43fd90f90fda007c04284e918d500ae00585b1000f26b400c8a2c800300b400a80010016003400781c91dda0a9cab480071f0d0006000802f001a3e1a000c00b0aae00bc01c800720ce1e44000802b00f60114014827f00f206dc08480f6805f0054016c4e90016003c006802b1385002e002800b001a027c00e401b80360152005c03f00163172008cb0f0021005eaac8016804f1294008402580d6005a011c069002d007e8c5801680330b74008401387360042006c059002d002e02680108013012c0084005802e00140008009064e007a002c00505be00da004c00505be008a002c009001a002401980190046246c06d803900260ab40024009802e0044019800b0012006401181710aae02dc48d804700b20c1c19286b7083e00943e180db00ee0e6401c81030fd221ac22385931532447c0038176804b004400b800b0066008c00c800902e202dc48d804700b218ec01388d3119a1fbc43a810300ee01b40338aa70e721db2006c0170022006402380330046016431d8009016e033c07f87f111aa009c35b891b001a0014036400d8022005c023805914f608447be4009802e0044023800900b23eba004c009033600da004c0170022006448d804700b2008c2cc80610012030402e8025064a50042b584388013006401185990aae246c016800d006a005c00680230b32006403085571236016400585ab0116018c048802f0a561e744d68009147a2aac06f8146805b006448d8023005a010c028806c805b0064011855702ea246c016803580da025c01c8072805b00640118557011e00b40a7801300a500b610783e50111006600880170286011c02c800b0b5600cc4d6808313a2008c6ce8a990b32139c2a988df11d60b14ac9802d10aa00641e9806306f24c84004879d01bd00ce00880470c7e066c28d81f90056007a00ec0371f5d002e00b801100b2011c00e800b006605c400dc039003638aa019c00b003a005c008804700b20c147538039003638ac06282a91efa3eb465b8b3d03e9002e00b8011003a011c02c85a70b5649cc11d8039060a345c7d08e2b1ea60e3405c80bb088210dc0d2800b1d4e1eac02e803300760ce40a882fd006a21a44dc80cf01a620141929161073604ac08e403b80ba1eac753830500f6451c76282a91f5900d600b85a702a22d0417e961a8017004400b8059008e007468c86130b56002a019c0170022011c02c8f53060a0fa47b9401d802e00440238059060a3b9c01a801d0066092a00ec011002e011c02c8ee7060a0904049801c806b004400b804700b23b9c1828055006705c41528ea6805f))) (q (ReplayFast.packedGroup 2 0x3e00580050b622a6400c8c768017066c002c00101420034004801c8003002c0cd801100160004274800d001e015c4e14001800a0044548800b0002003400785570b3216a4555802514aa005455385c3002e0fec26f8029008a00c416395528023002c2d880050032319c0158127000201dc0068023010a) (q (ReplayFast.packedGroup 1 0xc01c8d9d013a154c039817100410036008800d000a0004004800f002656da008c001001a00142cc85a90012154ca7f817102d201f400d85c1004d) (ReplayFast.packedGroup 0 0x50b62002c00380050b3200040048083001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38547 : (runProg 6 (evenMask 217) (s38547,get4 s38547 0) p38547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h76 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R Z7755 u28 28),(R u1 Z3 1)⟩,⟨Z1018,(R Z5021 u76 76),Z1018,Z1018⟩,⟨Z1875,(R Z5776 u124 124),Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R Z6880 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3708,(R Z7852 u64 64),(R u8 Z158 8)⟩,⟨(R u26 Z1258 26),Z5285,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2022,(R (R Z5868 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2708 113),(R Z7144 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4108 u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1489,(R (R Z5410 u62 62) u126 126),Z1489,Z1489⟩,⟨Z2202,Z6422,Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R Z7451 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4702 u62 62) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u80 Z1657 80),Z5694,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2323 109),(R Z6738 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),(R (R Z7648 u28 28) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,Z7776,(R u65 Z29 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5045 u62 62) u76 76) u126 126),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u45 Z1892 45),Z5795,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),(R Z6958 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1316 26),Z5306,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2053 8),Z6008,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z503 78),(R Z4337 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1517,(R (R Z5478 u22 22) u124 124),Z1517,Z1517⟩,⟨(R u107 Z2227 107),(R Z6482 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2890 u88 88),Z7492,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4928 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5716,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3246,(R Z7667 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z7792,(R u65 Z62 65)⟩,⟨Z1131,(R Z5213 u22 22),Z1131,Z1131⟩,⟨Z1961,Z5818,Z1961,Z1961⟩,⟨Z2639,Z7001,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z282 78),Z3818,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1387,(R (R Z5371 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u8 Z2069 8),Z6182,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2809 u23 23),(R (R Z7256 u28 28) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4547 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R (R Z5507 u22 22) u124 124),Z1582,Z1582⟩,⟨(R u43 Z2244 43),Z6578,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2961 26),(R Z7538 u64 64),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4951 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),Z5734,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u80 Z2481 80),(R (R Z6828 u64 64) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3315 u124 124),(R Z7690 u28 28),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7818,(R u1 Z104 1)⟩,⟨(R u87 Z1191 87),(R Z5265 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1986,(R Z5847 u124 124),Z1986,Z1986⟩,⟨Z2667,(R Z7035 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z343 87),Z3862,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1410,Z5390,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6328,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,(R Z7422 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4644 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2303 45),Z6662,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3041 107),Z7599,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z982,(R (R (R Z5000 u62 62) u76 76) u126 126),Z982,Z982⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R Z7735 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R Z7759 u28 28),(R u1 Z14 1)⟩,⟨Z1025,(R (R Z5026 u76 76) u124 124),Z1025,Z1025⟩,⟨Z1879,(R (R Z5781 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z6891 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z165,Z3719,Z165,Z165⟩,⟨Z1293,(R (R Z5290 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2035,(R (R (R Z5872 u62 62) u124 124) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2718 113),(R Z7162 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4116 u62 62) u76 76) u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1497,Z5414,Z1497,Z1497⟩,⟨(R u43 Z2212 43),Z6438,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,Z7456,Z2867,Z2867⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1670 80),(R (R Z5700 u62 62) u126 126),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 Z2327 109),(R Z6747 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3226,(R Z7653 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7780,(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R (R Z5051 u76 76) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R (R Z5800 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z6973 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1326 26),(R Z5311 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2057,Z6034,Z2057,Z2057⟩,⟨Z2776,(R Z7236 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),(R Z5484 u22 22),(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,⟨(R u107 Z2232 107),(R Z6494 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7506 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4932 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z5721,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6800,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3258,(R Z7674 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3599,Z7797,(R u65 Z66 65)⟩,⟨Z1141,Z5248,Z1141,Z1141⟩,⟨Z1967,(R (R Z5826 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2646,Z7006,Z2646,Z2646⟩⟩,⟨⟨Z292,Z3825,Z292,Z292⟩,⟨Z1391,Z5375,Z1391,Z1391⟩,⟨Z2080,Z6206,Z2080,Z2080⟩,⟨(R Z2813 u23 23),Z7263,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4570,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,Z5656,Z1591,Z1591⟩,⟨(R u43 Z2248 43),Z6588,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7560 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4960 u22 22) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1807,(R (R Z5741 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2495 49),(R Z6839 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,(R (R Z7696 u28 28) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7834,(R u65 Z118 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5269,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1990,(R Z5851 u124 124),Z1990,Z1990⟩,⟨(R Z2676 u124 124),(R Z7109 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3868,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5394 u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6350,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z7429 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4666 u62 62) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1617,Z5676,Z1617,Z1617⟩,⟨(R u45 Z2310 45),Z6694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3047 u124 124),(R Z7611 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z992,(R Z5004 u76 76),Z992,Z992⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z6856,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z7739 u28 28),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7764 u28 28),(R u65 Z21 65)⟩,⟨Z1035,(R Z5031 u76 76),Z1035,Z1035⟩,⟨Z1883,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2554 113),(R Z6900 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3741,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1302 u90 90),(R (R Z5296 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z7191,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4240,Z455,Z455⟩,⟨Z1506,(R (R Z5451 u22 22) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2218 43),(R Z6458 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2872,(R Z7460 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2331 45),Z6762,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R Z7657 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7784,(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),(R (R (R Z5056 u62 62) u76 76) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R (R Z5809 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6991 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2061,(R Z6098 u64 64),Z2061,Z2061⟩,⟨(R Z2784 u126 126),Z7240,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4506 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1559 78),(R (R (R Z5492 u22 22) u62 62) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2236 107),Z6518,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R Z7526 u28 28),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z883,(R Z4941 u76 76),Z883,Z883⟩,⟨Z1775,Z5725,Z1775,Z1775⟩,⟨Z2435,Z6809,Z2435,Z2435⟩,⟨Z3263,(R Z7678 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7807 u64 64),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z5253,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,(R (R Z5833 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2650,(R Z7015 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z304 8),Z3830,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨Z2087,Z6298,Z2087,Z2087⟩,⟨Z2818,(R Z7282 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4614 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1602,(R Z5660 u124 124),Z1602,Z1602⟩,⟨(R u43 Z2252 43),(R Z6598 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,(R Z7569 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R (R Z4964 u22 22) u62 62) u76 76) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),Z5746,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z6843 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7710,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7841 u64 64),(R u65 Z128 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5274 u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1994,Z5856,Z1994,Z1994⟩,⟨(R Z2680 u124 124),(R Z7127 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3882,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5400 u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2175,Z6378,Z2175,Z2175⟩,⟨Z2844,Z7435,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4684 u124 124),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1627,Z5682,Z1627,Z1627⟩,⟨(R u109 Z2314 109),(R Z6719 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7633 u28 28) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z999,(R (R (R Z5010 u62 62) u76 76) u126 126),Z999,Z999⟩,⟨Z1863,(R (R Z5766 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3399,(R Z7744 u28 28),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7768 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R (R Z5039 u76 76) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1887,Z5791,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z6916 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3760,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1312 26),(R (R Z5301 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,(R Z5992 u28 28),Z2049,Z2049⟩,⟨(R (R Z2756 u22 22) u62 62),Z7197,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4248 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1513,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1513,Z1513⟩,⟨(R u43 Z2223 43),(R Z6470 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R Z7478 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4921 u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1731,Z5712,Z1731,Z1731⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6783 u28 28),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3239,(R Z7663 u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7788,(R u1 Z42 1)⟩,⟨Z1127,Z5200,Z1127,Z1127⟩,⟨Z1953,Z5813,Z1953,Z1953⟩,⟨Z2626,(R Z6996 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3811,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1382 u28 28),Z5367,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u8 Z2065 8),Z6134,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2790,(R Z7250 u28 28),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z558 107),Z4538,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1575,(R (R (R Z5501 u22 22) u62 62) u126 126),Z1575,Z1575⟩,⟨(R u107 Z2240 107),(R Z6552 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,Z7534,Z2946,Z2946⟩⟩,⟨⟨Z925,(R Z4946 u76 76),Z925,Z925⟩,⟨Z1780,(R (R Z5730 u62 62) u126 126),Z1780,Z1780⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6820 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7684 u64 64) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7812,(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),Z5258,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1982,(R (R Z5841 u62 62) u126 126),Z1982,Z1982⟩,⟨Z2660,Z7025,Z2660,Z2660⟩⟩,⟨⟨(R Z326 u23 23),Z3858,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1403,Z5386,Z1403,Z1403⟩,⟨(R Z2098 u72 72),(R Z6310 u28 28),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2822 87),Z7402,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4620,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1609 87),Z5665,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6626 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u43 Z3009 43),(R Z7587 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z972,(R Z4994 u76 76),Z972,Z972⟩,⟨Z1837,(R Z5751 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7731 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3683,(R Z7847 u64 64),(R u8 Z146 8)⟩,⟨(R u8 Z1221 8),Z5281,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2017,(R (R Z5862 u62 62) u126 126),Z2017,Z2017⟩,⟨(R u49 Z2692 49),(R Z7135 u28 28),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3886,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1468,(R (R Z5406 u62 62) u126 126),Z1468,Z1468⟩,⟨Z2195,(R Z6410 u28 28),Z2195,Z2195⟩,⟨Z2852,(R Z7444 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4688 u62 62) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5689,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2319 109),Z6725,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R (R Z7644 u28 28) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1008,(R Z5016 u76 76),Z1008,Z1008⟩,⟨Z1869,(R Z5771 u124 124),Z1869,Z1869⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z7751 u28 28),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7756 u28 28),(R u1 Z4 1)⟩,⟨Z1019,(R Z5023 u76 76),Z1019,Z1019⟩,⟨Z1876,(R (R Z5777 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z6882 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3712,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1261 26),Z5287,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2025,(R (R (R Z5869 u62 62) u124 124) u126 126),Z2025,Z2025⟩,⟨(R u113 Z2712 113),Z7146,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z4113 u62 62) u76 76) u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨Z2203,Z6426,Z2203,Z2203⟩,⟨(R Z2864 u64 64),(R (R Z7452 u28 28) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4703 u62 62) u126 126),Z724,Z724⟩,⟨(R u80 Z1661 80),(R (R Z5696 u62 62) u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2324 109),Z6739,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R (R Z7649 u28 28) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7777,(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5048 u76 76) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1898 45),Z5797,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2590 49),(R Z6961 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1317 26),(R (R Z5308 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨Z2770,(R Z7226 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4338 u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1518,(R (R (R Z5479 u22 22) u62 62) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2228 107),(R Z6486 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2891 u88 88),(R Z7500 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4929 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z5717,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6794 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3248,(R Z7668 u88 88),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z7793 u64 64),(R u65 Z63 65)⟩,⟨Z1138,(R Z5218 u22 22),Z1138,Z1138⟩,⟨Z1962,Z5819,Z1962,Z1962⟩,⟨Z2640,Z7003,Z2640,Z2640⟩⟩,⟨⟨Z283,Z3820,Z283,Z283⟩,⟨Z1388,Z5372,Z1388,Z1388⟩,⟨Z2076,(R Z6186 u88 88),Z2076,Z2076⟩,⟨(R Z2810 u23 23),Z7257,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4548 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1584,(R (R (R Z5508 u22 22) u62 62) u126 126),Z1584,Z1584⟩,⟨(R u43 Z2245 43),Z6580,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2962 26),(R Z7551 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4954 u22 22) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1792 43),(R Z5735 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2482,(R Z6829 u28 28),Z2482,Z2482⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7691 u28 28),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7822 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1192 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1987,(R (R Z5848 u62 62) u126 126),Z1987,Z1987⟩,⟨Z2670,(R Z7036 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z345 87),Z3863,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1411,Z5391,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6330,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u87 Z2831 87),(R (R Z7424 u28 28) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4648,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,Z5671,Z1614,Z1614⟩,⟨(R u45 Z2306 45),Z6666,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),Z7601,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z986,(R Z5001 u76 76),Z986,Z986⟩,⟨Z1853,(R Z5758 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R Z7736 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7761 u28 28),(R u1 Z18 1)⟩,⟨Z1029,(R (R (R Z5027 u62 62) u76 76) u126 126),Z1029,Z1029⟩,⟨Z1880,Z5782,Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z6892,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3722,Z177,Z177⟩,⟨Z1296,Z5292,Z1296,Z1296⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z7166 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1498,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2213 43),Z6442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2868,Z7457,Z2868,Z2868⟩⟩,⟨⟨(R Z749 u16 16),(R Z4712 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1673 u88 88),Z5701,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 Z2328 109),(R Z6754 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3229,(R Z7654 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7781 u64 64),Z35⟩,⟨(R u87 Z1072 87),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),Z5803,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R Z6976 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1327 26),(R (R Z5312 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u8 Z2058 8),Z6050,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2779,(R (R Z7237 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),Z4470,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1547,(R (R (R Z5486 u22 22) u62 62) u126 126),Z1547,Z1547⟩,⟨(R u107 Z2233 107),Z6498,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R Z7507 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4934 u76 76) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z5722 u124 124),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3260,(R Z7675 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,Z7798,(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z5250,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,Z5828,Z1970,Z1970⟩,⟨Z2647,(R Z7008 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z293 78),Z3826,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1392,Z5376,Z1392,Z1392⟩,⟨Z2081,Z6218,Z2081,Z2081⟩,⟨Z2815,(R Z7264 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z618,(R (R Z4582 u62 62) u126 126),Z618,Z618⟩,⟨(R Z1594 u23 23),Z5657,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u43 Z2249 43),Z6590,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7563 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4961 u22 22) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),Z5742,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2499 49),(R Z6840 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,Z7697,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7836 u64 64),(R u65 Z125 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5270,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1991,(R (R Z5852 u62 62) u126 126),Z1991,Z1991⟩,⟨Z2677,(R Z7112 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5395 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6354 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7432 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4668 u62 62) u126 126),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u87 Z1618 87),(R Z5677 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2311 45),(R Z6700 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R Z7617 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z993,(R Z5007 u76 76),Z993,Z993⟩,⟨Z1860,Z5763,Z1860,Z1860⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R (R Z7740 u28 28) u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R (R Z7765 u28 28) u64 64),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R Z5032 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1884,(R Z5787 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z6907 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3756,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1304 u90 90),Z5297,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R Z5982 u88 88),Z2046,Z2046⟩,⟨Z2731,(R Z7192 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4245 u62 62) u126 126),Z459,Z459⟩,⟨Z1507,(R (R (R Z5452 u22 22) u62 62) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2219 43),(R Z6460 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2874,(R Z7467 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5706 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6763 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3236 u64 64),(R (R Z7659 u64 64) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,Z7785,(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),Z5197,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1939,Z5810,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z6992 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5358,Z1371,Z1371⟩,⟨(R u8 Z2062 8),(R Z6100 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2785 u126 126),Z7246,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4508 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5494 u22 22),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2237 107),(R Z6530 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4942 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1777,Z5727,Z1777,Z1777⟩,⟨(R Z2456 u64 64),Z6812,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3298,(R Z7679 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7808,(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R Z5255 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,Z5834,Z1976,Z1976⟩,⟨Z2651,Z7016,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z305 8),Z3831,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1397,Z5382,Z1397,Z1397⟩,⟨Z2089,(R Z6302 u88 88),Z2089,Z2089⟩,⟨Z2819,(R Z7292 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4615 u62 62) u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1603 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2269 107),(R Z6599 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),(R Z7572 u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4965 u22 22) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),(R Z5747 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z6844 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R Z7711 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R Z7842 u64 64),(R u65 Z130 65)⟩,⟨(R u8 Z1218 8),(R (R Z5275 u62 62) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1995,(R (R Z5858 u62 62) u126 126),Z1995,Z1995⟩,⟨Z2681,(R Z7128 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z363 8),Z3883,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R Z5401 u62 62) u126 126),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2176,Z6384,Z2176,Z2176⟩,⟨Z2846,Z7436,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4685 u62 62) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5683,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2315 109),(R Z6721 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7637 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1001,(R Z5011 u76 76),Z1001,Z1001⟩,⟨Z1864,Z5767,Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R Z6868 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,(R Z7745 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7770,(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5040 u62 62) u76 76) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z6940,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨(R u26 Z1313 26),Z5302,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2050,Z5994,Z2050,Z2050⟩,⟨(R Z2757 u22 22),Z7200,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u26 Z475 26),Z4274,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1514,(R Z5473 u22 22),Z1514,Z1514⟩,⟨(R u43 Z2224 43),(R Z6474 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2883,(R Z7482 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4922 u22 22) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1742,Z5713,Z1742,Z1742⟩,⟨(R u109 Z2360 109),Z6784,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3241,(R Z7664 u88 88),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,Z7789,(R u1 Z43 1)⟩,⟨Z1128,Z5203,Z1128,Z1128⟩,⟨Z1955,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1955,Z1955⟩,⟨Z2628,(R Z6998 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z260 8),Z3813,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1383 u28 28),Z5368,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2066,Z6162,Z2066,Z2066⟩,⟨Z2795,(R Z7251 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R Z559 u76 76),Z4540,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1576,(R (R Z5503 u22 22) u124 124),Z1576,Z1576⟩,⟨(R u107 Z2241 107),(R Z6562 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,Z7535,Z2949,Z2949⟩⟩,⟨⟨(R Z930 u90 90),(R Z4948 u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,Z5731,Z1781,Z1781⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6822 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7686 u64 64) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7814 u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),Z5259,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1983,Z5843,Z1983,Z1983⟩,⟨Z2661,(R Z7026 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z340 87),Z3859,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1407,(R Z5387 u124 124),Z1407,Z1407⟩,⟨(R Z2099 u72 72),(R Z6312 u28 28),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),Z7405,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4632,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,Z5666,Z1610,Z1610⟩,⟨(R u45 Z2299 45),(R Z6628 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R Z7588 u28 28),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4997 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,(R (R Z5752 u62 62) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7732 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3684,(R Z7848 u64 64),(R u8 Z148 8)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5282 u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2018,(R (R Z5864 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u49 Z2693 49),Z7139,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4056 u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨Z2196,Z6414,Z2196,Z2196⟩,⟨Z2853,(R Z7445 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4696,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5690 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2320 109),Z6729,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R (R Z7645 u28 28) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z1014 u28 28),(R (R Z5018 u76 76) u124 124),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1870,(R (R Z5772 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,(R Z7752 u28 28),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R Z7757 u28 28),(R u1 Z8 1)⟩,⟨Z1023,(R Z5024 u76 76),Z1023,Z1023⟩,⟨Z1877,Z5779,Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R Z6883 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3715,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1280,Z5288,Z1280,Z1280⟩,⟨Z2029,(R Z5870 u124 124),Z2029,Z2029⟩,⟨(R u113 Z2713 113),(R Z7151 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R (R (R Z4114 u62 62) u76 76) u126 126),Z406,Z406⟩,⟨Z1493,(R Z5412 u124 124),Z1493,Z1493⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨(R Z2865 u64 64),Z7453,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4704 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1663 80),Z5697,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u109 Z2325 109),Z6740,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),(R (R Z7650 u28 28) u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7778,(R u65 Z31 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z5049 u62 62) u76 76) u126 126),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1899 45),Z5798,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2591 49),(R Z6970 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1324 26),Z5309,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨Z2772,(R (R Z7228 u28 28) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z512,(R Z4352 u22 22),Z512,Z512⟩,⟨Z1519,(R Z5481 u22 22),Z1519,Z1519⟩,⟨(R u107 Z2229 107),(R (R Z6490 u64 64) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u88 88),(R (R Z7502 u28 28) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,Z5719,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6796 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3250,(R (R Z7672 u64 64) u88 88),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7795 u64 64),(R u65 Z64 65)⟩,⟨Z1139,(R (R (R Z5220 u22 22) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1964,(R (R Z5821 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2642,Z7004,Z2642,Z2642⟩⟩,⟨⟨(R u78 Z290 78),Z3821,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨Z2077,Z6190,Z2077,Z2077⟩,⟨(R Z2811 u23 23),Z7260,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z589 u28 28),Z4550,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1585,Z5653,Z1585,Z1585⟩,⟨(R u43 Z2246 43),Z6582,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7552,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z936,(R (R Z4955 u22 22) u76 76),Z936,Z936⟩,⟨(R u43 Z1801 43),(R (R Z5736 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2490 49),Z6833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z7693 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z7826 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1193 87),Z5267,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1988,Z5849,Z1988,Z1988⟩,⟨Z2673,(R Z7081 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z346 87),Z3864,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1412,Z5392,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6332,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),(R Z7425 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4662 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1615 87),Z5672,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2308 45),(R Z6670 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),Z7602,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z989,(R Z5002 u76 76),Z989,Z989⟩,⟨Z1856,(R (R Z5759 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,(R Z7737 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7762 u28 28) u64 64),(R u65 Z19 65)⟩,⟨Z1030,(R Z5028 u76 76),Z1030,Z1030⟩,⟨Z1881,(R Z5783 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2552 113),Z6893,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3733,Z183,Z183⟩,⟨Z1299,Z5293,Z1299,Z1299⟩,⟨Z2041,Z5972,Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z7169 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R (R Z5417 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2214 43),(R Z6446 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2869,Z7458,Z2869,Z2869⟩⟩,⟨⟨Z750,(R (R Z4716 u62 62) u126 126),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5703 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,Z6755,Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R Z7655 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7782,(R u1 Z36 1)⟩,⟨Z1076,(R (R (R (R Z5054 u62 62) u76 76) u124 124) u126 126),Z1076,Z1076⟩,⟨(R u109 Z1925 109),(R (R Z5805 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5319 u22 22),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u8 Z2059 8),Z6058,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2781 u126 126),(R Z7238 u28 28),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4493,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u78 Z1548 78),(R Z5489 u22 22),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2234 107),Z6506,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4935 u62 62) u76 76) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,(R (R Z5723 u62 62) u126 126),Z1773,Z1773⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3261,(R Z7676 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,Z7803,(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z5251,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R (R Z5830 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2648,Z7010,Z2648,Z2648⟩⟩,⟨⟨(R Z296 u72 72),Z3828,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1393,Z5377,Z1393,Z1393⟩,⟨Z2083,(R Z6232 u64 64),Z2083,Z2083⟩,⟨Z2816,(R Z7271 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4584 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1599,Z5658,Z1599,Z1599⟩,⟨(R u43 Z2250 43),Z6594,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7566 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z960,(R (R Z4962 u22 22) u76 76),Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5744 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2500 49),(R Z6841 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3321,Z7703,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,Z7837,(R u65 Z126 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5272,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1992,(R Z5854 u124 124),Z1992,Z1992⟩,⟨(R Z2678 u124 124),(R Z7113 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3880,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5398,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R (R Z7433 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4676,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1621,(R (R Z5678 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u45 Z2312 45),(R Z6708 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7622 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z995,(R Z5008 u76 76),Z995,Z995⟩,⟨Z1861,Z5764,Z1861,Z1861⟩,⟨(R u113 Z2520 113),Z6858,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3395,(R Z7742 u28 28),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7766 u28 28),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),(R (R Z5033 u76 76) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1885,(R (R Z5788 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2556 113),Z6911,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3758,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1305 u90 90),Z5298,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2047,(R Z5984 u88 88),Z2047,Z2047⟩,⟨Z2734,Z7193,Z2734,Z2734⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4246 u62 62) u126 126),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1509,(R (R Z5461 u22 22) u124 124),Z1509,Z1509⟩,⟨(R u43 Z2221 43),(R Z6466 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,(R Z7473 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4730 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5707 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),Z6779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R Z7661 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R Z7786 u64 64),(R u1 Z40 1)⟩,⟨Z1093,Z5198,Z1093,Z1093⟩,⟨Z1943,(R Z5811 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6993 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨Z1377,(R (R Z5361 u62 62) u126 126),Z1377,Z1377⟩,⟨Z2063,Z6102,Z2063,Z2063⟩,⟨(R Z2786 u126 126),(R Z7247 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4518,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z5495 u22 22),Z1572,Z1572⟩,⟨(R u107 Z2238 107),(R Z6532 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),Z7532,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z921,(R Z4943 u76 76),Z921,Z921⟩,⟨Z1778,Z5728,Z1778,Z1778⟩,⟨(R Z2457 u16 16),(R Z6817 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3299,(R (R Z7681 u64 64) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z87,Z3616,Z7809,Z87⟩,⟨(R u87 Z1185 87),(R (R Z5256 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1979,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1979,Z1979⟩,⟨Z2653,(R Z7021 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z307 8),Z3832,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1398,Z5384,Z1398,Z1398⟩,⟨Z2092,(R Z6304 u88 88),Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R Z7399 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z4616 u62 62) u126 126),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1605,Z5662,Z1605,Z1605⟩,⟨(R u107 Z2270 107),(R Z6600 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R (R Z7577 u64 64) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z970,(R Z4991 u76 76),Z970,Z970⟩,⟨(R u107 Z1830 107),(R (R Z5748 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),(R Z6845 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R Z7722 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z7843,Z139⟩,⟨Z1219,Z5276,Z1219,Z1219⟩,⟨Z1996,Z5859,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R Z7129 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3884,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1466,Z5402,Z1466,Z1466⟩,⟨Z2177,(R Z6402 u88 88),Z2177,Z2177⟩,⟨Z2847,Z7442,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4686 u62 62) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5685 u62 62) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2316 109),Z6722,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R Z7642 u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z1002,(R Z5012 u76 76),Z1002,Z1002⟩,⟨Z1866,Z5769,Z1866,Z1866⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R (R Z7747 u28 28) u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z7771,(R u65 Z27 65)⟩,⟨Z1042,(R Z5042 u76 76),Z1042,Z1042⟩,⟨Z1889,(R Z5793 u124 124),Z1889,Z1889⟩,⟨(R u49 Z2579 49),(R Z6945 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1314 26),(R Z5304 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2051,Z5996,Z2051,Z2051⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7201 u64 64),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4306 u62 62) u126 126),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1515,(R Z5474 u22 22),Z1515,Z1515⟩,⟨(R u43 Z2225 43),(R Z6476 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u88 88),(R Z7488 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4926 u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1754,(R Z5714 u124 124),Z1754,Z1754⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6787,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3242,(R Z7665 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7790 u64 64),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5206 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1959,(R Z5815 u124 124),Z1959,Z1959⟩,⟨Z2633,(R Z6999 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3816,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1384 u28 28),Z5369,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u8 Z2067 8),(R Z6166 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2801,(R Z7253 u28 28),Z2801,Z2801⟩⟩,⟨⟨Z567,(R (R Z4545 u62 62) u126 126),Z567,Z567⟩,⟨Z1578,(R (R (R Z5504 u22 22) u62 62) u126 126),Z1578,Z1578⟩,⟨Z2242,(R (R Z6566 u28 28) u64 64),Z2242,Z2242⟩,⟨(R u26 Z2950 26),Z7536,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4949 u76 76) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨(R u80 Z2479 80),(R Z6823 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7687 u64 64) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7816 u64 64),(R u1 Z92 1)⟩,⟨(R u87 Z1189 87),Z5263,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1984,(R (R Z5845 u62 62) u126 126),Z1984,Z1984⟩,⟨Z2664,(R Z7030 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z341,Z3860,Z341,Z341⟩,⟨Z1408,(R (R Z5388 u62 62) u126 126),Z1408,Z1408⟩,⟨(R Z2100 u72 72),Z6314,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,Z7406,Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4636,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z5667,Z1611,Z1611⟩,⟨(R u45 Z2300 45),Z6630,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7595 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4998 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1847,Z5753,Z1847,Z1847⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z7733 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z150,Z3688,(R Z7850 u64 64),Z150⟩,⟨Z1254,(R (R Z5283 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2020,(R (R (R Z5866 u62 62) u124 124) u126 126),Z2020,Z2020⟩,⟨(R u49 Z2694 49),Z7140,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4092 u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1475,Z5408,Z1475,Z1475⟩,⟨Z2197,Z6416,Z2197,Z2197⟩,⟨Z2856,(R Z7447 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z714 78),(R Z4698 u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1652,(R (R Z5691 u62 62) u126 126),Z1652,Z1652⟩,⟨(R u109 Z2321 109),(R Z6730 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),(R (R Z7646 u28 28) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1015 u28 28),(R (R (R Z5019 u62 62) u76 76) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1873,Z5773,Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,(R (R Z7753 u28 28) u64 64),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R (R Z7758 u28 28) u64 64),(R u1 Z11 1)⟩,⟨Z1024,(R Z5025 u76 76),Z1024,Z1024⟩,⟨Z1878,(R Z5780 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R Z6889 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1292,(R Z5289 u124 124),Z1292,Z1292⟩,⟨Z2032,(R (R Z5871 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4115 u62 62) u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,(R (R Z5413 u62 62) u126 126),Z1494,Z1494⟩,⟨Z2206,Z6434,Z2206,Z2206⟩,⟨(R Z2866 u64 64),Z7455,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1667 80),(R Z5699 u124 124),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R (R Z7651 u28 28) u64 64) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7779,(R u65 Z32 65)⟩,⟨(R u87 Z1070 87),(R Z5050 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1905 45),(R Z5799 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),(R (R Z6972 u28 28) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1325 26),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u8 Z2056 8),(R Z6026 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2773,(R Z7232 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1520 26),(R Z5483 u22 22),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2230 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,(R Z7503 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4931 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6797,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3252,(R Z7673 u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7796 u64 64),(R u65 Z65 65)⟩,⟨Z1140,Z5247,Z1140,Z1140⟩,⟨Z1965,Z5822,Z1965,Z1965⟩,⟨Z2645,Z7005,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z291 78),Z3824,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1390,Z5374,Z1390,Z1390⟩,⟨Z2078,Z6198,Z2078,Z2078⟩,⟨(R Z2812 u23 23),Z7261,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4556,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,Z5654,Z1588,Z1588⟩,⟨(R u43 Z2247 43),Z6586,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7556 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4957 u22 22) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1802 43),Z5738,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2491 49),(R Z6838 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,(R Z7695 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7833,(R u65 Z117 65)⟩,⟨(R u87 Z1194 87),Z5268,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1989,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1989,Z1989⟩,⟨(R Z2675 u124 124),(R (R Z7108 u28 28) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1444,Z5393,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7428 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4664 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1616 87),Z5675,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2309 45),(R Z6672 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R Z7604 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z990,(R Z5003 u76 76),Z990,Z990⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z6855 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z7738 u28 28),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7763 u28 28),(R u65 Z20 65)⟩,⟨Z1031,(R Z5029 u76 76),Z1031,Z1031⟩,⟨Z1882,(R (R Z5784 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2553 113),Z6895,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3735,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),Z5294,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2043,Z5976,Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z7172 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4236,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z5450 u22 22),Z1503,Z1503⟩,⟨(R u43 Z2216 43),(R (R Z6456 u28 28) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2871,Z7459,Z2871,Z2871⟩⟩,⟨⟨(R u80 Z752 80),Z4720,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5704,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),Z6758,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7656 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7783,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5055 u76 76) u124 124),Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z5807,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z6982 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R (R Z5325 u22 22) u62 62) u126 126),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2060,Z6094,Z2060,Z2060⟩,⟨(R Z2782 u126 126),Z7239,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4496,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1553 78),(R (R Z5491 u22 22) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2235 107),Z6510,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R Z7522 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5724,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6808 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3262,(R (R Z7677 u64 64) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7806,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5252,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,Z5831,Z1973,Z1973⟩,⟨Z2649,Z7014,Z2649,Z2649⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1394,(R (R Z5380 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2086,Z6296,Z2086,Z2086⟩,⟨(R u87 Z2817 87),Z7281,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4613 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1600 87),Z5659,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2251 43),(R Z6597 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7568 u28 28) u88 88),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4963 u22 22) u76 76) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1819 107),(R (R Z5745 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z6842 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R Z7704 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7839 u64 64),(R u65 Z127 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5273,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1993,(R (R Z5855 u62 62) u126 126),Z1993,Z1993⟩,⟨(R Z2679 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3881,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5399,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨Z2155,Z6366,Z2155,Z2155⟩,⟨Z2843,(R Z7434 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z703 78),Z4680,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1625,Z5680,Z1625,Z1625⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7632 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z996,(R (R Z5009 u76 76) u124 124),Z996,Z996⟩,⟨Z1862,(R Z5765 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R Z6862 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,(R Z7743 u28 28),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7767 u28 28) u64 64),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5034 u62 62) u76 76) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1886,Z5789,Z1886,Z1886⟩,⟨(R u113 Z2557 113),Z6915,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3759,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1306,(R Z5300 u124 124),Z1306,Z1306⟩,⟨Z2048,(R Z5990 u28 28),Z2048,Z2048⟩,⟨Z2737,Z7194,Z2737,Z2737⟩⟩,⟨⟨Z463,(R (R Z4247 u62 62) u126 126),Z463,Z463⟩,⟨Z1510,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1510,Z1510⟩,⟨(R u43 Z2222 43),(R Z6469 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z7474,Z2878,Z2878⟩⟩,⟨⟨Z776,(R (R Z4732 u62 62) u126 126),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5709,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6781 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3238,(R Z7662 u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7787,(R u1 Z41 1)⟩,⟨Z1126,Z5199,Z1126,Z1126⟩,⟨Z1950,(R (R Z5812 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z6995 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R Z1381 u28 28),Z5363,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u8 Z2064 8),Z6118,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2787,(R Z7248 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z4534,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,(R (R (R Z5497 u22 22) u62 62) u126 126),Z1573,Z1573⟩,⟨(R u107 Z2239 107),(R Z6538 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,Z7533,Z2942,Z2942⟩⟩,⟨⟨Z922,(R Z4944 u76 76),Z922,Z922⟩,⟨Z1779,(R Z5729 u124 124),Z1779,Z1779⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6819 u28 28) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3310,(R Z7682 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7811 u64 64),Z88⟩,⟨(R u87 Z1186 87),Z5257,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1981,(R (R Z5837 u62 62) u126 126),Z1981,Z1981⟩,⟨Z2654,Z7022,Z2654,Z2654⟩⟩,⟨⟨(R u8 Z309 8),Z3854,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1399,Z5385,Z1399,Z1399⟩,⟨(R Z2097 u72 72),Z6306,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2821,(R Z7401 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4618,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1607 87),Z5664,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2273 107),Z6606,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3007 43),(R Z7578 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z971,(R Z4993 u76 76),Z971,Z971⟩,⟨Z1833,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6846 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7726 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7845 u64 64),Z141⟩,⟨(R u8 Z1220 8),Z5280,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2008,(R (R (R Z5860 u62 62) u124 124) u126 126),Z2008,Z2008⟩,⟨(R u49 Z2688 49),(R Z7131 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3885,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1467,Z5404,Z1467,Z1467⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,⟨Z2850,(R Z7443 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4687 u62 62) u126 126),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5688,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),Z6723,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),(R (R Z7643 u28 28) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1005,(R Z5013 u76 76),Z1005,Z1005⟩,⟨Z1867,Z5770,Z1867,Z1867⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,(R Z7749 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7775 u64 64),(R u65 Z28 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5044 u76 76) u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1890,(R (R Z5794 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2587 49),Z6950,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3763,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1315 26),(R (R Z5305 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z2763,(R Z7214 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z492 78),Z4310,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1516,(R Z5476 u22 22),Z1516,Z1516⟩,⟨(R u107 Z2226 107),(R Z6478 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2889 u88 88),Z7490,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4927 u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1755,(R (R Z5715 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6788,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3244,(R (R Z7666 u64 64) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7791,(R u1 Z45 1)⟩,⟨Z1130,Z5207,Z1130,Z1130⟩,⟨Z1960,(R (R Z5816 u62 62) u126 126),Z1960,Z1960⟩,⟨Z2636,(R (R Z7000 u28 28) u64 64),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z281 78),Z3817,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1385 u28 28),(R Z5370 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u8 Z2068 8),Z6174,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2804,(R Z7255 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4546 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1579,(R (R (R (R Z5506 u22 22) u62 62) u124 124) u126 126),Z1579,Z1579⟩,⟨(R u43 Z2243 43),Z6574,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,Z7537,Z2960,Z2960⟩⟩,⟨⟨Z932,(R (R (R Z4950 u62 62) u76 76) u126 126),Z932,Z932⟩,⟨Z1784,Z5733,Z1784,Z1784⟩,⟨(R u80 Z2480 80),(R Z6824 u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3314 u126 126),(R Z7688 u28 28),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R Z7817 u64 64),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z5264,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1985,Z5846,Z1985,Z1985⟩,⟨Z2666,(R Z7033 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z342 87),Z3861,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1409,Z5389,Z1409,Z1409⟩,⟨(R Z2101 u72 72),Z6326,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2828 87),(R Z7410 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4642 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),(R Z5669 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2301 45),Z6646,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R (R Z7596 u28 28) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4999 u76 76) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1849,Z5756,Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z7734 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3707,(R Z7851 u64 64),(R u8 Z152 8)⟩,⟨(R u26 Z1255 26),Z5284,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2021,(R Z5867 u124 124),Z2021,Z2021⟩,⟨(R u49 Z2700 49),Z7141,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4104 u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1477,(R Z5409 u124 124),Z1477,Z1477⟩,⟨Z2201,Z6418,Z2201,Z2201⟩,⟨Z2859,(R Z7448 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4701 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u80 Z1654 80),Z5693,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 Z2322 109),(R Z6736 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),(R (R Z7647 u28 28) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1017,(R Z5020 u76 76),Z1017,Z1017⟩,⟨Z1874,Z5775,Z1874,Z1874⟩,⟨(R u49 Z2529 49),(R Z6877 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,(R Z7754 u28 28),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38547 ok38547)
