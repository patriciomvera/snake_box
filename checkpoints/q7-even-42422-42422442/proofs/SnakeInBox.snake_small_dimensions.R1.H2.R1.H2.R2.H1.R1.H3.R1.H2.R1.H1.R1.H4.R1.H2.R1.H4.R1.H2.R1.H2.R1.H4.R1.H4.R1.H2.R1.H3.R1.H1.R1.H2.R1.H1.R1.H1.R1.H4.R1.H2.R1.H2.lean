import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23069 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087637548) (lf 155655) (lf 155655)) (node (lf 101716705222823) (lf 116010289004552) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893214411) (lf 1062947380406353970) (lf 13893214411) (lf 13893214411)) (lf 16846250155)) (node (node (lf 92919001391241) (lf 711647914283483152) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833297) (lf 1044931879700856840) (lf 132503030833297) (lf 132503030833297)) (lf 114912858317001) (lf 1675407238955417700)) (node (node (lf 11879456905) (lf 102265185058846) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124558541550600218) (lf 130852890460196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101272265) (lf 3358995)) (node (node (lf 1269909) (lf 113262180548666) (lf 1269909) (lf 1269909)) (node (lf 9445602264933595545776) (lf 17181769832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1990851) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 116011631509572) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906480331) (lf 1062963873080770640) (lf 15906480331) (lf 15906480331)) (lf 1080994218401956012)) (node (node (lf 13624270987) (lf 9664692240) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 93468018163726) (lf 133603213631667) (lf 133603213631667)) (lf 132506252353681) (lf 140753864818872)) (node (node (lf 1243039678253408260) (lf 8264979101420431556638) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 68723839311931) (lf 104465013653546) (lf 68723839311931) (lf 68723839311931)) (lf 2056413) (lf 3326245)) (node (node (lf 104464276209814) (lf 131954818023496) (lf 104464276209814) (lf 104464276209814)) (node (lf 117111747322053) (lf 1044931881579905060) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3539313))) (node (node (node (lf 13221798021) (lf 100066497888310) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 7674485120582419595272) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 8560226102284798001212) (lf 131405666967755) (lf 131405666967755)) (lf 62129856913489)) (node (node (lf 1140973579) (lf 6862900447727854010392) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957927) (lf 801737500225060878) (lf 101717107957927) (lf 101717107957927)) (lf 102762974726248130400632852) (lf 14020088513050138345532)) (node (node (lf 10671546515) (lf 11275305000) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 15973351534) (lf 34638576148511) (lf 34638576148511)) (lf 1843421) (lf 3506497)) (node (node (lf 125905692598437) (lf 16107143280) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 936845490657034278) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 1080973874818842696) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 792723703497785352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 927828394321764486) (lf 7379535382582227583000) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953526455) (lf 127553281785876) (lf 12953526455) (lf 12953526455)) (lf 1777815) (lf 17248952513)) (node (node (lf 972878684850667668) (lf 131952938975276) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047702584) (lf 127555966140476) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140752589652176) (lf 3490127)) (node (node (lf 1035927981061849222) (lf 8265069192104676802624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 936845490925469738) (lf 119311039013061) (lf 119311039013061)) (lf 15638241449) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 107213927448620) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 14161362986) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 882808892869345340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930667)) (node (node (lf 6198790635083801870468) (lf 8855193839290336739344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607889) (lf 1153022668803866632) (lf 132504104607889) (lf 132504104607889)) (lf 123709085573321) (lf 16443662549)) (node (node (lf 1204243) (lf 113260301500446) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 11812519974) (lf 105015911276699) (lf 105015911276699)) (lf 14564270233) (lf 3375385)) (node (node (lf 1810581) (lf 12483264570) (lf 1810581) (lf 1810581)) (node (lf 1153027620096901296) (lf 17181868148) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1876069) (lf 3178857))) (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 17181597872) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 1071984266475061352) (lf 15906513101) (lf 15906513101)) (lf 7584211051)) (node (node (lf 11611021451) (lf 7527136352371890192400) (lf 11611021451) (lf 11611021451)) (node (lf 1089973376418857106) (lf 114358739402766) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8855446076609772716176) (lf 2056315)) (node (node (lf 14295441557) (lf 864777998195752990) (lf 14295441557) (lf 14295441557)) (node (lf 12953559227) (lf 129753781469226) (lf 12953559227) (lf 12953559227)) (lf 1728667) (lf 3522863)) (node (node (lf 303139) (lf 123158993305676) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1153022670682914852) (lf 125908377247941) (lf 125908377247941)) (lf 15906676901) (lf 3309941))) (node (node (node (lf 10134560903) (lf 954865386523361338) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 90169080578056) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 8781713131959281877052) (lf 131405532717199) (lf 131405532717199)) (lf 1657386792662138960)) (node (node (lf 2080497671) (lf 94568200896536) (lf 2080497671) (lf 2080497671)) (node (lf 855785096552530070) (lf 7231970431693979353102) (lf 855785096552530070) (lf 855785096552530070)) (lf 8117540287063797563540) (lf 17249034431)) (node (node (lf 12282159239) (lf 8265006128515753967656) (lf 12282159239) (lf 12282159239)) (node (lf 106115691405471) (lf 104465550524466) (lf 106115691405471) (lf 106115691405471)) (lf 794719) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 7527136373262611120182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1153022670817132582) (lf 1646665) (lf 1646665)) (lf 13282160193960349040680) (lf 878301992559493136))) (node (node (node (lf 79791760533807327459983364) (lf 1008919579315667022) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228210703) (lf 1153011673687425032) (lf 4228210703) (lf 4228210703)) (lf 62127843434513) (lf 9445818464107210014928)) (node (node (lf 149534722342920) (lf 864774699660869656) (lf 149534722342920) (lf 149534722342920)) (node (lf 12953526441) (lf 1062946279015677972) (lf 12953526441) (lf 12953526441)) (lf 118761350283414) (lf 3162371)) (node (node (lf 2080595987) (lf 102266795671606) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 114361960628286) (lf 175926223028280) (lf 175926223028280)) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 57727112241189) (lf 8265060189303468556360) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 140749300908074) (lf 128107668971721) (lf 128107668971721)) (lf 132506789159081) (lf 918841536971112478)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 15839420524) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 1071960077219250236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 59930162339885)) (node (node (lf 7379454317793767399558) (lf 102264245534736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1080969475564863632) (lf 8707709954294892953608) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 132505178595473) (lf 17248985273)) (node (node (lf 12013707411) (lf 10604216350) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 129753513033766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 761883) (lf 3408159)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 6936741473815424745508) (lf 1630403) (lf 1630403)) (lf 7852630117) (lf 3260781))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498123) (lf 6124958618387998687240) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854109071898132676) (lf 1153035865762168882) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194343)) (node (node (lf 1417361) (lf 900799098633388048) (lf 1417361) (lf 1417361)) (node (lf 31339772796967) (lf 17181032462) (lf 31339772796967) (lf 31339772796967)) (lf 1745107) (lf 2056427)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 11946819634) (lf 1564735) (lf 1564735)) (lf 1126020867216195738) (lf 3391803)) (node (node (lf 1351843) (lf 123159127523406) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 8781713118765142343716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3219847))) (node (node (node (lf 11208351879) (lf 900827140743299136) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 103363220307976) (lf 15906218155) (lf 15906218155)) (node (lf 1071971074416623758) (lf 1153051260938453072) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192074449)) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 8707800029585975410702) (lf 1515577) (lf 1515577)) (lf 729159) (lf 17181917374)) (node (node (lf 10330428896601853558792) (lf 918826691282436136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 107764488110136) (lf 12953575583) (lf 12953575583)) (lf 12986944728738600517712) (lf 3293511)) (node (node (lf 3691323431) (lf 918834387863830582) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 1153025969352065062) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960214593576) (lf 878294296514854936))) (node (node (node (lf 92918464454791) (lf 1080987068958376032) (lf 92918464454791) (lf 92918464454791)) (node (lf 1360121175145234446) (lf 792727002032717832) (lf 1360121175145234446) (lf 1360121175145234446)) (lf 62128917192781) (lf 7852679219)) (node (node (lf 1225023080250851336) (lf 8265069170114444247064) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1531963) (lf 97867541135396) (lf 1531963) (lf 1531963)) (lf 5973385241) (lf 3514795)) (node (node (lf 1269907) (lf 113261912113206) (lf 1269907) (lf 1269907)) (node (lf 141300197744829) (lf 127556503011396) (lf 141300197744829) (lf 141300197744829)) (lf 1876163) (lf 3473751)) (node (node (lf 31338833158153) (lf 8855446071655795523656) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 7674692304856976687146) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763) (lf 11275624488)))) (node (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 101716705222793) (lf 116010289250342) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124504285802504260) (lf 140750240481342) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507057823917)) (node (node (lf 1269899) (lf 113259361976336) (lf 1269899) (lf 1269899)) (node (lf 63225610002451) (lf 1153035862943596552) (lf 63225610002451) (lf 63225610002451)) (lf 123709085556881) (lf 17248886969)) (node (node (lf 46730922074131) (lf 819742001921966110) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224218816401005428890) (lf 11812552746) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1007643) (lf 3522847)) (node (node (lf 10551960982613777367054) (lf 112163608428616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412128261) (lf 846773497975242788) (lf 46734412128261) (lf 46734412128261)) (lf 7852564517) (lf 3408241))) (node (node (node (lf 1351813) (lf 878304194132918326) (lf 1351813) (lf 1351813)) (node (lf 8633913990596238000266) (lf 6789041405042750504968) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 7674701321951836094524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1080995317913796814)) (node (node (lf 1679493) (lf 8265069165716397735952) (lf 1679493) (lf 1679493)) (node (lf 93694038668630720082395158) (lf 7674593210272011567118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1744981) (lf 68727329366077)) (node (node (lf 10268893331) (lf 112161460944936) (lf 10268893331) (lf 10268893331)) (node (lf 4362592311) (lf 13154779204) (lf 4362592311) (lf 4362592311)) (lf 6241820749) (lf 3375425)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 801737501835673638) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 918844288233209928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 129751499767816) (lf 130304812916909) (lf 130304812916909)) (lf 53331750412365) (lf 141303419347177)) (node (node (lf 711647915559436422) (lf 116558433779736) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953443865) (lf 91269397528596) (lf 35737953443865) (lf 35737953443865)) (lf 974871) (lf 2105585)) (node (node (lf 10330573028832560971784) (lf 105564659515436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292319) (lf 17181376568) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315920) (lf 3359055)) (node (node (lf 819747502366670982) (lf 954865383906115642) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485861384) (lf 828759099868381226) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 128108608430249) (lf 900827138058944536))) (node (node (node (lf 84122371432581) (lf 6346364587667236257808) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390276241) (lf 846773496096194568) (lf 97318390276241) (lf 97318390276241)) (lf 53331750363153) (lf 1126034063570387122)) (node (node (lf 14026940559) (lf 7084306415907579953182) (lf 14026940559) (lf 14026940559)) (node (lf 33539064487979) (lf 107763145932836) (lf 33539064487979) (lf 33539064487979)) (lf 15101272277) (lf 3375377)) (node (node (lf 10671579275) (lf 12214829110) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171377) (lf 130855843250256) (lf 106115557171377) (lf 106115557171377)) (lf 1892547) (lf 3408225)) (node (node (lf 97318121824421) (lf 1008918475039309900) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 8707800044979138199594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 1008913530189774888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827139401121836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 140751649439752) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 1044936280431722552) (lf 15772262603) (lf 15772262603)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 92368640737296) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751733905) (lf 1062946278210371592) (lf 106114751733905) (lf 106114751733905)) (lf 123709085573325) (lf 1675403390463279188)) (node (node (lf 14026940553) (lf 105563719991326) (lf 14026940553) (lf 14026940553)) (node (lf 138001528627387) (lf 134151425392676) (lf 138001528627387) (lf 138001528627387)) (lf 1843417) (lf 3178773)) (node (node (lf 12684845205) (lf 116560715481146) (lf 12684845205) (lf 12684845205)) (node (lf 1153027620231151800) (lf 134156257230956) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990819) (lf 3539297))) (node (node (node (lf 1409359877) (lf 13825761358) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 116012436815952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323589) (lf 1071971072335528016) (lf 130306155323589) (lf 130306155323589)) (lf 1067481769849749676)) (node (node (lf 11476885643) (lf 6863008529720864587792) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 11812323342) (lf 837769598262853778) (lf 837769598262853778)) (lf 8855446076609906966728) (lf 140753864687800)) (node (node (lf 10268876947) (lf 837756400431480862) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 107763548586026) (lf 68723570860077) (lf 68723570860077)) (lf 1810587) (lf 3162407)) (node (node (lf 104464276209806) (lf 13422788680) (lf 104464276209806) (lf 104464276209806)) (node (lf 125908377215173) (lf 1062946280089419812) (lf 125908377215173) (lf 125908377215173)) (lf 15638241445) (lf 3195253))) (node (node (node (lf 1006706695) (lf 878307492936286266) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 8781289765007005958152) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 8707800054874742849596) (lf 114912858267791) (lf 114912858267791)) (lf 62129722695761)) (node (node (lf 2080514063) (lf 7084261376612771282968) (lf 2080514063) (lf 2080514063)) (node (lf 105015777091751) (lf 828759097989333006) (lf 105015777091751) (lf 105015777091751)) (lf 134704738771141) (lf 114852565098911132447113276)) (node (node (lf 12282159251) (lf 6863008542915004121128) (lf 12282159251) (lf 12282159251)) (node (lf 4228341791) (lf 16376004724) (lf 4228341791) (lf 4228341791)) (lf 14832804045) (lf 3522881)) (node (node (lf 125905692565637) (lf 7084387493895012302902) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 1044931881714122790) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 927853686511222860) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228210727) (lf 6789140484234552836104) (lf 4228210727) (lf 4228210727)) (lf 44535523123217) (lf 141303419314353)) (node (node (lf 927828394254614662) (lf 7822257240352062128152) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107875993) (lf 129752305074196) (lf 101717107875993) (lf 101717107875993)) (lf 1728711) (lf 17248952545)) (node (node (lf 7969822186296669536392) (lf 11543740460) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 129754989428796) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140752589619408) (lf 3539279)) (node (node (lf 1384489) (lf 954868682440998976) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 1044931881982558250) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 13087522846)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 1728688) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 936852088397889596) (lf 1679437) (lf 1679437)) (lf 68727060930637)) (node (node (lf 7379382255801213173892) (lf 94567664025616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446778294416) (lf 7231970428395444469768) (lf 864788446778294416) (lf 864788446778294416)) (lf 132505178595529) (lf 16443547861)) (node (node (lf 3422724115) (lf 116558836432926) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610995) (lf 101166210285606) (lf 138001528610995) (lf 138001528610995)) (lf 1777817) (lf 3424537)) (node (node (lf 14832607381) (lf 109964048269376) (lf 14832607381) (lf 14832607381)) (node (lf 565315) (lf 792724804888477732) (lf 565315) (lf 565315)) (lf 7852597349) (lf 3211625))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (node (lf 3959791659) (lf 950373883201585212) (lf 3959791659) (lf 3959791659)) (node (lf 14832738501) (lf 1071986465498316908) (lf 14832738501) (lf 14832738501)) (lf 7584211023)) (node (node (lf 1417355) (lf 7527172381168909221904) (lf 1417355) (lf 1417355)) (node (lf 8929061901273685835922) (lf 127552879132686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 696403) (lf 8389615731)) (node (node (lf 117108257235077) (lf 8265069173412979130398) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107373) (lf 130853293113386) (lf 12685107373) (lf 12685107373)) (lf 2056395) (lf 3162419)) (node (node (lf 319523) (lf 131955086458956) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 8781496945983028166692) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845) (lf 3252619))) (node (node (node (lf 11208302727) (lf 954870335869190202) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 91268592222216) (lf 11611234469) (lf 11611234469)) (node (lf 1071971074416656582) (lf 1153051259596275772) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1657386792527921232)) (node (node (lf 5301854223) (lf 7379472332187444281368) (lf 5301854223) (lf 5301854223)) (node (lf 828762948696850582) (lf 7674728318260832927758) (lf 828762948696850582) (lf 828762948696850582)) (lf 9003002018649834406036) (lf 17248936127)) (node (node (lf 6715326495144419672198) (lf 864783495753891880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575611) (lf 17181327410) (lf 12953575611) (lf 12953575611)) (lf 778319) (lf 3260741)) (node (node (lf 1026913085091496068) (lf 7822284278442500816950) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 7010609516003201613862) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 878304191582781456))) (node (node (node (lf 79791760605864921497911300) (lf 1008922877850550356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436175) (lf 792724803009429512) (lf 7449436175) (lf 7449436175)) (lf 53331750395977) (lf 9445818464107210014896)) (node (node (lf 1225023080250851336) (lf 7527172385566955733016) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953526425) (lf 91270471270436) (lf 12953526425) (lf 12953526425)) (lf 1777753) (lf 3285391)) (node (node (lf 2080595979) (lf 105565330604086) (lf 2080595979) (lf 2080595979)) (node (lf 175926223011896) (lf 129755123646526) (lf 175926223011896) (lf 175926223011896)) (lf 1892581) (lf 3490133)) (node (node (lf 31338833174537) (lf 8855355999663247949896) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 6936804527508742930474) (lf 119311039013001) (lf 119311039013001)) (lf 15638012073) (lf 1008913529518686238)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 2097363) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458500) (lf 140750106263612) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 68726792233005)) (node (node (lf 7379454317793767399556) (lf 105562780467216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080969475564830864) (lf 8781496930589865377800) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 123709085556937) (lf 16443580633)) (node (node (lf 12013723795) (lf 6863008537417445982238) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 130853024677926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 778267) (lf 3440927)) (node (node (lf 10551960965571011592206) (lf 123158187999296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1153014974101405732) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 3162479))) (node (node (node (lf 11074084997) (lf 1335420) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 6272532570977943535624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1153024871048380472) (lf 1695823) (lf 1695823)) (lf 16175194319)) (node (node (lf 1679505) (lf 7600977371862391160848) (lf 1679505) (lf 1679505)) (node (lf 31339772698647) (lf 6125057700878335901710) (lf 31339772698647) (lf 31339772698647)) (lf 1728707) (lf 2056379)) (node (node (lf 2080579607) (lf 102265856147496) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244535) (lf 12349472824) (lf 35738356244535) (lf 35738356244535)) (lf 6510321749) (lf 3244349)) (node (node (lf 1368227) (lf 131955220676686) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1153051257985663012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944167) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 107761266884616) (lf 103915728511141) (lf 103915728511141)) (lf 1071970524325265550) (lf 132507192074417)) (node (node (lf 113810124972175) (lf 109961363914776) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558569) (lf 8781587005880947834894) (lf 35737953558569) (lf 35737953558569)) (lf 729111) (lf 140754267521214)) (node (node (lf 10330573011789929414664) (lf 1008898683830009896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911309471) (lf 114361557975096) (lf 105015911309471) (lf 105015911309471)) (lf 12986944728738600517712) (lf 3408201)) (node (node (lf 88859811120682653817520134) (lf 954863184882860086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1153035864956862502) (lf 57729796874249) (lf 57729796874249)) (lf 16175145191) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 123156242071648) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360147564766511118) (lf 6936741458422261956616) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 53331750395921) (lf 16846332147)) (node (node (lf 149538950225928) (lf 1008889887736987672) (lf 149538950225928) (lf 149538950225928)) (node (lf 34638710399027) (lf 101166076067876) (lf 34638710399027) (lf 34638710399027)) (lf 6510288969) (lf 3547567)) (node (node (lf 1269899) (lf 116560447045686) (lf 1269899) (lf 1269899)) (node (lf 106115691389105) (lf 129755526299716) (lf 106115691389105) (lf 106115691389105)) (lf 1876131) (lf 3359067)) (node (node (lf 57728185999397) (lf 8265069198701746569292) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 8781496949281563050026) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 13087604776)))) (node (node (node (node (lf 1597579) (lf 13423108168) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 116010826203192) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027432139) (lf 936856486444400708) (lf 14027432139) (lf 14027432139)) (lf 1080994218402152652)) (node (node (lf 1400971) (lf 116557896908816) (lf 1400971) (lf 1400971)) (node (lf 11289668611578869858322) (lf 1153049057083326472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 132505178579089) (lf 17248755897)) (node (node (lf 46730922074117) (lf 7084387480700872769566) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227823600260169882) (lf 97867943788586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 104576584825608356753915930) (lf 3178789)) (node (node (lf 86441664369572064459407374) (lf 113263120072776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 855780697230000164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3457393))) (node (node (node (lf 1613957) (lf 900827140072210486) (lf 1613957) (lf 1613957)) (node (lf 1053944578863022218) (lf 6936615357632695353352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 1153025970828460092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385)) (node (node (lf 1679533) (lf 8855364976076177129488) (lf 1679533) (lf 1679533)) (node (lf 93696104730989123407855654) (lf 1153012773601722382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 64327135043605) (lf 14020088513050675347548)) (node (node (lf 10671562903) (lf 113260972589096) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 13960085584) (lf 35738356211743) (lf 35738356211743)) (lf 8389369941) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 14228095060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528711) (lf 828759099599945766) (lf 4899528711) (lf 4899528711)) (lf 15638257863) (lf 3539325))) (node (node (node (lf 1122313) (lf 927851487487967304) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 134149546344456) (lf 15906250925) (lf 15906250925)) (lf 62127843434573) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 123155503644696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11511056563710617518104) (lf 93468420816916) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 103367511432038938879508502) (lf 2105569)) (node (node (lf 101715094462601) (lf 112161729380396) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144299327646) (lf 104466221613116) (lf 864796144299327646) (lf 864796144299327646)) (lf 1153045214430691536) (lf 3408207)) (node (node (lf 1035927981128999074) (lf 7822320312737077985344) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614661) (lf 846773498377895978) (lf 114912455614661) (lf 114912455614661)) (lf 16175145189) (lf 1008913529116033048))) (node (node (node (lf 92918464454789) (lf 83572547584016) (lf 92918464454789) (lf 92918464454789)) (node (lf 132503030833321) (lf 855780695350951944) (lf 132503030833321) (lf 132503030833321)) (lf 62127843385361) (lf 2007157)) (node (node (lf 97316511015049) (lf 756691607138664478) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576115755) (lf 114360215797796) (lf 34638576115755) (lf 34638576115755)) (lf 14564368585) (lf 3457297)) (node (node (lf 12550660251) (lf 105565599039546) (lf 12550660251) (lf 12550660251)) (node (lf 141300197728441) (lf 17181573200) (lf 141300197728441) (lf 141300197728441)) (lf 1990891) (lf 3440993)) (node (node (lf 101716168335525) (lf 8855446074954330406990) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 1153035865225297962) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 11543085091))))) (node (node (node (node (node (lf 1106053) (lf 918841537910636588) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 14161313828) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 1062950678941237304) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610)) (node (node (lf 110512261177481) (lf 6862945479326081286160) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607913) (lf 1153019370268934152) (lf 132504104607913) (lf 132504104607913)) (lf 132505178595533) (lf 13724936101522781798484)) (node (node (lf 14027202705) (lf 109961766567966) (lf 14027202705) (lf 14027202705)) (node (lf 138001394393267) (lf 17181212708) (lf 138001394393267) (lf 138001394393267)) (lf 15101272217) (lf 3277077)) (node (node (lf 1548443) (lf 123157785346106) (lf 1548443) (lf 1548443)) (node (lf 1153027620231151792) (lf 17181802604) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1597603) (lf 3162467))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 127557510234216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432133) (lf 140751448440912) (lf 14027432133) (lf 14027432133)) (lf 1080994217999302828)) (node (node (lf 13624500363) (lf 819734305340571664) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 101164599672846) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8855446076609906966672) (lf 134155989614776)) (node (node (lf 14295408787) (lf 7527136360068471586846) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311917) (lf 114360618450986) (lf 68723839311917) (lf 68723839311917)) (lf 1728715) (lf 3359023)) (node (node (lf 104464276177038) (lf 113263388508236) (lf 104464276177038) (lf 104464276177038)) (node (lf 117111478853765) (lf 1071953479344177188) (lf 117111478853765) (lf 117111478853765)) (lf 16443613413) (lf 3228021))) (node (node (node (lf 2617319431) (lf 900827140340645946) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 9002650693891923230728) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 8781587031169715273788) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510992464)) (node (node (lf 43432789811215) (lf 92369177608216) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 140749300678670) (lf 101717107859607) (lf 101717107859607)) (lf 134704470204565) (lf 14020088509751603462204)) (node (node (lf 10671546503) (lf 7084387486198430908456) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 2097328) (lf 4228309023) (lf 4228309023)) (lf 1810645) (lf 3547567)) (node (node (lf 774711505958748292) (lf 8264979114614571089974) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 1062946280223637542) (lf 15503843527) (lf 15503843527)) (lf 62129453998121) (lf 9664225296))) (node (node (node (lf 40134926082057) (lf 1080976073842098252) (lf 40134926082057) (lf 40134926082057)) (node (lf 2886000655) (lf 6936714436824497684488) (lf 2886000655) (lf 2886000655)) (lf 62128917192783) (lf 132506789224625)) (node (node (lf 1187857) (lf 7527136356769936703512) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 792723704303091732) (lf 12416639145) (lf 12416639145)) (lf 1728663) (lf 17248952513)) (node (node (lf 972878684850667656) (lf 8265060173910305767468) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702584) (lf 130854501072956) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 843877) (lf 3244369)) (node (node (lf 31338833174565) (lf 1080969472007602240) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 1062946280492073002) (lf 114912455598217) (lf 114912455598217)) (lf 16175145161) (lf 878304192522305566)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 14161510460) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551710789) (lf 1044938479454978108) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930605)) (node (node (lf 7379454313395251101828) (lf 7379472327789397770256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1080969475564863656) (lf 7674692286165279014920) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 114912858284177) (lf 134706416615636)) (node (node (lf 82814444134824463330082835) (lf 123155906297886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015911211163) (lf 103365233573926) (lf 105015911211163) (lf 105015911211163)) (lf 761931) (lf 3522841)) (node (node (lf 1810621) (lf 112163071557696) (lf 1810621) (lf 1810621)) (node (lf 581699) (lf 1153012775078117412) (lf 581699) (lf 581699)) (lf 7047258181) (lf 3309929))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (node (lf 3020251147) (lf 140753059340392) (lf 3020251147) (lf 3020251147)) (node (lf 15906480325) (lf 140753327489132) (lf 15906480325) (lf 15906480325)) (lf 13503521126143666995278)) (node (node (lf 1679499) (lf 8265042144118633463824) (lf 1679499) (lf 1679499)) (node (lf 1499191) (lf 129751902421006) (lf 1499191) (lf 1499191)) (lf 942163) (lf 8389615675)) (node (node (lf 14295408773) (lf 1008893186271871006) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 134151828045866) (lf 12953559213) (lf 12953559213)) (lf 1663131) (lf 3359031)) (node (node (lf 352291) (lf 13691224140) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 1153024869706203172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547813) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1080971125435793466) (lf 13355786375) (lf 13355786375)) (node (lf 12684992683) (lf 93467615510536) (lf 12684992683) (lf 12684992683)) (node (lf 936862535504150670) (lf 1153035866970128452) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507192107241)) (node (node (lf 87420906365067) (lf 100065759117336) (lf 87420906365067) (lf 87420906365067)) (node (lf 855785096552431766) (lf 8781532962685419290638) (lf 855785096552431766) (lf 855785096552431766)) (lf 9002984002601856041108) (lf 16846282943)) (node (node (lf 1253401) (lf 7527172394363048755240) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 103366441533496) (lf 106115691372703) (lf 106115691372703)) (lf 778271) (lf 3293509)) (node (node (lf 1026915284114751620) (lf 8265006136212335362102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 7231970444888118886438) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440) (lf 878307490117713936))) (node (node (node (lf 79791760605869319544422404) (lf 1080980471888609364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228177935) (lf 6936723444023752441864) (lf 4228177935) (lf 4228177935)) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 1225023080250851336) (lf 7822320290746845429784) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416524441) (lf 93469494558756) (lf 12416524441) (lf 12416524441)) (lf 6510288981) (lf 3293443)) (node (node (lf 3959676955) (lf 109963377180726) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421881) (lf 17181425726) (lf 106115691421881) (lf 106115691421881)) (lf 1925349) (lf 3539285)) (node (node (lf 57728185999399) (lf 8265069196502723313736) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 7010609518202224869418) (lf 128107132035209) (lf 128107132035209)) (lf 8855486620552901755048) (lf 1080971123556745246)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 116010289233956) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124497688531386436) (lf 1044939578966605886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 110016824881924623630630956)) (node (node (lf 2885804043) (lf 109960827043856) (lf 2885804043) (lf 2885804043)) (node (lf 8855301943827363070096) (lf 1153025967338799112) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 132505178579145) (lf 16443580601)) (node (node (lf 7748434236364146507923) (lf 7084369466302363254814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 134151559610406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1007691) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 131954281152576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 801737501701455908) (lf 1613893) (lf 1613893)) (lf 7315693605) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1597564) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204834) (lf 792711608869699592) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028331806735) (lf 8707718987882426777656) (lf 61028331806735) (lf 61028331806735)) (lf 16040943823)) (node (node (lf 13758734481) (lf 8265060158517142978576) (lf 13758734481) (lf 13758734481)) (node (lf 65424767508519) (lf 6272640660667535507470) (lf 65424767508519) (lf 65424767508519)) (lf 1990867) (lf 16846315707)) (node (node (lf 3691192343) (lf 105564391079976) (lf 3691192343) (lf 3691192343)) (node (lf 4362592315) (lf 12617908284) (lf 4362592315) (lf 4362592315)) (lf 6510321741) (lf 3277117)) (node (node (lf 1400995) (lf 13825441870) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 792727004045983782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274567) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1080971125838446656) (lf 11208417415) (lf 11208417415)) (node (lf 11879686309) (lf 114358336749576) (lf 11879686309) (lf 11879686309)) (lf 1712209) (lf 141303419363505)) (node (node (lf 113810124955787) (lf 112160387203096) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 8781695092272004923406) (lf 35737953558553) (lf 35737953558553)) (lf 974919) (lf 17181819070)) (node (node (lf 10330573028832560988180) (lf 100067101294636) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819325111) (lf 127555697705016) (lf 12819325111) (lf 12819325111)) (lf 1585320401457348696) (lf 3424585)) (node (node (lf 100616656707719) (lf 1008906380411404342) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1153049059096592422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257865) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 123158389555296) (lf 110511187370119) (lf 110511187370119)) (node (lf 1360147564766478350) (lf 8707628889501600137224) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 62127843418129) (lf 16443662515)) (node (node (lf 9731956873) (lf 92369580261406) (lf 9731956873) (lf 9731956873)) (node (lf 34638710399019) (lf 103365099356196) (lf 34638710399019) (lf 34638710399019)) (lf 6510288921) (lf 3293449)) (node (node (lf 1532059) (lf 123157516910646) (lf 1532059) (lf 1532059)) (node (lf 141300197744825) (lf 127557308317776) (lf 141300197744825) (lf 141300197744825)) (lf 1925351) (lf 3318163)) (node (node (lf 57727112224777) (lf 8855365009061525962828) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 1153024870108856362) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 878301994170105896)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 116011094638652) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 1044942877501489220) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152620)) (node (node (lf 1663115) (lf 123154966773776) (lf 1663115) (lf 1663115)) (node (lf 11289920813158002606098) (lf 90169483231246) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 123709085524113) (lf 15638143161)) (node (node (lf 1243006692703223812) (lf 7527109338470707314718) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548349) (lf 101166478721066) (lf 1548349) (lf 1548349)) (lf 1810643) (lf 3260709)) (node (node (lf 105014031999119) (lf 116561655005256) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 882802294994272292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 3482023))) (node (node (node (lf 11074183301) (lf 918841538581725238) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7010402333927667777544) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 7674728343549600366652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946281)) (node (node (lf 918828891648376964) (lf 8855446040869469945872) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 93696104730989123407757334) (lf 6936741461720796839950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 102762974726248130400632900) (lf 14020088513050675347516)) (node (node (lf 10268893319) (lf 123156577386536) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 15570698344) (lf 4362592287) (lf 4362592287)) (lf 8389369933) (lf 3440961)) (node (node (lf 10773348921001831055364) (lf 131956428636256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 846773498109460518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638257831) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 954873085252239432) (lf 40133852209157) (lf 40133852209157)) (node (lf 12684992677) (lf 17180983304) (lf 12684992677) (lf 12684992677)) (lf 44535523155985) (lf 141303419347153)) (node (node (lf 927820697673220230) (lf 131951596797976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106115288719529) (lf 11812372500) (lf 106115288719529) (lf 106115288719529)) (lf 1777875) (lf 2105537)) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 107764756545596) (lf 1581121) (lf 1581121)) (lf 123709823844560) (lf 3440975)) (node (node (lf 1035920284480454790) (lf 8855355995265201438784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 855780697632653354) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388457) (lf 1080971123154092056))) (node (node (node (lf 92919001325701) (lf 7379382255796850196496) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751766673) (lf 882802293115224072) (lf 106114751766673) (lf 106114751766673)) (lf 62128917192721) (lf 68727329415253)) (node (node (lf 114908697059465) (lf 94568603549726) (lf 114908697059465) (lf 114908697059465)) (node (lf 94902964506261946789871642) (lf 127554355527716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1777877) (lf 3490065)) (node (node (lf 12550627475) (lf 109963645616186) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728433) (lf 129757942218856) (lf 141300197728433) (lf 141300197728433)) (lf 1925315) (lf 3473761)) (node (node (lf 92919941079177) (lf 1008919574550937678) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 8781713122063677227050) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 11544059948))))) (node (node (node (node (node (lf 1138821) (lf 1080971124496269356) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 14161330214) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 855787295105073212) (lf 13893197963) (lf 13893197963)) (lf 1941613)) (node (node (lf 110512261243017) (lf 7527028265980833103888) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030800529) (lf 8560117987306438590472) (lf 132503030800529) (lf 132503030800529)) (lf 114912858316945) (lf 1675407238955302996)) (node (node (lf 936845489248256136) (lf 112160789856286) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015911276715) (lf 93469628776486) (lf 105015911276715) (lf 105015911276715)) (lf 1777865) (lf 3293461)) (node (node (lf 1548437) (lf 131953878499386) (lf 1548437) (lf 1548437)) (node (lf 1153027620231119024) (lf 17181818990) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8929278100447367282850) (lf 3309923))) (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 129756533489772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832771277) (lf 1062977067220303976) (lf 14832771277) (lf 14832771277)) (lf 1957999)) (node (node (lf 1187979) (lf 837748703850086416) (lf 1187979) (lf 1187979)) (node (lf 1089971177395601554) (lf 103363622961166) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8855446076609906933904) (lf 140753059381432)) (node (node (lf 10268876933) (lf 7822284265248361283614) (lf 10268876933) (lf 10268876933)) (node (lf 1423205656064114732) (lf 127554758180906) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 2056403) (lf 3457327)) (node (node (lf 855771350710796430) (lf 116561923440716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907571875973) (lf 140749300858916) (lf 125907571875973) (lf 125907571875973)) (lf 15906676933) (lf 3277173))) (node (node (node (lf 9597689991) (lf 918841538850160698) (lf 9597689991) (lf 9597689991)) (node (lf 11879686315) (lf 81372987424776) (lf 11879686315) (lf 11879686315)) (node (lf 131405532717255) (lf 1153035866433257532) (lf 131405532717255) (lf 131405532717255)) (lf 1657386792662171728)) (node (node (lf 5301739535) (lf 7084306412609045069848) (lf 5301739535) (lf 5301739535)) (node (lf 855785096552530086) (lf 7010609502809062080526) (lf 855785096552530086) (lf 855785096552530086)) (lf 9003002018649834406084) (lf 17249034479)) (node (node (lf 12282224791) (lf 7822284270745919422504) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 103366038880306) (lf 106115691405495) (lf 106115691405495)) (lf 1810637) (lf 3195205)) (node (node (lf 1026915284316102818) (lf 837769594571014198) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 140749300875302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712) (lf 13087408144))) (node (node (node (lf 79790579942186610048679940) (lf 112163273277516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449436199) (lf 8707601867903835865096) (lf 7449436199) (lf 7449436199)) (lf 53331750412305) (lf 141303419117745)) (node (node (lf 44531361898505) (lf 7822284261949826400280) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 846773496901500948) (lf 12416639129) (lf 12416639129)) (lf 1630359) (lf 17248821441)) (node (node (lf 972878684850651272) (lf 8855446056262632734764) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926223028284) (lf 17181409340) (lf 175926223028284) (lf 175926223028284)) (lf 942183) (lf 3375445)) (node (node (lf 22542605918217) (lf 7600977402648716738632) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1071953479746830378) (lf 128106595131529) (lf 128106595131529)) (lf 16175145129) (lf 900827138461597726)))) (node (node (node (node (lf 1138823) (lf 12483584058) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 14161674320) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 1062952877964492860) (lf 59928820162629) (lf 59928820162629)) (lf 62129722466349)) (node (node (lf 7379454317793297612932) (lf 100065222246416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080961228892078224) (lf 8560136001704948105224) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 132506252353743) (lf 7986896951)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (node (lf 138001528610987) (lf 114360350015526) (lf 138001528610987) (lf 138001528610987)) (lf 1007709) (lf 3359007)) (node (node (lf 120958896783508) (lf 113262583201856) (lf 120958896783508) (lf 120958896783508)) (node (lf 1614019) (lf 792727003911766052) (lf 1614019) (lf 1614019)) (lf 7047258149) (lf 3342697))) (node (node (node (lf 1122437) (lf 16107462768) (lf 1122437) (lf 1122437)) (node (lf 102815948431499) (lf 5460875831733246869512) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611405) (lf 8707800049377184710706) (lf 15906611405) (lf 15906611405)) (lf 16175194347)) (node (node (lf 1187973) (lf 8855337954478412857360) (lf 1187973) (lf 1187973)) (node (lf 34638441930803) (lf 130851414065166) (lf 34638441930803) (lf 34638441930803)) (lf 679955) (lf 2056435)) (node (node (lf 954846693886673028) (lf 94569274638376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565801365676) (lf 17181261866) (lf 105565801365676) (lf 105565801365676)) (lf 2056347) (lf 3178809)) (node (node (lf 417827) (lf 116562057658446) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1153049058962374692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369543845) (lf 3187075))) (node (node (node (lf 10134610055) (lf 107214866972730) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 11812274184) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071971074416656526) (lf 1153049061915164752) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192107185)) (node (node (lf 113809185431691) (lf 102264782405656) (lf 113809185431691) (lf 113809185431691)) (node (lf 855784546461073558) (lf 8560226076996030562318) (lf 855784546461073558) (lf 855784546461073558)) (lf 9003002017000365523092) (lf 17181917422)) (node (node (lf 31337759285257) (lf 8855355982071061905448) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 104465953177656) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 3342661)) (node (node (lf 1368103) (lf 864791192335286326) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 7674692302657953431590) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960348811304) (lf 878288798956634136))) (node (node (node (lf 84122371432583) (lf 116561319788628) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449403407) (lf 1153012773199069192) (lf 7449403407) (lf 7449403407)) (lf 44535388905489) (lf 9445818463007429755056)) (node (node (lf 149538950225934) (lf 900803496679899160) (lf 149538950225934) (lf 149538950225934)) (node (lf 864792845495894168) (lf 11812503588) (lf 864792845495894168) (lf 864792845495894168)) (lf 5973385289) (lf 3318163)) (node (node (lf 1302683) (lf 112162400469046) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 114362363281476) (lf 106115691421873) (lf 106115691421873)) (lf 1990885) (lf 3424599)) (node (node (lf 57727112241161) (lf 8855365006862502707272) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 7231970447087142141994) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939) (lf 107212987924510)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 140751649669156) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504266) (lf 1062953977476120638) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507057873069)) (node (node (lf 1171595) (lf 112159850332176) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 7674728314962298044424) (lf 1466419) (lf 1466419)) (lf 132506252353741) (lf 16443449529)) (node (node (lf 1220629) (lf 8264961087021922041886) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 17181229094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 614427) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 12885917760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 828759099465728036) (lf 46734412161093) (lf 46734412161093)) (lf 7852564549) (lf 3375473))) (node (node (node (lf 1220741) (lf 837769597188259894) (lf 1220741) (lf 1220741)) (node (lf 1053936882281627786) (lf 6567680476157833232392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 1153049060304551992) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040911055)) (node (node (lf 1417349) (lf 8855355968876922372112) (lf 1417349) (lf 1417349)) (node (lf 34638307680295) (lf 6936723447322287325198) (lf 34638307680295) (lf 34638307680295)) (lf 1728659) (lf 16846250171)) (node (node (lf 3691241495) (lf 109962437656616) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 12752126014) (lf 35738356244511) (lf 35738356244511)) (lf 8389402717) (lf 3350935)) (node (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 6936741474914936373286) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3416479))) (node (node (node (lf 13356032135) (lf 107215269625920) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 127552476479496) (lf 130304007577765) (lf 130304007577765)) (lf 44535523156041) (lf 132507191877809)) (node (node (lf 113810124955783) (lf 113259898847256) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772715033) (lf 90169885884436) (lf 31339772715033) (lf 31339772715033)) (lf 581655) (lf 16779165886)) (node (node (lf 10330573028832560988168) (lf 102266124582956) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325087) (lf 129754720993336) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348688) (lf 3391821)) (node (node (lf 127005875298439) (lf 900822188377571386) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 801737502104109098) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257833) (lf 878304192119652376))) (node (node (node (lf 110512261111943) (lf 131954482577520) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751766697) (lf 828759097586679816) (lf 106114751766697) (lf 106114751766697)) (lf 62128917192777) (lf 16846315699)) (node (node (lf 11879456911) (lf 6862945487022662680606) (lf 11879456911) (lf 11879456911)) (node (lf 67624193466427) (lf 104464611000356) (lf 67624193466427) (lf 67624193466427)) (lf 5973286937) (lf 3326217)) (node (node (lf 10671579283) (lf 131953610063926) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744817) (lf 129756331606096) (lf 141300197744817) (lf 141300197744817)) (lf 1990887) (lf 3375457)) (node (node (lf 57728185999369) (lf 8855446073854818779212) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 1153025969620500522) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 900827139132686376)))) (node (node (node (node (lf 1597587) (lf 13691543628) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 116011228856382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980293) (lf 1044949474571255888) (lf 13758980293) (lf 13758980293)) (lf 8855504637150434525356)) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 91268994875406) (lf 102816619585683) (lf 102816619585683)) (lf 132505178546321) (lf 140753864818904)) (node (node (lf 1243039678052057092) (lf 7822257243650597011486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222026797) (lf 103365502009386) (lf 35738222026797) (lf 35738222026797)) (lf 1810635) (lf 3309861)) (node (node (lf 87421510402190) (lf 123158724870216) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926681115943859833552900) (lf 936845490522816548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3506545))) (node (node (node (lf 13221666949) (lf 1008913531129298998) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 7231763262812585050120) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 8560172059089269456956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946257)) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 7674611224670521081870) (lf 105015777091763) (lf 105015777091763)) (lf 102762089264516544363790356) (lf 14020088513050675216444)) (node (node (lf 12282175639) (lf 131952670539816) (lf 12282175639) (lf 12282175639)) (node (lf 4228341815) (lf 15839133804) (lf 4228341815) (lf 4228341815)) (lf 15101305037) (lf 3473729)) (node (node (lf 10773348923200854310916) (lf 15033401440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181639) (lf 855780697364217894) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 878288798419763216))) (node (node (node (lf 22541666230281) (lf 1008916280780783688) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218149) (lf 6272631650169745866760) (lf 15906218149) (lf 15906218149)) (lf 53331750412361) (lf 141303419347121)) (node (node (lf 927828394321764490) (lf 10201563160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106115288719513) (lf 107762072190996) (lf 106115288719513) (lf 106115288719513)) (lf 1777863) (lf 17248952545)) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356260921) (lf 114361826410556) (lf 35738356260921) (lf 35738356260921)) (lf 140752589652184) (lf 3457359)) (node (node (lf 8486322021408760414342) (lf 918839885421969472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 882802295396925482) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481) (lf 107212585271320))) (node (node (node (lf 110511187370117) (lf 86871082516496) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607917) (lf 936845488643768328) (lf 132504104607917) (lf 132504104607917)) (lf 101553901283135817486237712) (lf 68727329300565)) (node (node (lf 114910844559503) (lf 100066161770526) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124558541550665770) (lf 129753378816036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14564368537) (lf 3522833)) (node (node (lf 12550627467) (lf 112162668904506) (lf 12550627467) (lf 12550627467)) (node (lf 141300197695665) (lf 134155988795496) (lf 141300197695665) (lf 141300197695665)) (lf 1925283) (lf 3490145)) (node (node (lf 128104447402149) (lf 1080987064193646688) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 1153051258388316202) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p23069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fe25584be8ddb0b4c1b4400380061dd43764d178a9a345a64ac1b51929363e09981549b1b07dc5344c5b8a9a0d1462d4ca9877e35723b5c4e702bd1d163c0876a8dff1d1437f47598f7a1d62465c05f00c6232a0acc1b5195105460ac84d302a129ee0328a7a9aab1a7c6aa8cfe9b171c2c39e44c78962131a677c4b119dd36263c1874306d51e6e3ce879a9b0f13843514c69978607dc63447298e8a1ca26c2c48b18e11c9e3ce872699f3153467c4d83866e04cc1b28cf70ed1353e2a680c31a9e0d9a6c0cd0b0e7535fe0a3817b034d35f620085309af704a46bcc13f09fe05826bbc32106c935d61aa8cc29ae733dc1b44d71810631ea6b7c07900de0082652c4b119491cc63db87309aa312ac1cb84bc9a3700bc05e472d8f7a1cb268ac5451a351c3e19d870f1aa1328e69383688f6b12c4651470f8e1e0c8468a47438e8a1d0a3bfc77f06421ed23afc79d0ebd35b603081569ad712842b04c6386ae318a1a6c16f0699154627984770aa135a604c802088a3124422844978a7e125c2ad4d6789ae054a6b2c06102a5358e27984790aa534ee39c87410f7a1e04387877f1a76065268bcd1702661e0c0ca87198e8a1c6224cc53f093215726b0c1551abf1dec385c7ad0e1534962a084ca99f333e40ca47b59a4a0d923d5c7b70f6a1b023d2c7390e821ef43c0870f0efe065428885548e670c9c34087330f561e926aec6330895356e1a881a10a5e1b42697c54902da154c3bb87bd02660d0c6974d5986a23172698cd310e1d355e35886af0b0d355625a86af0cf1133625884cc8e2f1c5c69283669aa71acc1ab86d6899712c426544c78742131a6a8c1370ed1353e3a08cfb032d35362ce861c9a97051c62e4d498962131a6a3c7810efd351608882a29a8731940aa4d4182661da2049c145078613a2048c091000a024a69fc6b3065d33fe2ed8cfe9a7b0b541b44d3b89a6155269cc32106cd34de35683210d7d34d631786310b0d34ce28581609a631ef43bb4d2f8e1e06521a6c34d028e068267ec50b19f9322e0a28c8a9a5b05e4066819e9a57317c694c3651a4f1dfc692c7810e81348e28385e50d4d1b9e28186e69a43045c0c74d1f82f6318c18a8141028e0a9a68ec0cd015e008268dc129031d34661a9814718c5345e27a85549a2b1ef439c83649a27049c09180209a2315042af4d0f877e0fe2686cc790d7d342e3db87b48ed3153419b816d03291b9e2a086e70abd1d4e1ec87690f6e1d4a684cc7918bd341e25584ed098234162e88c5e9a071acc36e834b0da1340609d816098f331e43da4cff8ba6161c358862f0d9d33f609f816099f71e0438b4cf986ca33de38787bd0e7133d609f82c899e713f43514cf189f615142644cef8a860e842644ced81363252661c6b30da117060d985c11985336e0d984e90b82336a675c5f90136094411c4ce9814614c2673c50709d13396331828c99c717e411a4ce18a161a92658c1b71961337e2de8205196d1cd63ca873499bb141c2f586a499b7015c0ee4cd9836e19d41534cd7836e19dc153474d8eea1d320dfc1a9037d3356210842f0a61334e20f853099a3091c04d8232999f0f0c0104ccd871612ec1ce4ccb836e00441534cc98c76186a663c4fb09d133162cf85ec9987015c0ef4c7d8b8213a23d4c03f18f91e8e2f9861c82fb05fc0be80208dd31ba4001472b8f461ec43c543b5871e10b41da470d8716165c25d839e8de71ebc39546ef82ae1bcc38646858d0a047c37787a8839706c42d181ca998316a465fc1b1039532f61c783b49977015c2744cb98e961e9e3ca87a68dd719c4341c74b0dd61e9c34141c5836200e412e81c4996f01440ee4cb583b2076c0078575047532ce2d681c78362071a64bc1b1192d18960d886249963044465047238f5e1c8a657c1b1008216bc0e54cad8c3632ae2fa85f70a61062e0c5853083af161c01081d7004205241664ca98bf208da14dc10b053507360d881cc8e0f0e3c02085af0761133627e84cc8ddf1bbc3834ca78362168c0e34ca589f6328e2a284ca8e931eac3a44ca18cea0aa264fc20d193b06c40e24c9b836201042d781c89933180c0528238992f16b433a82a90012073264ac5ff046d189615182a5001215bc0e646218c4215b4312425984b21872649c6f901c31ef438740df81be003c0704a7b94e229ac1318a7a992302942984c8f814214c2646c501093a1572645c0d1190d322628186e30abd321e0b7819e990b17fc31c4c838c0208da640c3190d6f1adc35a858698ff05e401043fb87820f0c0f043f587f6137c1fa4c7d871e13142d583b48bfb06c42d781cc8bf717f42fd853082e705c40b9802098f714240b245d18ef2173e3db87688acb17442b285ce98f31edc3bc441387fe104a63bc40708a531d657c820d16711d860d881b304451bc6378876098e70efc2008481089931c61df845098df1acc3694c6d880210c2635c6b30cee0aa2634ca6b14ee07b45404c678bfe08ea632c70f0f7a1c22189c2e70a1605920b3c233046e05d430086030a6105760b384e102b90c46189852f0621187e05980b10c3d318e0bd81a098c30cec62d4c5f8a9213b4299855498bb05bc0d04c5b826e065262cc54908fa13d42ac4c578a6a1524239809d89ea154204cc099013a14c262ac57f0ada00f40e64c5382220a9a0ddc1a90375) (q (ReplayFast.packedGroup 6 0x138427383f69b6b38dc6da4e75810a39d26cec0af1b39386670c839a8e0305dc3804e8d82823172745c16f031d3a2622284a49d0f1164742c3ff037936e60a28db89ab713846ad4e838a423a061a886d09cff182c35686c09cfb05c420485309c8b39140cd4e7b82ea0ca40c74bf7867e08ac5fb4e798d621b5a73bc6130d8139d62f4849f07e9303e11f8241181d39ce087814a9b4f00146d34e718b5a07326a1c1331a86365a04ec061013916ee2dd84e89cdf14cc260475388da1d4a736c23f17d139ae2d4825f039935866b08c569cd304d40aa4e6784ee320a732cd470aa5398e18a8c830621398600382369cbf09440ac4e5d806e04ba72dc3bf09160fe272cc47d087d395e19d81370a920d9272ac1751c4133c61d2812d19e1394e1708e3c9ca334c471c4065925e017c0324e4f8a0e17941f84e4d85c21a8a725cd0b0d7d392602f80f09c8f182c20b4e459ba210ea721c09b046d36860258da09c830e4c29842dd85ba0a141c04e3f8f061bfc0784e3d8dca348a71dc3b9018e10ea71cc5330aa538de6988c5e9c6b030c0784e338b72355a718c5b90b3e161a717c3451c5b030c0cc4e2b9aae1b3a714c34102da1ddc0708db49c4f180c05282369c4b0d0c0cb45e3807207322ecc5d90bc6161a711c6dd0d45388635983149bd303146f481bc9c3f17ac3534e1d8a8e14c270dc60b12b51e4e02f8792837f0e6c0df8e198e9e1c8231bc5e70d4118d631b86350b0d385636786d10c4e0cc470a843a9c2f05e406a819e878f0f1c2744e158ec61c640cb4ac581862b12709cd470aa9384609e808c9c1f1bfc3dd4e0d8d661b5a705c3bf0895382628a84169c0f020c0ae451b87fe146a702c03b075d1ec61dc87b09c07142c2f382ed0d4d38062a38173031d31b62428c6c9bff1b643534dfd9a62154a6fdc2ed1bf302040ae4d2d827634b46458d128cf30a8433c4df78bc2161a6fac5af197937ce1ca8dbc9be31d7c3be4def88b21ec26f6c34102da36d26f5c13d1b5937a628b81929bcf0efc25241a186b206823a9c3970a721d4c25f4de580760ec26f1c0d7190d378604b80bc9bbf051c6434d678eaa0f521ebc3d907ae12ec6b34ddd882e145435d4ddb828e0d641644dd986b21b5a6ebc5eb0bc20ec26eac3571985374e36886cf0662189c0cc81bd1ba31d7c38a4dcf813202f26e6c09f1929372e26b83d4889317ec22484089b9318ac0638ad29b8f0ee421c4dc5880614c26e1c5030dc6158a3c2c1490f09156e28186e30ab5370607087770aa917462e884bc9b7f03840c94dbd897e173c3bc85549b77322c07c80a7015e36ea378c6f10f3d36ee6438db9828200826dbc60b0c8d3696313843a9ac713d42ab4d3b89c2321a697c5c30d49341e2d583b099ff15042ae4ce387fe10e265ac51708711c060a081148007000c3804ca98c1619123dec1570e161dec2ab47b781c21ddc2ab47b187fe10da3d7c5150d811eb6200844c8f4b17ac1fa43ad8b420eb23cec6d91a451e561df83f08f270b5c6d2478f806200d42644787809a13a21d4c3a91a911e160a180208a9315243d247818a9234ea0b3c1b502cd1dd627a8d2e8ee71b6467f47718a66341a2fec0390bf91dbe2458ca88ab315246b1454d836a32d214dc1b519c509662fa8258835f06bc14d41978a9a065a2abc5490ab10a760d7829c87370e2c1cd439d87160e721cfc38b073d10e62a58438898312ac26044bd895612f221fc5490aad066e2a6819a832715340c941998a9a066221ec54b087d10ee2a5843c886f152c21b41bd8a9610ea0d4c1a903791bf63c086fc8e8f1ec43a346fb8f3a1bea1dec7ad07791d5e3db87568a371ef428d410d8f7a0432392c7bd0e491cde39b878e8e9f1cdc3a741d38eea074a37ac7750de91c163ca87048ad31ebc2b446e98f5e1ba23a8c7af0f2515a63c285688e031e1c2b4451b8ee6146a26dc77109b50ef63b784da83a71d441de410d8e0204320d5c1ab03a515462a485509b6b04dc0cac54d032936ce27a85538a92154a263c4fb0a86131a6d8c16f02760682630c54d18c136562858d9499fb0b9c67e4d45836e3512678c4b119e11c36015870c9aff0b9466e4cb7836632da676c1b519d932860db8ca087f706cc1fd4c858b7e3212641c1b5190531ae0db8c6a98cf06d463343ad871e0eb21d9c38f076519e625a8678822b12dc08a41c9836207220efc1b303bd07860d981e0846706d411941dd836607720edc1b303b507660d981d8899f12c426744c989621322204c39308110ebe1c783ae87630e3c1d843c787220f1a11dc1b5047508d60da8234847306d411c4237836a08da154c1b705510aae0db82aa854f06dc15342a3836e0a8a152c1b70549314e0db8c52862704fc18940d18a0203421a9c3531afd33ae0da8cea99bf06cc66f4c99836a32626d7c0af014e36b60108d130272057a6b5c5411ad50f061e084e89b5711c43058c509b530efc24683f89b4f00440974da5826a027627a854902ae357c04e46ef8dde1e0a6d1c5e50d3d352e1ac8d4a9b4300bc0444d9f8a8a063c09681251b3b029c0104d9b877e13a2388c7310e21034629f84930ab9033606680d10041366609d8c628aab15242aa44838a7e120c2184d978a9a04cc0ca47558f5a1d52446cd5f02a10196032888c9b2b0b9c3534d93896e13a26c8c3590da1) (ReplayFast.packedGroup 6 0xd3c3684a5996ae2b8c0a78a589f8b095c3104143858e0b340a182a89f87087c7cd82269d4b3a9473d4fc1848e3eda7dfc5ab007632f27dec25b0c413eee2b7857b0c353ee622c8ebc9d8f0ca4370834b1d8d3ede04d80bc9f6b0a243708386845f08bc18b4fb38ad632fa7d8c5ad197d1c1e2a28ca50e0d3eb63198fac9f5f15142984eb7877e11220e9c1d31d6d3eb63b7852b0d9d3eae3568faa8c2f185c2c34fab864639da7d4c3431e453e9e06180ee9f4b04cc7164d61826a358277dc16f1df631727d1c0d3190d3bee0d180971df53e861a689769bcf0fdc6f383f49f2714d42358f92819f0efc06745d188d60e5c2e885529f3f113c22983bf09513e762d28ef19de239e430d4c918d66324418b4f9b80960782383c707099d3e662398ebc915f11ac4574f5789fe3d5a7cbc3c31eed3e5611583009f270f4420c4f918a6a3a627c7cd8f1abf357c74c478f8f1e057a7c6c3211b053e2e1b18d810d791bc623a862b1f121bc46db4f898c563a12704cd8106cd35ce061833d1ae60662287c50f1c113e1e15482ce9f0b049409680209f07182c35e4f8186420c7c4b14e5d9cba063a7bfcba3181e2f927bec391096613a273ec017096e39f27bdcedf09fe341c7ab4deb89c237aa7bcc1b703660b2a3b5c4df0ed53dde1fc83f30b4232f2618c047005e02325fdcbfb18620be462348b988ea11c422d88b89eeb04fc04082e302c93dce09e807502bd3d5e09487b49df7051408780209cff14f473f475389de1d4a6a7c33d1a9d38be1748f5693df279c4f7446188ca1182257c1f31df50e3609b8e2e821b12bc08641d3871a074a6d0c2031b412f5e0198bd69ee3027c11941a1828e0682668c1b519a13dbe2bd85770c7219dc36b4c8d8a8232327b6c717032d331e2a884770efa1e6c32544498962331a050c531014211227b5c06101e13da61ff8ef29ecf12cc1c8850b09d13d961908e7e9ec72cdc1af8b3290ef1b941c44867871e3b7c2c0857110131a347114807900e2024433860f10ed399673287b89ec3142c3514f5f89fa3ac2403cf5f0c16184c4034f5f90ca18344024edf8a8a3b7a241c38f0726120a7aec2eb0dba0aea711c2eb0a16388a7adc20f0391187e2be85710c3d3d661c783910a120fda71bce3718f53d5e14285e704493d561428388861b0c342984f5384823012431cee304c1216e431845908d6216a431c86308be21627a8c50d03793b7e27f8ede9e9f0e3c1c880830a120fca7a6c4911e970e4c1c88d5c94d729ac5408ba103ce2f0a727c38f0722393a7a4c211194d3d1e27e854509913d1627e84c89e87142c25983911e8304fc2744e519ca2065279fcd03069e0aaa79ec1cd04ee32fa067c0cf080e113279dc6d90d9d37de778861b0bea1b3a6dbc4751b6d0bfe245879485fb0bfc28c82fc8d8b175c6fb46bd8d7a143c3624f398c1a191a26cc54109b13cde28785191a2d0ed601d85a707693cd62be82369e67001400380e29e6308cc11a80071e553cbe0db81b50631397e04d8e5e9b4304046d04f2d836a08e42be80209e5715b40e44f29813608ca793cd8918bd3c962de81da9e4705b46cb4f218b46085c01981c89e37082c78d4f1f80d63c7637a871e9e3716f478cc04b03bd3c5e2df81da9e2b01440ec4f1380960772788c04b03b13c3e0258f0d8b7a0772785c04300d5276e27989da9e13166433886809e0f080c0258f058b7e07720d5c04503553c0e07280de9e0318ec7784eff813e319a71cc43f0aae143471c4efd8eee32da71cc4d1087132de2768e38929b103c4a6455f8b7e32da26cc5050abd0aee28586a685730aec26c82b89df707d453b4ef98a0e142c0474ef7804a06ea77ac3e50e0d126628284989de70ee422f843893df27bc4f5845f13e9279e23889e688c3116c23089e893cf119423b89e693df116423589ee9de317cc30d4eef87ce168401a83b29ddb16742d2869e9dd713cc22f85529dd309bc5e04ee789e6155a772c1290a8a13fc26484cb0b5602bc05980a70762020c6f5815e9dc7026c11d45e18bc21a92770c0350b420f9c1d84edf8252132276ec79b0ef93b1e144838494d73b1c0fa81e914d53b1e7638a609db730345d0823f17c53b6607b810508993b5e5cd8c17048a301a434c1e9173521864348ed710c211c442c4ed788ee11ac432486990e2217c23088689dab1bfc3c14e5189da3942769c03919393b461158b8e9d9f0bec5974ecd84562cba765c5ff04693b261208ae29d8f07bc5c54bd7841e32725cacbd7180209045ca4ec58b52071a01fc03f00413b0e0de8ec18a1a154a75fc5371221396e2f48e5a9d7b14d42a94ebb8a6a11c42a94eb981ae03540104eb78f1a172a75ac03d00821322759c5790afa18e2758c5451a913abe29b853513593ab659f8e1b9d5a183470d4ead935a3aae30789629d5306dc0da8311101d3a9e15286770da13a962908523062d3a8e24f85e907f133be27d8cee9b3f00dc01d84c8819b3a340664c7f82e6367a066c0cd1d1a06940d1814518fd3a862a28c5d1d1a05bc27081450346132404b803b004139ae01c8e6a9d3f1ab435f4e9d812e0372723c4751c8d34760b78c8b1d1a34740d1409d88f2027274dc5fd04413a6627a85549d2f15bc1524e958d660d2c37086d09d2705bc2a3818e9d232cc459a82f916313a3e0bd81a29c6f))) (q (ReplayFast.packedGroup 6 0x437e0078007011143762cc80290351436e2c781a8853b0ac414e50d983ca06a286bcb6721ab2db4869c36f1689434629781a69aef0b546bb4e6985aa39a2867c0cb026e06626b6c4f71ad943362848ccf004201d41f9417782ee067a708c1611c220572767cb6d1d9e2d2a865d0c71bce12a2864c01b001a02f26f2c5ab1bc9431e2838503095110162028452a18b004400b80dca18732bc65f85a307ed4306239879f217f3b5407750a7a14e2bba14ec7230de606ac2b3829ca17b04ec6ac50bb92ea074449e478f89fe04ac3c750b98cea0a9285bcb410d962d1204fc09f047542d6233904e8c03180411c50b385be35ea6b4c52f02e235a2858cdb11d160db468050af83a209d22b1c5030ac5325664a800f03b942b67a2868ca15700cc0e550a982de068a853cb3d03e62cca852c4bb134d2c0e5818ad709762be2851c60104691e5624087948f3f14d4239843e886f1e5c3cf87591a8e10fc2ab850d09a210da28dc54b0a6a146a850c4b1096a1a327b5c47b1ed5427e23c8f6aa11b0ce41b44dfd88e637f41c6505389ce067a38cc46720a61ddc8468718a13b119c843904321371ddc82350998d661b3a84bc3d107353d561748f54a12b0bac15d4e4d85d6142c09f831319fa36547268cb1043a3c3c1654d77866635da701c6d91c05424e6c48e58a123012c10181dc9ef305d405680bb1cc5177e09f82e71ef117562ef85d51aad411e0cc819709a6411a829c75901c2414a821c71520861d7c268843a8e3310fc2ab850d0e31413e29b843e996b03140708759196a0cc436a8627209d415e2338dd1996a1ddc6e850198a6e40621d4c68b09fa0ea23dbc7b71e4539be2768e6e9fa313b482b441d883a3f42618c0f518613dce2848f7287af13dc1eb4c7f815e31fa68fd0291a3d3d9629e8f649d8313cc23c80c51d81423e33a868ca10714dc4d14fcb85a20da277ec467210e3bf26e8c0c508ce420c2ab85110a1a13440cb8dd11f951c662698718a11b144421f4719818a1c640de508b88ca2262844c33d018609d26f4c0c508ce420c21f83310eee1b5c07087590c4e37a221ec3b70879403e80787829d830ee4760508788ce32d2842c4791dcd420e233843f196a1dda824c0cb2091392e28c8e4b0e75331e2e28cc6a1030e34698843ea0ff007c006812ea0fb1694346507b8db21a8c34f90798bce0bba83bc6d91ae941a606590689caf351c7fe4d9789ea0b5472b47098e121c2c070877b1b2d41d66f884389b7f1be42888dbe9f1f017c83a4cfb9a8e33ec6cbce990a22365a08dc4f51f1d017602e811b02a541d616b8156a0e7005400d839101b2113265ac75901c203140cc819709ae32d2838c133033141be27a8ffca0db11f46938556a0d714cc4d340cf891a033a7f9c0391fe541a619e819893870d0c4e150678d6605d418b8ced1c19419629a8dc11c49418e1c6896a9c8312cc72050618a6e1b0282fc47d0aad4176356905b8a6e3ff463c86c0a0b31c143a550578a6612f280cc6ad0c1a4062264c32506d50eae1d584c88f7b11e403087bca09b10a4210844a9bd341346f450558e8e1e2a6f4c4671bd1414e062904ea0a308ac5f4504f9bd2413626b843aa0970d0c68b4e2582da3892760c71501c21d7c3bb8ec10871412636786d10c4e0cc482181970a22145c2a98df10379411e2888552a08b0d3c36a50438e2a03843af87771d85357620084851ab938960618e24a08310043b7503f892235726b3c45f1ace3baa6b4c4e5027a35a281ec3c509d13cbe0ba8f2ea077090458f5039804a16540d44d4383aa01623c8c7411a8e3b9a39acd431b1e14446af4327864e1cd43c84def87723b9c3bb87591bdd384e7098740a06f00f464e503594ba2c140f38b16a06704dc19d819887330e64001503186be2cd2817c0e10ed140b67c28ca496d32dec3658b68a0573d8c5ad5029836e06d41885027807a3ec2812c33d06d1408e1dc845707a91eb62d385a51a911c663b187190325121e24387aca04311640658e84a03f0d0468b501d8aea187280dc57f0c39406619186c09a2f14dc68b501788d610427c7c5371f1d40560238020a02700940d44f2b8072026c1258f2b046d35ae6b58196a02311e4079500f8e860d9a806c32506cd402e04c84088e2f014406c41958e2e06523d8c4570f6140261d08edea00f0e841fa50058a7634da801c78106cd400619086ad1c121afa7ffcd271ff9359e6b3877a9ffb14dc2aa450f8c26143c73b4ffb9a9e22727fcc53d0d8214542084ff7893e19ba671c45919c53fd619b833b12d13fce1258fb69fe30d547064fef9dbe0e3c7724d819b020d8a7bbc3bf091a3dda73bc53d064a39da301c60308113fb63138e0c9a4b0cac0c744f989f23492667c391199d37763ab8d0b1bb93fae2d3859d07e13fa639e83689fcf02ac3c24d6b992603ba1d6cb6f075a2dd236fc6df1ad533e609b8cf89f5714f47d5436586ca33e43d5c73b0a321eaa7f2c74d07393e2622d80cb1f113f3e2b58fce880f0e4c2038d129fc704fc1664fe1849218826fac0411be93f7e0308a5c9fbb183c3254fdb812e03627ecc111055131f60ec81db00aa31f27ebc1810a613f561e1844888330cb43104415882a143420c4fd382ea1acc18b4fd18b4e17dc30d4fcf8aea186a7e6c3c300ee0fda7e5c0c508713f2602380889f8f) (q (ReplayFast.packedGroup 6 0x3b9c416882b1a5a227409d8c8706ba04a44db84ab00fe26c408b80bf1b620cc41dc84ef08c636644c289bf0642352c4ba82b30c4e18ac4de82b50e760d8c1698e0312790ad64c286ad136e14ec415882d0b9e342c69c84c08567152c21d875d0ec61d0c394836304ea0acc15a83bc84e33b9c0948db1066214544cd90bd1b3209c44c5899d133225f465b87830e860d9c19089a284e344ec6a58d99217a266c773812900fe04ec64380bf1b620cc415c801300322054413911b101635c440d8d9b1016203c19082ed0fe207447798363196e1ce422c8725103e09c405a822b0ff90ae685e899b1dce04a409d8c87017e36c41988d2d0572264444d84671f961d8c3c18e3885733b9c6968d4b1b3242f44cd81170276321c05f8db1066213b42998df3135e22444478e6f08aa119422c889f112e43341ca84bf0ece1db4392872d0e86380c15c88829cdf352c7738d2d1be6223c6cc8891217a26bc08b813b190e02fc6d88331196e1de42e78e6f0cf63bcc67f88829de71e0c3a187770e5a1c9415cc1d105a60d8c13882f9057137ce6a590bd027636c41988c87017e266c2338cb70f063f2c4b58ee7022e1de42e78e6f0cf637cc67f89349be71ddc39281d1223a3bcc4ca49af9dce205440c8d2d1125266e03f8ee7104a208c6968899025226bc29984ed0a2a266c08b913d08aa11cc4d28df3219b048c09380ad219944f603f88250276321c77388231a5a22646d88351131e04a44d78515133602fc1988cb70f063f2e3a186ff01e2016c7e58c7aa22b0bb40b2451580fe14547738825104634b444c813b190e04a44d78533017e11e48984ef38eee1de439285cf04ea39bc3138d398cf644fa28ac13b1ab204ec64380bf1dce04a45038eeb0eee1d6477985150772117c21d8f690f061d0c3bc8d0b0b9e13cc7738129140e045c03f813b190e36647b3913d098219ec69c911b0166207a69cc13b1ece36646d883311a71130626086bf222a264269cc6270c5634e489fc50b226d34e64ca8d39130d44f63138833137618ac2858e6f138219ec89bc6d921ee1a7a4ccc45908ce26640598894940f14cc50350b182be03d46434ee780fe04ec643850b02be011c74e813b190e142c07a815e854b0a942bd86771cf9366e41988351a25281e29b89ba8f23151409484ff216101fe85e8a070f22142409d8c87227603546f1881500fd281e3c885090276321c89d80d51bc61364503882b00ff344c0af807f004212dc6cd4a078f220efc284813b190e44ec06a8de3140e344c0af807f1b26008272dc1d1162d281e3c885090276321c06987c31a96202c40d8ee702be04a44138533140e396c41790fb1cb1281e40581b3140d3b9e40581b30a12021c503c7f103a2281c6cd481b8a120b441698165010e1fc23c8c13b190e034c89d84d9017e36c419891371056206c3e1835108f220542858ee70f221e0c16886ff02ca016c078513b82763d9a89bc13b190e03546f18d13226d1e463c88368a2730c847ffcfff06cd44de09d8c870a1634cc0af82ed186144d635c8414a26717ac56a5131a17e10fa897c33106cd408e1cb9022a02301848084fe98e163fa27cac4d31ff91c463888f94a25b05b468b45b98ad616e4346869ea2573bec75051298a0e366a893c37106de2fa26b7c50b014e02bc84b806f1ade344c09c8d32a12f37ac0b24ad58a0e0fe2567c1b703660b1a566c58d212d2b2e0bd86b306ae0c5a521c4631486195c5658ace94872b5456683d114852b2e52083d11595449658c8b35047e2bba891c59d0c3519a687b8668a2430c8487a508f85ce142c6ca86a30b3e423a88fc08718f5447631582749bc704f46f1488d911a15527b6c16d1ed9446e009801901b9446648883211201445e4828397121544561908982a22705bc0d08976a22304ec6434d2582ea34927facff506720cd448944098d8e0264204853080d31d3c37b806890d321a45df500ba01614c280ec56b2039404e2cc9012888304fc09d835a881317ec220840899cf199c1484c898a823222607cce70bd92e665cc8c0f17b535a632990f6806b13fc0948edf1a2a15140ae8161006a35a20dfc02d037d08be010817d045d443e1a78cf518d61b42722c3b908c603147225095a12a167c711510d8ca243da885c0230b160f4425d839d221341542e6510784a62f5a876d0ed18f9441617082c89df700dc77d510386920e0a880c471087d395e72b87b8a1ff13cc2358fab21fb31e475e504b82da412a7cac6ad06463e52709ce1306cd43ee693908c9b8b37142c350f98a06344267bc33906c233dc86750f78ee61abc79d4d778a6e13d47098d76a1eb0cd41b34cff85da337226cc6db09b114162828cfe989704f403a8c7a975b312c5d6824117e940c650f86cb1451359e27983b91acd40ae2ce86a08a37116475e851b0eed3d8e8158f6320622d3265cc597197143ce2d083b2a1e3103c1e6839aa1df1674875c23d0c3932e625d8ccd19721a1a341c4bb0d06333221ac63f0869082610490ef21d511fe54e8af704d22bb221ac43508fd33966728b2ea1df1a7434c85bd03b607741628057142613a217dd0e916b60bcc17d8b1ea1db0b1466d50eb8d322c5a874c2f305f22c82873c005197d43961bd8b449fcb1c7c25d8fe48413086c1048b08a1c72d04551826f1611438600780070119) (ReplayFast.packedGroup 6 0x4576816116320b6c1068211164e06e458f8a4d07a231ec59686b9134506e652683d1030e06e216dc00115da082611e8ed283732b6c5268b1d02ba06be0a788d28353168c2f14161963200045768029847a2f5a000c607047a1db41208b1900022934080802906f2048610c828a821301240ad808880cf102c1cd4029837232941208b1900022934080802f0b2a181c4cd876d047a0b6c413802900ce2c940908109198a103c0b0871f0e9a0e6c1e483cb164e1a4c10e8e1101210586080802f035243640f181f3160e2c9c78d804b1b4204fc04683ef02c104260148109035243640f98b07164e3c6c6d08d791ddd042638e87050b5600a4080802f031a06140d780bd083e14c4339868d0972047c084810b16360c1465041218482181c2ca8b19000229340dc8ca505b6019c5928827005204040908209103e07cc32181a90e421cdc2e485b10b6e424458341218482181c3b689af031a165458c8001149a0b6c0338b25104e00a40dc8cc5099e12ec207839f0e961d3459787050e3e0df409090dd05b22642104ceef043a0f9c7ab809080cf209c0808067135e00a4017899b0eda06e411e8209017a1ca4007899907ca12fc0454209830a063420584250836331429884bb0e1a1d2c37587051636047c182867702120aa2033c827020200bc4cd876d047a06340c281af017a109420d85310ce642b42cf8067103d06be0c680ad013219cc0338b271dc2167c8564067805207cc0d4871b0de6019c104832f16360bc418181af055e2c8216dc607030e1db2033c37d165d000612086070eda00040338766823b0ac416d835d052100061208b190c0e1db41bc823d0002086c67240018c0e06e40008cc5103e04744d783b30c2616621d9c3d103ea00942ca839b0e9a1c7c809411d8482130a000c2410c0e1db408e8001030e209c0a78b1d07662cb4261c691165d0ece1208b190c0e1db411e899b023a00040c38827029e2c741bc8185031a130c58d84f91282086c3ae881f0c860eca3aec6070eda090408e8187104e437439087370002053c58e8b190b2a086c100881f160e16dc2e444f9807608f4309860d065e0c1404c8531083e02f449c82871355130e303876d048204740c3882721ba1c8439b871d0f4e1c14000814f163a0094085811f09723c243068b2f09861a6459344c3807615941e483d3075e109459243b3965e2c940828ce680030904303876d0ece09042ca860700010826182832e800300ec0128001035104760fa81f103ce2c9c1048b1c80031c7438f87050dea00041e48121097243cc1d7881f084a1d72033c1b9194a07c481c871f0dea1c74382811700b605740a78029023a00041208607163200a40a781f120721c74382871f135e0ecc4cc803b118a1bd43d381170792130c2128b2507a62c9c10290f3160e13e402288db08f2019a261c59511aa381430984b90d0d0ece25d8120823b32940a781f1022e016c0ae88c520721c7c37a874d0e3a1c14014824116321654303811d164e167c1028b07008a01b403383b3198a43c459286650857237430688de87670f246f2803b076610ac21284c30aba2c9423c88da823b00a400083c907a20f4c4cc8b25084a3792000c06d00020472662c99915f132965798241163931ee11e85ad0bc52df63a786f700d92bfe5768aff04862bd24d7cb2d04822e0a4cdca09048228424cccb7304822c8a413cec915b516662cc83d103ea404c38e87210f4e1cdc34085670b99207e593824116f9206e01d83b1194a32f23b6c76d048a40ea3b6cb29047e2d8a3b3c18715b51d8e0198f5a8ebb0f4c592475b8af61a32396c37905151a1682a85648b13184411e8685141644940c681850b1232ac3114589830e2b742d38b390b4a16742c4823d00562d0c5778b3d0e52293c0fa901307a23f92394c4bb005600bc05e800f0e5243740f190e121be0f240a68ccd20b20482394c4bb00561c7438f87050e9a0484666814d0792022a342ce6b0c2308f458c8b3f141609041218aef166a00e40c3818d017a2b746e780170e521cb430880390bc639c42b785af16862ce425d802b0d0a2cc418282a88d0b042c33886848e53061c11e86130e511cb60c3872995ba00e42f18e710b5e2d0c38390a51671152e04082b48a2b1d647a844d599163672260cd8b06c112fe7bd83ae81d7018423180ea887736e427444398a16365466286a2877b0b7c16642bd82da0c840ca42b9825213fc0b142b58a16445203fc13b09b209c403f8d5913250ace1dc8463087509d621c81bd076e189c27485271e7501fe13884d91dce20b44158d2d113a04ec6438123024e01fc4d882b3133e09d422a8469137a025c284882b01ba333c02385e507f109d613884d9137e09d426c8ee7025209c44db853b09aa134426b82b3133e04ec1ae81171b620cc46cc8d4b130a25d419086ad056a0d8c39c873b0e5a173c68584c10cf633fc85d82bc856b0b441698c7b010e24f213ac27109b20acc4cf8ee70276321c09489b700fe26c405f8db1066236644c282b508761d6c3b18d0b0e861ca413a89bf0a760c8469b83630cf60b446a58cdd21750ad626c82711b620cc403f89b11dce36644c282b3133e04a4313862b137a352c4ba89bf0a1226dc415882d0a760c8415a8d0b1a7234da15ac73b06c60b441698dff0bd624f2159c27109b2)))) (q (q (ReplayFast.packedGroup 6 0x3e044ab4095822e39a2035c3611a4e32da033ceed0c4500f62ce864d0c39000611e86070002019c035803d140a2bfc5778ca515f206340c2818715ae0254197810b060601a408080b3149205740a788d50c26237a085c607000200f457f823d012a0cbc577806715f206140c68a0502160c1403480f708fd042e000803d0c0e2bfc11e8095065e061469f831a812b000401e860715fe0584577403d80d6019c01e81b9167202545b78b51047a00e4738818715be3d248838a5302ba053c3508667085502560c381c516a208f456f845516723d245b8820f14a605741fa83d3035d00f6033803d048608f42fe8b5c80d7019c01e82430002181c11e806b15fe2d7459a820d193501ae03585e3038a16bc63a406b95de042c1bc8095153a04345758267160201ac148410d8402043204ac0bf0129042e07b8a9d012b02541358b00812b2a741328aeb04020de4146806b8caa2c12034c03b19a6373a033c001047a0ecc033806900d602540d48b3c812b08340e2406b95de2bf41bc821b00d60a32034c12100b6019c1d9803d000208f414a8aef194a2bf40d68ad702ba053c04a8aeb040a337c54e806915f6199408281aa80d3010c0138593079a43c40738068812b2b5c0a78aef004e164c1ca838b008a07ac04a8afb079a2df4878409595ae053c3328105012a2bc40858b030459042e2cf8675031a42b204ac1eb029e042c04a872f047a047204ac095153a337c57581eb053906b60c383b2812b06b404a80430dd10a560908067076607e40c3823d007239c45bf8b5500b60e54570815d029e12ec116c22d11b107e611e81a88243019c1d9823d024207e45278f4914ad07e611e8f21220e2cf2090c001149200040338afd047a0ecc577821d020204840d5c16105290486033800115fa2bbc035c6631609019e1d98001047a019c1e883cb030e06ac03581c5041a084c527406b95de29241bc806b024106ae03383d1076600040d58ad7148e441c56e41ab800206ac03383b307960f4457d823d15de01ac16d8b048357019c1e783cb07a20ecc2c98607047a31ec0d584bb03f2293c59d81c50206078c0fe86111612102c2db870d0e961d343d3878d0d0e18342e441f98b86441c52a81c500d6178c0fc85e0845b063426741f98d4213f42818667113626dc4dc80f31daa417a0e9c4cd11b106ae5a1910714b501ae080810514a9019e1d9800100ce01ac0e28aee80d7019c1d981c500ce170c1d98395007a000411e806b15d6043454e81ab04d611fc580836f1e2e0a2c1618101020a32945248afb07ea07dc4a641ab800208f41d9806701660a2c0b0c37d1609043604b80f70e2e0a2c1a68f1480d700f42f881ad000216dc0868161149207bc132822d04ce01aa0b0c001007a019c1d9823d020205843968af282c300bc2e18395047a0b441328a9d012e30c40238fc9017a14240c38d010f2a036a086c001076600ac20f40678766000403380270056107c0b0820f021905860e98a4e80cf000411e80670ace16dc0b08aef161200e40fd81fd1ce22ccc0d58a4e82c3019c2db8567000208f414c816100020ecc03381f90b6e0a6402180bf0b66078c2c9823d15d62c041008ca5073643c457d8657020a0a441b7847e87371d3c37b806d029e107a0fcc5b30b6e078c2c9839b053207e454e8aeb160203dc0288e9d088a2bec321868521e107e62db8567047a058610681f9161600e4738816116290e6e2db8567047a2bbc0e98b09007204340fd8e71166606ae0b08b4280cf078c1d98001047a019c57781d3007204347388b432216061c56e4067873a06ac0f18593047a0e6c0fc8a9f0b9a00e404b80f70f1602f43a38066873700041ce81ab03c60ecc2c9803d0be208f454e8aeb01ee014474e83e707361d343c685cb0c762c141be829087cf10cc54e8593081e183c57d85cb088a1e2458087510c590e760f183b30b260e2c01e81ad0002025413283e70f121e2c3c687470dea0e741cd840b07de0a64021806d0dd2046420681f9083f061c56b440d830e2b621f7c1e300022bbc584858903fa03947858a4e87cf078c1f342db86fa339a14cc299149607e452442998406083c57541d3847a2bbc0198e71030e2d0c16d8adc8357078c1d98593007a17c40d68001047a08b4132826704c601ac08681d30b961e2c3a3839b0816103c0d5858902062cea0e9c64303a6083c57b8afb160a04041b78ce683a742dc59b41ab841e2a7401781011bc1043611e8a49007239c40c38a5b05b6291a035c593071601141f387890f161e3439185690dd21d1c37a81ab095a43c4566839d00da01ac09a82990d1e183c20684f1023203bc37c86fb0eb204340de851303a6136a1f3c5930b990ece2c9803d04860004303823d15fe2cd401c83b303c6083c10881f914a22d84586802707a216dc1328aa7012e03dc05e840b22122b321d9c6070002082457f439f847a327216dc02b0b260e7c65c86830e9a18342b3878d0b8d05862c9802703ee05841cd86130c1e1a04395856482c31d2c3a687a70f1a1a043068564807b000411e8aed007a2c7401c8c9f163100f616d816100022bb411e82d1076632740e3803d0066168c56d8a4d1c6e2c9c0fb814f11890ece0008aed18f605841688cdc873f00ac66642db80022bb40dcc23d0bf905860008aed047a05842fe8b2282c3) (q (ReplayFast.packedGroup 6 0x171c3f240dd81ba171e36c909881bb119c36c8cb50eee171a06dc54f094a005400d80db104a1f1c23380630afa15c430d80dd0d66031c56885d10fda219429a8de88ba3119c0a58dd10e320cc47f6414b8fd2182c3f740dd8ae215f430d8847109e1f9442680c50c162b4204ac4a70a9e018c1c7800d0722005404a84a50b6e0374422850707e60fc489d85eb011102560a5882500c61f1c15980948acf141c1fb4095908e210c2e3877b0f061d543858743012a212c27685d11072159c7a185070fae211403090228ba344ec26087d6812b0e3c27e8edf0a8a159c3eb8f45107213d404a44a7853a0af206ec54f00c620943e584670792129c031884d0f96209400d801501ba3acc6e445c7a16a213a15ec06310210ade2a18f4485671b646ea42ab8cbe2dea14ec6b3072612cc0ba8e1c83272a7c5508267155d052e00d80150dc20d4406e811c81c70b7c887408f86b236440a390d080c70af440c8825011e064c23380e50be2171c178838f001a15f400d8579002a0acc045814b0fb2038c3e88063047603740ee80c7148228cc5188a35094e099c3328a4281c7038c04780e50be2003400a82b3011620940c984670b8e0bc42be801b0af208ec15580c703c20a720a5c2f10b8e17c404781930566038c0a580e5001a005404586dd104a119c2bc82ab03c238bc2538b7a85570ba42c0801f069e0aa214ec01b002a03742be85791c5e129c31c8abf1572099c569414b9efa13f4072800d002a022c412838f003e006c32a80dd02961a5c09780c7145e28fc52284bb1051052e2bc801503ba15f400d823b0b02007c14e82ab018e28cc51c8a31146e0ac4133810d0fe9038e04780e50be2003400a82b301161b74412819308ce15e42b884e1056e038c353814b0ba217b43288a550cab018402f87f68ba317c436e82b701c61384353857d0af217420a5c82508ce15f42bc814b0ba3179c31c414b8fb203940068015011615e42b885ed0fa219440318a5481c7023c2f88015003e0b840a5835101ca005400d80e285671b742f885071efa0acc15bc01f002a411436a835102950ace2838f7d011e039432a8eb283bf141c15b4193811e03942f885c7057a0bc4412800d0b02007c00a88530fb61b740c983511d0214bc15982ab0ba2141c0ef8089056f0ba470f41df8a0e20fc1c783910af200541fb85eb0ff2077c02f8a6f152a0adc54246558a0e0e3c00683911c7a1794174810907ed17462e3808f01ca0af442988250be2064c1a886dd1d0214bc159883f0fb6003400d80150116217c03080dd018e0cfc51e42b3803600540a380dd034d064e36e87db01ca00342bc80150fd605b4062813303261c4c38582b30c4e411436a883f05b60cc4275850703c23e3c045885f07161fe4717887085671fac3ed813302da03140c987150f361d7c2e882e10566217c2838e530d4e21c42e184690c9117463ed87eb026605b441f82db0682141c722885e8b3313b42e844a396b643a45a4410790da178442e408f811e1f1a071c0dd2151023e32a80b10afa0bc400d823b016600342b8808f020e0ba40e480e2820f15f42b886230dba17c42e38581003e0e242cc838305120d3c79f880705b6141c43084a317f2310c17c8c2e81c715f42b8862305e2006c11d85f10b8e19d441a880105120c8c5cc408f8afa02cc178801b0b8e17c411d800d0af2005433a82890bc2038c7da82e105d2078404787d5103a29ec3f940e385121b740068581003615e42b8801506a20d3c1b680e305b6078427e868d0d4218dc77c81070ca2438a33ac57d0ae2188c36e85790c72201c82286d506a20b6c28388610946314232ac2bd103119363bb8fb88c5b14f443a418b96ce2cbc17c8b4a8307060c0c54617810e17ac7ac46118dba1b522f8c2bd10ce20622e3c2bd0dce206215ec5c70faa136441686110fc618442f882bd1ece04c43b480e10eee317c1c78edf10dd0af67b381310fc60cdc15e45f18c22171c41287cf0c2e14dc3168eeb0be210fa316c16d066e1ddc07080cb032d185e2e387de8c23171c89d87d48be31f6422a84651c9e1f7224bc5030dc6125a2f0c49f1c9d171e41a85c7066e05b468b85cb1059171e2e387e28b9b05b46da45c78b8e17322eac38f0726151c21845cd9a9620322e3c5cb0b8e20d22e5c5030db634422e4c2d906d5171e6bb882c8b6f37546a986d91d65085e10b90aa8b631db457f45998dba15a61a883828acf051c7be4553a17e154a2b2ced5213d094e1298cb28a27186430b44f98a061b6c34f421384263ec226dc0b30c41133e74b8cbe899b398c11b857b054d130e05f8c8689830b5484644bf826a018427b82d5095b3fa40ab447f83ca300a215c34f05c21b7411686d0883f3dc4767440d80b6379a1f7c4fd0f690f9e27b8d64879f0d6436a438b8266030c1c5819a87673ad4738439d99620b2a1cdc20b1e1d0b260628ec1210e426a154c2a905910e2e6498f6a860b0d1c1c1403f810635c4625815d027200fa181c5351bf90b6e00a801f02963df214ec34f05990a6627e86a6852b13046b6422d8a0e1754353421b868a433a107c6d51c661b420d7d0f7057506b678b8c7d0a4e1b3a0d5cbb5177a0be45dc41a9896e12c42948e5c82c313d4090c1351f1d04760d1852f1d01043627a805f08ce031c07886f90df61d643be8ec28217) (ReplayFast.packedGroup 6 0x21be4138260878f004409c83c6887b10f4340471b87261c6a436cd0d1ff910d621a8ac08c7315dc31c422d845a1b3a433c2d312792196269902e8c7315ec31c448781a6121a3d7c33906cd1e6623886468e6b182c39a41bd8c8e1e5c3cc87591a161ebc0de48618a12020c7bb485f84b62e12071c34f01c5118e7768df687733e7c25240c5818a0ee42318e148e9f1d3c368485ba1461b3a42cc2e10dba0d3c1c3828302852136714905e909711f4840484785ce3d8241fc6cb16c920f68078e588fbf08ac3ef483988a6018a414c47d1e710a2e1458c128f1b020c3c6447f814a0c320f5c47f03d600cc66048278072072a228c63308a1209627a888c88a3034c248844f08a214b4829481f97c22e7c11f8c0a8ff302bc04185091b5e3fbc7cb47f7847e2f7a3faca79047e29c23f7c23f16311fb66098e6d174d1fae1c883930896018a3f4cb990fd22e8c1218b8e8fd32e641228f7e89df14e427747d78fae2e5a3f2c46d072e10523efc0011651028e1198f710146067a3ecc0331e4239c435043b387663522163c7df0fb20b1c64b87dc8fbf1a843538c9709c244123eecd8705991f6e3ed8b9a8c03180429847db982e09045ee47d983fe329a3ebcf5317b11f465c287cf86fa2cfa3dec175062d0d2e23e8e3f18b109f623e90bf18b1062e23e864a81a3062c1a587bd031609f413f8277066224fc441893311ea05b40618d6b08f611f423a893701a224f206ac0d518ed1ef61a8818a8ea30c4466b83168947128c4448471110d128e23e8473129d062e36e818a85f7128c17d875105ea2c6a068c0d112711e9e23e8e648317062c19683828287050c368418b84ee0de41bf83731a061b44290852f0d621abc055818f04763f640c589328d9b14ac36684528f2b300c0f88ba08f1b14246d4478b81a642a23c4c47119511db609d815e8ed31acc18d47679fea1d9c19f834512351d9e4e1891482ff08d40bf82368ecb141c36c8da28d8b0ba436286a08e230d5c388458f85de348a0ddc58f03ea06ea3aed0a10d3d150e2a18d7c8eb713f427442a9867e0d0c47f41438d5e1acc0a190450b7e0774008814905511d4617d8b468e9f1abc69a86d48e9b11c487e8e7e877b13f41de471b8722018c371871b0c66114a1dec3bd0d161a7a071c0e320891d2e0b6901e8e934314635459f98f21aea1dec5a10b3e3522071c2df077a038c67a838702223c1c0ae474792ee11f445247378012023239ace090d811cbe19a833912d1177e19e8335120108061008c06845b177c7a1822c8b770cd4460422d8d5e1ac4293813f05ce142c6ca822d035e1b142dd84388e5b0cd461d424f849e0a6a395c4b5096638c2394c1fd1e251c8e27284dd02c91c8601784b3096e025c80a44358562202a207c4dd0a61039e073840f08691c7e23c847d13d51c762588fae8e37005400d80d88e3342641ad471789da0c0a277c4ef1aa1164e2c9847508e222b22c9c8ab08fa27a2187c9bb072e268a186c30f061910d62c983cd0e921d9421a471182f63882247c063091e370a386c0bf03491c1632b8e888def13dc3de42c988c60b2208ec35102390ef609f83bc8deb0ca488145938b2643c2379c6e51ea9166629a85988c5b14d4316403d8be600f2342c3930d09084e01982128de309547a4460384be3b12052c0a50c050ea62a183a88dd73d2c03146e39e9a018a241c48300c5075e56781d68d6b13d46b04693818e1bc202ec4f100b91a3e23a8fdc8d0f13d439a417f82fe3242342d07300c51a0e27a8d8e8d030214751467983c219d602a8cba8cab16f415d464d8ad615dc2eb829985321a32322c16d1c4a17c61a187108bdb1be437d80e10efa411a2f0c19506ce134c83645d182da14dc19090028b6f1ad433c45978a8e151465e43ab8a860eaa2cacbc1173e07a460f45798b2e1a0a0f5c1eb18d22eec0f5c1eb14ee07bc60141eb83da07ac540447f8af211fc5cb81ed174115e65c58bbb03e62f0a23fc1e908fd129e2b6875a849b116445d41799ee205e20d1c24d1ee2068a21bc5951ded0af65a08b3f0c7a2cf20d1c2bd049a05e60d1817904650af6126836f1ee23b2c871419796d62ca41318b1082972e1c5bd863f17090376065833d032d018e2e580631059036e0008b3e80c7018c2db82bc812b13d42608d271d75018e04a84a701b603740a5882510ca119403188470c563acc0658ff11c1a20f419885788297129c04a80db01ba209429a8459029610da2bcd043219d10de41284590a6a0374031884d1a06215421f877701c23acc7f880cb206625da0a5c43f0eee1d647c440dd8fda209431580dd104a1fa43f6814b08b20e3c1c88def086e1f9c32285070b860b6c04183f681bb15f42bc80630fca18e47f840db812a129c03180db0ba2209403184a7012a036c2e380dc820f07cc53040dd8bc2211c42284f31f721ddc3ac80cb1ed1036e2f0885b00c6209431380db01ba1fa46f787e681bb178406e885909e6216c41286b30db2412206ec5e110b6209431385e101ba0e3c76f8535020e1ddc3ac87b11039041e6d9904f0fbd037631d80dd0eb21ddc7dc8cb709e6041a06ec6272041036e423884509e61ec43ac864c812b129c03188250f8e025406d80c701ba189c2f687190fc917b6313882508ce1b646618331213a1fa43f78e851be242d206ec0dd0ba3))) (q (ReplayFast.packedGroup 6 0x4a46788a9080630cb468182e105d200c41ba80bb016224cc373893d094604221bac0311a0602c4174894105d21b9c49e82e105d60ba4462837512621d2c47a437589ea3ff43bb80e1128623dc1c6888486e71b74741410986a21b7408e8ea70c220e1477f870517f500c6058803106e60dd45a2408990f6212c45f4031865a2c341bf82e905d60b8419686d50da23c5c290852f031e02dc12a9035012204240188fd501112c3636e838495233dcc0b944cf9522133a48bc33f0686245a089c113054d2c2e19890709607076c0ec857719952c064bb8a3f11491a0e08b811a845f357c341400f89ea0e346328120800f006c0078007002e40a4117478989ea04cc3778e9882c711c43c48edd209d00466588ca10022058a566c67b10d91cde3138e868023004439b48a9936a41044d140c180363cd2001c0c100051fe623e88a881cf039c3fc42b196b22d2c1588b16948f18f461147d98c6e179c1428fc30b5a07343ec800503c238ba51fc05f0695218e02d834a8a8712c42a147518bca3fda266c4cd0ea1186630c8862940b3b5480847f9948e2cd2103cd53159a2b2a046c207011919361438a3e8baf175c32645d381661fe222bc46108ad164e0728592829305246a141098432042207ac10301ea281405780a714a50f1e2e983c6858f0b8416347f99e9e1fe23aec4dd0eb9050e1a7814283d7078c0f542d785ae2f2257fccfb0e820d9a57ec36f20a1219669b886515d52be616a8f2693b713b44ed4af78cf62baa579cd09203121b629b886c95d714dc575485b8db23b2c42d4af1996e3b7479c4aed89fa1a7a243cfa309ce121a575ce571d3d143e3cf8c790f3e11cc3bc87570a1d2b8629b901908ca399256fc6130a7a1b0a3d3c5370f4e406256ec22b1da22f640f28bb48be305b42f88fa894df00045c246d39d961b4a2b0c1e914dd14fe29f8560852b0b5409a833305292b6e0c38cfc954314ec550486590ca1eca56cc33d0f552b5e0618aa295a718343e84ad19b723172567ca4f167a07d457747ad89621eb2566cdcd1d1d1eae306900d032a14443d54735826614f419e87350a320652563c7571a163fe2560c23d065d2afe09989e49573293c59c83d116792a8629e89a693cf150469d855c915311c4454426d84da279a54fc2df01110b1616284e8917b093445e4a9d885212a2546c0b3016218824f7c4df1dd9115e4f789f113ee115c4fd42a382260a8a4f3cc41151a0f4461e446193ce118254ac4fd0d121a7a0bbc14102ed28161c8839314092a4600482a2951f026c68d43c588960f1471546cf8b4a40aa018c0310d9d2a2e0568d131c012a160ed81d90ad6439a53cc5bd1e1a015c53c45bf8b7e325253dc23d046d10de21b80451e3d1e1e1e484a8809301243c341c7838e32742b68e6094f301546074a77979e2fc41338c448b2711ec2c94a71851a02c41494a5b975609045f9426d84da30fc1e98a8a84d309a452d426d87960f34547426984d22adc1318abc84d309b41348bb694cb2994548824114e5296e5638bcb04ca2fb252bc56d0b2d1b4e63790a30da5216e2e3885a8eb712c43ad49678d1233ca23fc0a508fe259a2dcc5770b71193632686a094a736e46434a519b72069a165c78505951b3e6d3808885331a8436786af05310236025802f020602321d8c3c9076122de07280d8821300bc0808108915f17fc1f547638a8e35f21f5c2471c850f7e2a38166811b042404683df07d613a223bc4770e3f11cc38f424d849a22da12bc5a904ae1d8a23bc47708e222ba23bc8b708ee22aa4e6c9cd03a22522526c8db05aa25d251fc0851cea17a474d49ffa11e22b24fcc23d017927b6283809288c311844f6846d13e527960b68a3e92cf33a411d4925924a182c494496592ca27fc75589f892cb27944b3860b12c9065e000819690ef15bc2bd861c89ef018427b87550e1621da525c00116c5292611e829093cb183430989f68f5b1eb44e149df86ee393221cc655087127764ee860d0c1e277a4eec9e50c262772523c37f16cd21de6e583e68cd31b941c045dd84fe21da0ddc1c10bb901b6012806d1e3a06ea0bdc17b0e29174619b85d08af31b64334402b805615e2073c37921c9009e01380e68e0b03fc38241a98a3a06a218dc6b3063506ee01281ba948b1b7484a412b89fe04aa318c6310c5e18cc03185868827115c209403f871e00fa0d7c6d9035d19a63f5866894871b646aa4a41999e0fe20bdc75f147102860bd86b306a602847f84443888613a251cc3ff147120e61c88393107128fe19b81948ca319446ff43dd87ba02322edc4fd0d16176c34f4a3d89e6155251cc4571b8d04ae09583aa946f0cf48014a3580be0b640ab4a338c663cea518cd290f3d28be35b8dc493d312544f44a1b9afa40f435b49d189621eb4656495193a207444a849a588ca2692502c44d00c527ae23b8f388f33182c3cc49e98bca401a4e1ccab0c3926be19e8e12933719ec2cc499999b60b32433c86712e9253e33d9000929b14a40d3493789c21a7a17fc5e50a0e0bfa48ac2e50c6d22ee50d8c7d177522b666d82ca911b04f4037816491131cec89748879a5e192a441c6331b0921d619c86ec8bbb15ac2ee8fc286370d5c0bd831a90e32c2459e81ef149d0f1e17380630a161b642f286950ee6355425a83c70545106e20d84270a61) (q (ReplayFast.packedGroup 6 0x56c34c8f58806b100c65584308047258c2fe8537004600d403f88fd021625541668959063a0cbc33d8f5701210cbe2fe8537004600d40858955059a256403f88fd063a1ebc7258a36859b142c19482eb1c46291436e90b921420ac432a86788217258c011803500ca0b9c4ac85fd0a6e01fc47e831d1af602464ae84ed135d019636e80e2806b00d4011806506ba0cba032c5fd0046232427a803512ae20043fe831d12b21b744b18aeb0cf6024442c82e108560d3c3508065070e08143ee409192c6255c2fe89550e9623f46ac8351023a0a8c20f4035806a232401189630bfa13d47fe87830e860ca44ac86ed0982255201ac8c90bfa008c4b18537063a0ca44ac84f5135d008e011895d059a00d444587fd1fdd008e01188c9012200d4445409182161ff4048410b897215c42be800d071e018c05986e3100e1874430880516e60e5c40140918bfa317c3c18743094635bc4ac82e705da24bc43a8954806b00d403f82cc80d31b8407140358046232447e85fd01ca024401a810b00d2257462f877701c20e344aa40698962151476f895702ea1acc034410b8bfa0bc42df895d1eae258c085867b0a6e21922dfc3370bfa17344aa4035812217f44ac8d030dba0b34175838306621ff440088fd12aa255c01a85cd12b90b3601188c88123008c04882cd05ce2322166c5bf12b217f42ee86d912c6042c29b83551fe2232447e89610c4e04fc72c82cd0eee073c39290888bbb16fc2ee89588b7f0d3c170828b8dba0e0a048c09112b205fe36e8b6681230394011835d119223f409f82e7012205fc36c828a82ff17f44b089630a6e174441e895706623fc47e985bf0599024601188c90bfa380c04889610e721d0423e833d018603846a3904681230cf41b340238122008c1aa8e55053e05d40a685fd02fe257472e8c5f0a8e1df43cd866c82ff0244011814d03520d547e98ff10bfe15140bf466d92c63fc431385fd12b641dc3cc89608123024433689568123008c343809112b11a1e4ab8687004617f44b1912d0ddb352c47e46e98efe3ff2343c33512ad19a616a8ca286e713d408f8ffc82ab0cf4716402392aa17f41b989590046317c08fc78300871d0c260402386e6256416a81350bfa13d44ae8545004605bc0c781170cd20552011c8fd06e6256416a81350bfa13d419d87090d0e055c01189631ffa345c3bb816b02d2038408f90330e06010c3fd87ff0dd119a6385877b0cd119b64b1904b0bf90dce33683730ffa23f4400835122550dce336814d11fa05bc6ac837302823972336c9551a0617f44ab874b12c519a67fe89628b3f13b4299859e80cf141c144849f0dca17943a8866d0be6019a048c34d11f90196497809100ca21e44658a5c80cb019452e45fd8b96257a2eecd750215164e41f8b668ad31524376452f8cf61ae4443444999e2333c22444f7991631fa103c357040d137e39c87410eb2351c71c44a385d635ba21ccc4b1c0e033c68943bd975a0ef45d9824317250ef611f824517fd0ece0948e8a80af015c162439d9536079c5ea438b8716307c613863f18510e2e1c586430c8230aa1c5ca4718410e065778245167d0dd61708668865b3ca43f442db9e523b6a16bc5fd07650b2e09f8439073a211a018c0b100610446004801f02220b2a107c20f08ee2272107c71f041d09de6989070841f164c4f8846f13ed077e05b8fe68113030c23e85ed0a5d00c6044832d00620d3c36e838104ee050a044c6e70111048675d877d0f361e62084c11709ed03460848d14818b1e6444b4089811225d41968d030dba00c42b483750112236c251889d018a259c27e82db0d4e20ac48689850ee605b44de838b133e077c49e90bb035a0b5a062cd03011200c419686dd0ad20dd446d889d09462614415890d105a26dc0b68f2309e21c4c3858121127a09dc0ef85d7133e0e2c4de85e703760a646ab8633018a26c2044c37500620cb436e85691a06137c2a2896709fa0ef416d86a70112233410788a512322104061877316020342107c4f51ffa1ddc070820f05523c8c47f420f9226228c41b80c31616083a044c0310dba137c27e86a7065a15a41ba82db1a06259c04484f50bba2284419891113121dcc42689c08bbb13d4018832d0dba15a468185371ffa1ddc3bd80e10e16245c1c681210fc21dcc05d8884811300c436e84df09fa1a9c196856906ea0b6c4b388df0a6e1f4c3b9808889bf0dd4018832d0dba15a468184df119a1c5c4e989c7123214cc3ba85dd0e8d1c5e27a8ffd0eee038447f8fa912d1137e018832d0dba15a468180bb04fe1c5c27a89210aaa1ddc07084df071a2442068c03101a20e2226fc88109be3c8c453492189ea09fc01885550eee1dec070870b122e04844428e3d071a242c48388f5120a266c31b4885910a37b448388f508e609dc0ef84a918491c5e05d837500620cb436e856910f6235446c8717117d245e43f874b1121022604488dc86eb00c436e832d071203442ee8277148a3d7471190a114f202dc79e83748b3f182c2cf8eba910b261c382c84b120118663218c0c8a5f11f407844df8686229a1e0c5070781128e48b8921122e0d144e243859fe2157c1a9437f975e30dc0f88a9a86eb2c5c58281e516b107b60f68b0882cb137c273816484ff14d483541c18ada070430c4031806209fc3728b448213) (ReplayFast.packedGroup 6 0x203c75483470692202c3f080d9018602ac0e887f105d20a1421a8ac2815706d40d881b3156a2adc11f8ab2814700c401181b50362002c0d98013064608ac5db8b9117b60a143f881d103ca079c4058beb153e29ca050c031004602840518e931e5218843ef40a3869a00c401180ab12f208ac19f80a306a22c82051c031046a068c051857500aa0782055c0a1069a00c401180650c1a02ac11a8179049e068c2ba836d1f362962055c031004602ac1b88afc815700348548e8d019a31740278eb91d39028600683511df5022e055802280cb01942e589bc80cb01944ca8291121e05bc04588dd0162227c11b89b302aa26e42a284b1053a261c3598d7d135602843cf811f12ed0a7603282ff1329022e058889f00ca265403f808b121d02c60068155137220bc187829d0162243a14ec00d046e26cc4178c8b1f4605046ce4237801a05544dc882f046e227c14e830f9dca237214ec237113e0c3c4bb8065132a13d426087411a8e3ee414e4237861e25dc0328995018e119c11b84df09822372187c00d02aa26e40328995105e0c3c46e807f121e3b9419e9057113d0c3e0588d4b121d02c6032899501620cf44c3912d13810bfe17f807f11ba352c4bb8d7713810bfe03282ff13290a46032829113290556032899502aa0bfe48782918162261c2e889c082ab317c3c1874300ca265403f88dd0982444a032c065001a0a444878155105e34741488351121d0a7605989aa8523270446e8031004602c42f8898682ab270436e88dd113e05544878fa109ea3ff43bd870b02c224fc174803100461bd44c380150cf6356c35141558162261c44f8031004619144e0406582aa227c11b806512ed08de03f890f0162261c0b683411bda36d407089b90eee1e7c842823682ab20bc0aa8fef1371055600689c100fe243c05889870d5a05b40188023105e12ac27680b3135643fc28d89a113660bac21c40b18162340c4ca40b1852223740aa80b085230a44058c0b100450a4627a89c10a6e0a420aac9c1001a20bc0aa889f1dca26e429984ed05230c944d740b182aa02c444f41559a062654045c0e5138214dc04581331d321ddc0708154846f268480489aa8117237403f890f09b226f444f833d0186022c0cbc7390e8203846a38f950331022e46e807f121e030c19e900d004602ec86089aa803f00344198d6f032e26ec00f899700fe244417682e7128225e40b189bf093232340454163826e0cec2768568811726b404589c105da25040cb816313460c3c2e2846d020a0eb20cbc00d10663b920b1c08b138202c40598a8d1d59022e4198fef011626fc41980910ba6022c4df80910166268c4d6830f08d638145b740c18656008a048ca071376115424f849b092232dc4d189ad136a1de41cb87570825022e250850480c702c4011401f801a20cc251401b867634f200ac32315d500361c9800d0722018c76c801b001a005430f401b801a02c42be801b046e0cba00ac6e3001b0034416848f0181003641a85370122003400a80c1032e022c0b1801f00c616042c285710db228cc37586310d66115441c86d5017e0cc41488db30eee1e0c07086ff20e20a7484f8850853b3f7c3f388451a9635dc41d42918f9a1f2c6bb912d0f920f3c3df419780c60e3c17f40c18182058e04887d48183172c41880c10176058c410860b1069058e3e3882d02c613c482f877d0f3611f41c7818b0c8e170c31387eb1072432c05f886282c720b406080bb104220d431687c709ea417c3be879b0f061bfc3bc8d0b08fa065c1c7860b0522062c32385c30c4e20e405f80f1081a058a148c38f07263d7c33d86bb0d521ab438e81751021065e3e388310a0e207427e850702c602440068015011603041c7806108f602ec8638a97072e20820b1c85d10d6281462c40c1803e20642e5882d106202443ea8581018215c42be80910046065c3e3907f063a003400a8c590f061d0c2e4836b05a20b543f9880d0c3a1a3441a8d7f0c1a022c52c40c18afa15c430e8063219217542408483032e007c01180c1053a058c5258325063e213a0cbc38f001a15c47a381cd030e15f42b8861d004603042d8411d848a2e9a00fc11d002a007c018801b001a0e1c7968291004615f42b8841f0c3a0a3c102840306a2065a20fc6650dd50476148803108061b746ad811d0d4e1bac174828e88070e1c0188023002a007c00d800d1e5a00042be85710dba1c6c30e8b84870f00c40068571039a00c414890c90a8e15f42b883870c3a05d472083290046006c2018e670b61100e14880312192151c147838780c60e3c1c88c6d0c9e4132148cd03002a0a4400d801f006200347968031065f036c011411d80c604741a884450c210a4601880630afa0e442b886231aba18720b1c7cd10a6215442b89db0f4e210a0adc4ed0f4d042e6098be9048630b205ec27f087d024600a80631e8600341c984b30722006c2b88091017a1b6c6ae86dd22760364342845318e62a7421386cb0d8e14c405d829d030a008c0e682910ece3b5a05ec0bd002a006c89d80d9021502f60488063072235741c785810ae23b7c05d8809052102460318015071e00341c9801b017a00c476f84d922761c6c06c868509523e7c30b862714e20244085c7c7158a1f8a048cf670b02142c2b8868d01221a942e1882d106220840b188348123))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c20f8f610c660f1a14bc0630b9624343cf887e80cf0a5c1948066852f241c17e82970c26244217ec8ff00ca172c48684711206185c005831d1222143c43f82fd067202541b188bf0e823fbc6a38cb712150bf62e5890d00160b4416982d511ea22fc040850b1fde37e4391888d1216060c57884070c56242214bc9030c2e241c47f86d90da228cc79d83311212189c488829705a60b5447a8e03117d0a5e18e8f8b06c619ec39c87650eb21ec448240679202244435681e10b9624344838535063a1a1c154822b052e1de417e867b15be1ee43a28301121613bc4828e3d00ce0de42c443018dc2002c2ed8689086e18c4195836d05310bf60f089070b9624343b28e23120a22fc2358db2852f1ab430985cb121a14dc005831d0e621d5c685830105fa2b7c28b82970cf610643b284fd120a445c80b42398bfe08e2369c5a921d51b3e2d4832c854b192c76e8556831b1144059834d0652002c0c3818d09520a9438046c58b9629344c946b79a0a3f4211ecd451962211a0dbc23d036d081e11e8206865b08f43d1429d847a0a72033c23d00cd077e11e832c8047077c01142db847a0b6a16bc23d05ad07060e08022837706ec0114007800e008a018c03100451a8e11e87d88d0f08f442d44cd847a1332342c23d0da519e611e901c8cdb08f43d641c7847a071a332c23d151d195611e89648c9f08f443b464d847a19321efc23d07bd18e611e89c28c6b217c0114159847a0562316c86f00450b1e11e82c68c4b08f47944435886a008a26dc23d09b5188e11e9036807b08f401e4621847a3d2230fc23d1965178e11e85e28c3b34940114617847a34fa300c23d19cd17f611e90a28bbb08f471345d9847a419a14dc23d0535175611e8fb68ba708f479045cd847a329a2dfc23d1e61166e11e8dcc8b0f08f470d4585847a3dc22c1c23d19d9160611e8c9a8afb08f43124571847a320a2b4c23d18a9097e12f8022839b08f40e6425d84ba008a125c24b0045095612a802284b7096c011425184a2008a05bc0b7004509261248022848f091c01142318462008a0e4c23d03910a3611e828c851f08f41474233847a08ca140c281004509ee13d80228a3708f43104239847a08e20e1c1c30045059e11e816684f309e401140a98152008a05ac0b50045061631c8184888f111c3ad42cb8a1604fc1738cfd1eea0b2a289c0e10e7221d2165cd710595141611e8f2917b5127e05c849e89ef002c19744df9412287411f8a1489ab0e0459a8aef19d61fba25ccc2704862f8a058c031016109660188ed304b112ce0c48fd68957233c19188de87030e0459a400d801a44aa254c00d09a9128e00684f681a3003406841df801a077a250c00d1d710f1600683c4893f0034545443b801a10ea24dc00d14a512660068a50891f00347154483801a28ba22ec00d143510e600686c4886f00343a74435801a144a0d7c00d035d10c60069096885700346dc4427801a40b220fc00d226d10660068a42882700346b4440d801a4432201c00d1b390eb60068efa872700346f54391801a3e121c7c00d0f090e1e0068ea086ff003463f437d801a17621b8c00d1b750dbe0068d2c8693003431a433f801a36b2197c00d1a250cae0068772863700346ab4173801a05ca187c00d0d6d0bfe0068c80859f00342c34021801a008215bc7570fc90ac617582a6855f0c8c49942a7801a002c6b7429d8ae6406a148c37f052207cc0fa8a88852336345d442618062390a12cc031065a008a126c977139e182c4e4417d801a1394027817d191e00820f3c5cb130a24044c488cf12d20d1468b41859d1a3464153831a805b39ac0f0842d0852079c01881851a9a07842058b3915de2cec599802d167906160f0842d085210bc0f38185141600d2016c59b005a07cc1e58e1921b5079e0f08421085e0934018887720fa0df43678259030a079a127c00d15a109360f0842d030e0ada0f3c40f0d45009601281e7086d08de0188f290dca0cc411ac0310046435c10fcb05047e2cba0f5c57b1e8e1a320bcc329006205e20f0c03100ca386c20c87d083af081453c41b79932026c0c2818d0c01068e0db81a303ae117423389f683af22f40dbc8b9036e119423488b4836f22e4459847d13e5068e4fd824d08e627d2058ca6f004502ae0008b768017002c40a80b10156203a058c1a3016206d40db81751066075c3f080a30d661da418e8a330662208c065819706cd068e055880f03460c7405141a380ca02ac4078833016207840d187e0817702ec01141e18156203c0ebc1b5036e0c6a0aac53702a9068e0ba8537036a06dc051876906560cc401181558f56134c70940ab90660554058807f0fa635dc055880a82ab02c43f085d11065047e6c4905e81b308ac066c31f17e902c62e5882a815706cc0db8359028e0b3a051c6b31e5d006607b810513cd004e13087e90045002e2bf801301460dec2b9837d006206c40d9800b0c3a196410f81eb0fe1002e006857f003a004c051837b001600642b9858306e2075c1be8031004606d40d881b70fae2e543ed82af1015028e006857f003a004c5a28379001600642b9858306de075c40581b3036e0ac2009c0130062008c2bf81b5036215cc30e85b0802700c4011857f036a06c42b9883300260a243f480b30c45004e0188023003206dc00987c30146) (q (ReplayFast.packedGroup 6 0x1fc4688893063a05844c585e5021a1b643b2858f0cf609ec7d6898f08ce031c6d987770ef21d6468586c30c0e19ac3378627092a3a1c4c6410d80d2019c03f88d109ea0c74086893515ee35fa086c06900ce01fc46886d9079e189c319810d131d0586034803100ce265c29b807f11a2224c2ac87830dfe05840a384c3213d023e36c83cf011e36446ed86330e9105860188069132e14dc2ac877b0e161ddc3ac847911a225ac09a8161013a24d416885e704f600c40dd86d90532189c3198e3b131d06360018ac0825b0ba42eb86a2823315942ac40a180d225ec4c480030232233c1588891025a260c2768c5f0eee03841c680a112d104b61758d7b059a25a2001c0670006000208cc4f5029a01a44bd8031131214dc18e81911d321ddc3bc80e11a1602844b481e7071a146444886c10c2606ba050c6dd00160c741708fc702861aa435786b1159a10e2034c0a100d2019c18e8119025a14dc2e88aff06ce384c467873b032e1e0427980c11a1602fc065851911a639dc46b8c7311a904b608c812d11bd061e08a8020825b02840348067063a2bfa08cc0a100d2019c18e8119003e2284061812d1312353c82b8511136a20f43598a3300c904b6050806900ce0c747b6411981420c74807806900ce3ff427984d318be14dc050831d0ba20d9c0ca873b0a32342c35f867b1eae260c4ce80c10eca055403240a180d20cf40334069832200041ae806880a704b425883910936014c21d4069830e002c1c383571582018c2a284fd1e8a132c05d80b70116341c24d842b1d6e4314224400389fa1e4400180690dca002c18e80e7168a104c6ff40698a8a002c0b7803100ca0784336806901422b4c4c44069825a0eaa001c34d0062233c46683510dba1a145fb400180ce01a403f82970572000446888cf00620d3446f88cd000621ec3d380650dca00c41a8868717ed000e03f803111be063403281e115c20b4a000c0010006063405981e08007000415c807f052e26442998003016611444c6898f1f7211641ff87770ef21d646858d4b0232321c05f8a3904ea141c4c5411992f60c74270907b0cf63a7c4cb400392f602cc032831d00050176059898c800726343a6899680030ae403f829702de0c7417e8001028e0d344bd889306b2317c0d389970f0602fc57586ff0cf6000c0328a3f126a35fc7b5898a80071d9484f898a80030bf415c807f052e00041808893132e204c40b897b026a0c7482e8aeb158219ec001898b0eca0ea2001c67f0cfa19ec62f87830dfe1dec385875500c211e41eb805d0dee0f9c2e182d1023212ec35083d50db20eec2da80650c12000c7b543a980ca0c6e3a680bb13190c06005803106a21b7430881791d02356c53785b91dda0c6a17ec2b9130626441a886dd069a05e47538ece800305bc18e896b12d200c44bc905d15d62bcc000867b00ca05e42c286e506da361c0cf42b98572352c17e8973130635dc4dd42fd863a0bf416a872f1a550bf662f87830e860c7487a8968857301fc15c88d885a7121c46b42b980fe233c18e8c5f0f061d0c87a429789da13d446c41af816625fa0adc4ed0a66384a034c06702b603040d782970652265c1ab8e0d19861b643138065030a01a4449418586ae061214bc07f063a0a5c46f8af912f10a9e19c8d2a852f01fc1ab8e0d19861b64313806515e211f414b81859d1e166c0698184852f0c744478af910f506be18e8973065201fc4c889bb052e23620adcd1900cd01a623e8af080cf019c0ad813f00d206bc56082e70a16240c0ba85cb121a244429b800b054e21fc28789070a8e0b4c48584b11dbe40241d482b9072a241422e805b1ace2422169c5cb121a019c034815b035e2b04153887f1222317c3be879b05a50a9e17382a6835f03040d7806310fd06be0ad806701ca0bf40328011827e002c701850b05ce06bc36c8dff0c5e211c691872b002222b217ec5cb121a01a44818901122214dc18e833510790b4e83b83c71fe1056e48880691206172c48688bf20de1df43cd87830e861de46858067063a056c03285c911ea0b941698ac10c1a403435e83310cf6383466e862713d62412169c5cb121a01a445f8903122241bc3c1874301824484480415b922201a448185cb121a22fc83787830e8613d4033831d02b603044808aeb0cf61b6448a85c911e9056e034806720ee2b02034c0670b96243419489010062244416990b300d20ac4485806502b621fa169c5cb121a22fc27a8067069e0ca4480803112220c7482e860d00ca1b843428ecc80cf244447f831d0b96243416988bf00ce240c14bc2d51b1241ba033c067052e24442e5890d05a622fc27a8d0312020bf403287a7016621fa17ecd0312021b7414b88ff0d0e08ac8938bf685a723fc2e5890d00160c74180890300ce0b4c7f7900910fe241484287830e861eba169c30112060a5c47f85cb121a242c62f87830efa1d0c3cd891115820bf443f900d09920cc416988f51c0638341e3c0650657189c4144301859a23fa17ec0b300cd0a5e47f85cb121a00c448180c1122224046bb88bf052e241c17e87830e860c7487a42fd8b96243400582fd12163fbc804887f210a241217ec5cb18be243214bc40b00cf172c48689070a6a23fc005831d00ce00c448180c1122224046bb88bf052e1de46858e9f1cfe19ec03286d90a16) (ReplayFast.packedGroup 6 0x1940bb85cb000200b44c98089121a0c740c1c9e5130905e600085cb01722b6c46d41438002172c044890d005a264c18e8143130a0cdc0b6817919f225d20bcc0010b9602244868143130a05b40168993063a3fec0bc80650002172c05c88db05ce04fc285800b1eea3fbc6b8831319fa24f44db899f00b6045c2e2875300d105e600085cb028602e446d80118db200420a1c14302f241dc03241798002172c044890d005a264c19e81430172236c17389bf0182142c18e860d1f1619ec1aa8ff10d4a00f461a41438002172c044890d12ea04dc0168993067626fc06080b911b6142c005831d1ae622741b18fef0e721cec4db80e10e4a342c29d86b30286019430686c10a32066c06589b10166146c0bc893d0a9637ec272813d080e060a0bcc1e303a20a3445d8a2721da2f120a1c6b30002172c044890d005a264c19d80b911b6171c7018a330c4e24f44d880cb215d0046701850b001608b409f82e71b2a211c008862f1fde1cac4ff40b98172019400085cb011224340168993028625d419d814d0d8a04cc18e8d83130a05de06081518f5626fa05cc02d01722b040a6800102861b142e5897513260224486831d0d6628cc67b89b08173172c000802d029a050c36289930112243418e80c10171050e2e58001005a264c18e8089121a2afc4c289bf018204cc83b8ad900c902e66c18984811300042e58151136200b44c9807f11b6022444e8d4b0d8a25d409a831d06720d8439e870b1ada267c1df873b1a1602e40608985137e03a403281431eca016c02f89a9127a120489940e98ede14ac51940b98b960004016899300fe236c044889d1a961b144ba8135063a02e40a889b106720d8439e870b1ada267c283873f0df602fc0bb848b0bca343c02d80e882ef172c000802d132601fc46d8089113a352c3628975026a0c7419c83610e7a1c2c6b6899f0a0e172c000831d005a264c03f88db0112227405c81511362352c4ba806514921b1409a833906c21cf43858d6d133e0efc4df8ac10c1a0d5c6a98c17088a3fac19641618db218cc1e741518b9600044df80010b96022444e815100ca11a405c80bf02c21cfc37d80ee82c300042e5802d13260584890898482c3172c0008089113a05440328469017202fc18e80c1137e183435983570dae189c79c81bd0a2a1e5a0a8c2b30002172c4c2843302a226fc356802d158225d44c9833300fe236c09a86c5017202fc044889d063a0a541b0899f0e721cec39e87590b9e342c38586d90eca17942c7867b04f605844db84f10a76055c25e86c300b60e5430387a50ace19ac22a83b71b49058604480b90127141c25880931d3905460a38433017202240a886d906b235d46c883cf0d5e157c8628f8682a30224172808e817300042e580b91bbe25d205cc1610002172c0a88985005a264c03f88db055a02e4044889d063a0a544cf88831362031c36c858f04f62a8a0b0c151005a2b020a8c3572151050e00085cb005a264c03f88db026a0c7419983610e761cf4685870b0b960004044889d005a264c03f88db1ada267c0a88157022e13c44db8cef028502e60058161017202b424d41618b96000401689932152321c0a3831d00fe0cc403286c506c20d5c4c2873b1a16050e4d48f65137d02860bb84a881130224031802d05662b02044c0010b9600b44c980890182261403f816f03420c7419a86c506c601944df873b1a163d940344089805a050c560402d8002172c01889bf01420194306808906f600b43e740a18dca022600085cb06522614044890d06864352044c0010b960ca44c290d300620d340bc8bf712e901a605989a880cf35d4831400180d202844cb806901420224449816100ce000435985371bd2263c519806508fa212c827896b0efa3fc43cd86271e7203020b0c069014202244498001132e030403f88d109ea3ff43be879b056601941958d528113000403480a10182185c044816100ce28cc83b85c7131e25ac31380cb068a086c38a90430e4e117c857898b126a141c34083fb0c99058604482b30001022600080c10112019c0a1c1851aa502260508069132e14dc00580891d32317c4688fef1321022603280a1000201a406089970c1a185c29b8175063a1ddc3bc877d01c2342c3cd86c10a32316c4b58ff10c4e02243cc8f39132226342328543131d0286194800081130194276899702420172001c46708f222a2000c00300020284034831d01121b6403289971582050c4c884ed0635050e0348143209623420a1c53700d2002c18e8f570cf63a7c3dc8d470aa2262c8048fef0ff210fa086c4f50f6d022600180010322028403483430112039e5098b6d06b6265c89688d10a16380c2208cfd05ce08f4456408980ca0284000806900060d0c0c88b6d06b6265c89688d105960c4c449805b0111000e07380010142000c1a186e5046e2db2001c0e70dca00c4086828506f2000a086c0310142000407386e50322050c198836d021a31ec31b414380620b1c1548c18821b00c430f85cd18320db4350410985c2050a073c31d0212039c01641098dba00c450981b714dd000e12986210d4100060018ac100c6019c0508069063a0634018889300fe23444cb84f50d5a0434032847d0e9a000462c886d131a13f43bd867b1d62131c3da83950212262a086c03100d2019c4cb86ad0a6e))) (q (ReplayFast.packedGroup 6 0xb6400888da81130004021800b05a201a436c8003057637fc35088db149a13f433d9077136e26148028321066a1ecc61d80e106b2350448640698db21504281855b081a1a9a021c0030db2010c0089077191201a2035c6d901fa1b542b68eed0b5a195c0db4069800201ac4c2835906421cb2021c003008601fc26c8e03121a25d438789850d6601a451989b080d3000c4ba893d0a26086a021c00300861b7c03480430dbe000c00581e7136202440448975121a0cec46d808f02f6141c4cf408f8006002c02181e70dbe26c41ff86d9012201ac84c862712ea243419d88db06ba023c0bd9071133e1c54691875f087a0bba048c6df0db2000c00082b3130a0c845b3408f8006002c0f386df136202fc05080898006032c48640438006010c644889c80d7236c4868f8d1309010e02186d900060d74000806b0d66426451980df011241e4177808f121a25d44d88ad719ee0c9413d408f8db242643178cc306621acc51981750a82125c2ad84f91cfa195c66c8319206211fa044c0030112150428186510ab5022606f890d1362032c552406b8db20d7400085df06b61b5431980df169e002c07e835d05de06ec3438325040209a2021c6d900060d740008c89056626141908c3318260bbc066827a80070d740cb807f011e0b4405c82b30e5e000c29b804309d613d483d894f119d010e3978ffd0dd21e0c467804312d1000e0cb807f011e02e4000835d01220acc17786d920f201ac0dd875d04f60b4400588a111be25e400181350112281c6d9809d0eee268c3ac876501d21a344da8577018e02ec24787371359022603f88df0db2002c54a86311e7619ac29580bb1d5e02744d189ed01160222035c0b9032e01fc04782b30e5e00041ae86d920f20b44343806b0a8a13f416b8aed0cf606b406c8988835b0c947c58607077901ae0cb807f01720acc3978a07052e01ac1928e1280d7065c04780b905661cbc04882d1114226244dd8003063e01aa0c1c325063e262205ccd4b032d023e0c180b9032e0244047872e830707040c180b9032e01fc04886d9011e348c0d641c18306065c03f8fff09e613d43ce88d2835b0c844678969112212fc4be4183832e02440478979032e01fc46f84f5012222840018557032e01fc46f80b913120ccc33440b98566065a048c0010016065c251807f1a9611440c181ad012202e4103835705023d8a048c8df12f226d416a845901222d4a05cc1971a9606b405c86d900022d645b382d5064225a205cc19700fe000400584a303060a5c22888cf11ae3ee43bc8d0b017106b60cb807f1a960d7417786d9050e2d120c1c1971a9602cc03f88d512de0acc4bf8d771359007e00f802d805a03fe00080311d8e0a24370838905d2082434387ec805b23444cb84ed0a72002c36c81e7131e3ee41ff84590ef2342c0168903056625ec05ccfab00c500b609980cb0eea374c359897a803f002c158807f003e00b4481850b00221b640f38e0312d606b44c78935068a0744065845917a22f4c55d835b081a03fc0c1869f1f6202e2016c01f00fe065a00fc01f00ca01fc15884ed0816002c3058ebb0eee1de43ac82b70382240c4c58f890a12263c016848d08c636aa0e0c4ed00ca3aec3be879b0c161de415b847100fe191c325862b0b860704482878d1211070627680651d761e0c3a1833d201a018a0cace5f013629ec0b3856d032a178c50a4109869e0b740844197846e0704116835d067a065c1ad86d916d9065e19e86b3146607ac19280bb032e08f44b888d7003704dc27a8549003508f619e80cb02ee235413b906e832f07ac19280bb0d6628cc36c8e03047a065c44b81771131065e19e9057018625c40cb893a847b0a045a24237838208b40f5832120ee0cf40058011119e04cc837877701c241a483889810186079c448422d838208b483b80111202177c45f84f5227108b636c88ff06e622fc2858e0311ea06b472d41eb8db207860008b66838324440e081e11369000e001847313590786319800b01d2171c4d1898909e6079c45081e1090a41944d641e1946614ac36c86330af2078422541e7946614ac36c8633092240fc2bc81e193de0f120e0c177135a070405988a0819b08ac34380cc83830cf406584671dfa0b242f680f11376268c02d89e882ef0ffc22c833d019605dc0cc904709ae41d20cbc19710e906f629a910082a3073c0a84011a0ee0042088c56d03d5005e00b8110837709ec0e041b79dc6004a0d9c34713bd06360d9818c824715141d9407980f201bc0b9818f0246100a0d7c36f027642c20bdc17b20e1069e3fa8a6080b30164010419b942a065650e8245144d064e2378397226a13ba0c8c0c304e5063604b8051004106165128530830736647994179827e0b9c285899882ef03843bb87150ebe3ee42688ce282a3064c132826f1655050e0a382a281fb1b6421b40cf85822c0a060c79503ea2e5a05cc59501fa29aa044c16f001612c467884270e3a10ac33983c1086900fe23a8064805b020c285848d077e1e3406783f30d3200fa000c5cb0002050c16881770172236c285802d011224340bc8975026e264c19d80c11bfe0192060c1510b96000401689930112243418e80c1030505462e58001005a264c044890d063a05420bbc5cb000200b44c980890286243418e817912ea219c19d81370bce) (q (ReplayFast.packedGroup 6 0x6d600084b509be06d42fc82ce839b0004063408f80022d8200ac001007207342b6808f0029042e000810a83bf00040ef40918002024212cc5230a5205d400441f3800216c20aac32502a904ae056812b09621dac27f839309d1030606081f2832f00bc04b819684a718c41a48c84838f15cc2bf861b038d0916032908b1139090e5748ae7048a2b9211fc08b0722063a11ec6dd023210a429f42378bf243aa11ac97b0646265a0cdc19b07bd08ce01881cd0ada0982116cbe10486302a10dc21b0972090c3218be08437186460542178d120fba10ac23b18ce39e2107c5bb118508064a288c71296412c47c41ff95562abc31e8aac809b04fc25881290a8a3b7c6bd84ff1fde3d043c782e302be01341ee41f3950e12bc53141ef85ce33820f5c56914f5079e0ba8547090501960018064838f06c40da8012838b07f478c417d85ca1a92068cf571dbe03446f2410f82fa043c631417d8d660d5c631817d2151063e0c78d9f02e501ae532806b048a08fc53a406794b6019a0e0c47301e61bec3be879e83772ebc5c681ef14d106ce36e860082a708340a941ad80022fd20d1c0011825065e023802082f700040d4416184aa00a401c8161096212dc391812f000205ea0cacc7b04a9058612a820d0a3a07142948623031d03e6294852707d60c62073c1b901cd016602c81b900b2039e25880bb1be902a6045802080b3138c26e80a900b21bc412a802907ed02a601c84b1096e138c27284dd025e02a4043911f042a0fda054c4b1096e00e409781b109c6137410490c3011601d419740599cd600e407381b10a4e149425a84e309ba05841fb83f3218617a42d1837d03fe178c1258605032a03e40548058832b06542e58e88832b022c02c416181ce138c26e821707e2040c0b0825d02f714a428e818e82c33fcc2c440e7836212dc26e80bb007208242f185a31f9a039a0a9c2110d4d04ce0e889d4825b0004892411980620426001851a820f000414540ff83ee041a075c64101d503f6000801481d72f9c608823f174903a6185830919a9005600a8b3481cf02b401040d988aa068c638820e819b26fc23e88a0818f2c945af823f15f5024e57d8b77048a2d7a02cc4e509c612dc02c406b94be090c533406797fa312411f8bb0801b177418680098bba17f46748232800700340f58009000600c400ac0db163208fc7358aee801b0054004800100ce0c4400686770f79003600080150012019c188800d18a63a94001406780060a14018820900060ddc1988009046901760008b34802b000c018800900ba000400a405d9cd60024001803100021b840858003001200c40008285041216c2016c2a912020d144b4401f80020e02004c05d00060bac001803100ce0a140e380011cbe00b4001809b0062019c312800d003e0394000806b001205d4266406b87d615ec01886251f823de42a38c531cf5019e001801f00ba03940008031032a151c0c4866502b901760018031003e039400680011cbe026c3128a7b0ada178c1c081a902ea0f7c4fc8009099a00b61bb8090802b16c426a865f0023087c5b3400f841200c2006c003069a003400186e705c2394c37280e30022007c061801509e6003c23c88df0a6e154a00ac0030062000446989a30be20c144be4011937e007c00180310c8a3a544c2400d80060034373890c801b000c00882df001900460068003002206cc00a400d801a22fa00ac00300021b941c1401180060044000837511ea00c4000834712020964104822b05362f647688add03e207cc3fa839b05b5004600180010de50036001834d1ca60034482400f8266030c08c8dbf213d00360008003029a003474a86e10062003c084897911fe17c44b4400f803e11e4001803100020ab40968b670022003c75f879280230abc4a04003803e000c0008c891326004446884f500ba240c0b7802d0ef61c2c00a898b00c2019c4c78a3302c214844b581351a42054a033c0030022234400f8015131600b43c186ff018e03aa00ac01f000603a44c780c70db22ac4001805d12060acc4bd8c891326004446884f50eca19ec4cb8015003e03a44c780c708ce141c01687770eb21b640728001001643146508067012626443b88117017604444c6809f07fe2fec13a819d00d5024e074809280cf19ec01687790b9e000c02e89031912264c0b78001072a3f444c88545098a063a02ec0030022234400f86d9005a1ddc0708fa900ce25ea016c0031912264c4cb85370022234400f85591b66262c23380e9131d004600f800300fe240c06186d91c06004449a896b071a0d1438a8727215e189c38c86d4803f0364001899701b2033400186df132600b44c8801f00b900b600180d9019a1b7c4c98537005a000400584a31fde240c4688e990eee079c83b80e1131e086c4b540df871e364c010402d81b20334001802d0dbe264a016c00301b225ec016890306861b64073402d81b2033400180010016128c059807f132200b44c640d981fe0332006c16f00161b846ac83511d0605040068e5c819b228400188930dc23a54018800111220c8c115862517e902e60fa8a16814326d41908980813b244403f88de81232d9c5c282451609023e04d8a7a81131a2c7ab40698002063a021c31f04561412001c003008632244df40438006002c02182d100d202242f3893d10ce) (ReplayFast.packedGroup 6 0x164435c83270c290d0628b850d1b823182107c0331f661ca20dbc2f1036d0026004820e840300241004235801208d2126c00904990cf60048a70866f0024492431980122732185c00913b90c1e004844085df00244a4429380120a4a174c009139d0b7e004898c85b700244c742a18012278214dc00911cd0a6600489ca851f00244f1428d801224d2142c00911f109fe004894684e700244a5426d80122392129c00911d108fe00488c6845300244bd420d8012224a0fcc009132d074e0048990839f002446841b98012249a0d7c009123505760048928822b002448140fd8012230a06cc545047d00a62a38109002a151401484a718f60fac0f94029831203f400a854701b201940018115037200a40ae41158012151c2a0851f03e622bc0e7844f0126118466e828c81b303f400a800b035e07cc45781cf0006024c28f81f3115e113c04d81890a8e1504291852101b2115c04880af02021a6434d8ad50dae29042738cd1060e04520e7c5470a82147c0828003077106be1068208834f161c032415d82ba01942c38b8316e62b8c52c84bb03a503f6004801501ee09ca00ac0fd002a007a07ece5f01f9020e041801883330c940e4419183f2004a09fc1a701bb0fd400c4087810e0062065c33d0196119431590430332037482384d70a2e41d208fc401019b382c00c40798a360c940d7401980320192021c0b7049d006613680190b96267c27a813f0086047c04a84c10e82351c82f82848033006406683571b62234a021c01900f218ec0218904803300644be4161817e058208fc11f00fe033208fc26d027e047c16a88d2823f033400c811f040e238208fc0cd04da172c4cf811f064a268a08fc26d09ea006431d811f06d61d046a38ffd1162010c4eb40198032073a0aac6691ac500664d1826d019a006409f83330a6e35dc190883d04e221f2066c0791209006603c8905001602cc136813f0632006416a85cb133e09fc27a90fb0aa90066178826d019a00644cf40cd863202cc066826d11d623b447784ed06421d32021c6b306ae0c2c3c58f6f05bd006600c804300c501e603c896d1346064413681cf067605540314191912a06440e7c5cb133d064609f9083109504fe03c896c817b0cf47d240898c16072203cc28f0b96268c136899f0ba225f43598ff102ea0d5414d8627045201e404482db00c50226136906f0eee1c9444a833d032101e64cf807911a600244d1826d1fe2189c1aa86b302ea0a64150829b014618ec1738fe3039e094c04480bd0176292417f40bd84da18ec23b80bd0eee1df4392879b0f324224455407981460d5446982e7027e142c03c854b0a3a266216dc63b064a183426d81c8851f352c4824285817622aa141c25b168909b6004898a84c30c846c08f64815302dc054423d8012292203cc079062508ce8498064835f184c0e441a786120bf41e981a6830f0624805416182de126208ec173030d04660ba82da821700244c94107801225aa066c50b035d00c600482ee802300dc24d400f86b6002600780090166046436e8031019a042c01c8232801f002436e80b3023200c4141800f0121002636e80310012024401880091cbe0042066c1a3023a30b2058c003051d0026004800e801b180c06d4009806203340838009047a05840188541001a1b740584009806209b4004856904c100261368189050a1b74018800902ea058453785a90c7109b636e8031001205d401c80690a8e04642ea8a6e820f0ba40834001800209b210dc0010435066e000819a84870004121422d800208b20e3c001038d08fe000823e80cf000403340eb800203aa07cc00101f1069e00081a681a30004068418f8002063a049c001012501ae000806a808700040214079800201e2195c00109bd0ca6000849e864700043de40a38002028a18ec0011d210c6e00085928633000425141238002048a18bc0011fa50c560008a76800f000400342078002081a188c00114950c36000862c8617000438843098002207a17dc00105f506ae00081aa860b000456543018002176217fc0011ec50bf60008eda836f00040db42eb80020dfa170c0011ca90b7e0008d1e85bb000468a42db80020bfa16bc00115910b4e0008bee859f000460442cd80022d72165c00117990b260008c10858f000454942bb80022d9215cc00115e9004e00080128567000460342b1800228aa157c00118710ab60008b5a85470004506429b80020c5a14cc00106290a5e0008c0c852b00045de428b8002302a144c001179d0a1e0008a6c850300045a6421f80020c620d4c001062105fe0008bf082db000455e412b800228ea094c001154d038e0008c46819b0824174828080130004004803102fe031e4c2809d864626fa004c6dd0012000401880650c1a2e145b38e6b19d6087a004c9890012027400480c70562237a063c00102da002436e800b00620a1c03280cd0956038c4bc8341026e39444dd84b101a204a427f812b0092127a004c6dd000205340d4828b0a8e2624032803100121f7c063828901990a2e03280310232161c5c2428981660462143c00102fd031e0008e6b0852031a140c0010dba0e22008c001002109de0008b5e84eb0004214801284e7000c52440b5806202d4149402182e20082134c5cd049507260008b62838b00cc0e281fd0ad6072212ec0010fd9)))) (q (q (ReplayFast.packedGroup 6 0x56e2798599072e19ec1ec85c303dd055633382608247233c18980818a9e08a400d8968808f03d400f40298016018c05380af01ea007c037832f02e600a200dc989024603240238985064a002c480801b119e0b244c181631266091404082ed060e0bfa091c98902aa261429b806500fe1c12023c04702b6048c0aac155119d056e023800b02b60b244c28233130a365c4674233803623020adc98512020cec032883d0a221782040c0810569011e19c89850466011c16a827102b6238a119c983130a14cc2768901135e261209bc31b0559011e023813713b1011e4c28047054e2122023c0470502261429b823301910a064c282a7130a238c6cb891e808f011c09bc3391a562612023c985008e14dc48f833b026e0a0415681e106ca1a6418d808f066718f40324047819244446d883311a5628c44d380bb0652011c00f431f825a068a165c23106e90a8e151855c82ab261400dc15500c613d416a813500360b2c1bd8333063e12b402d801e86f70324491415580ca11f419c815486f30aec166c2d304620062165c2cb00b60b321b0c23108a50cd66f184f6852708c422640e581ca1e1a13cc0e509490986072829281630394058404386c2010a042c0850085020e041804280c7018c02140b38166010a082c1050085040608080428207040c021407b80f6010a122c279008501c60388042815f02bc02140a7814e010a037c06f008503ee07d804281930324021421b8a7a37720cdc33504c105660ac819a821f043c003420f83fa083a035c06b0509063e303821a80db07d4036412b8a8a063a050c0a105b503de276812a80f3102c03c401d81ee3f6a00bc01d002d07ee01d8244819f07ec067424b8b7e092a1bbc3c9075d00661fc801886eb0fc400c437387e600621b8c3a500310dbe245801886db0f8c00c436b87ca00621b1c3a100310d86246801886bb0f6c00c4085810a00621adc3a300310d461d3801886830fa400c432d87da0062188c3e1003101d603a801885d713ec00c42d787860062169c50700310b3e0058430859b41bc27a813505aa1bba165c325003d0b267f7804284db09b454c41bb83760e740fa8560858f1e8432442bb8bd60062151c019093a010a14bc67503b902060408042850f124c00c426f8a5a01a20c2c17300d101662e98059003214a42938a2114460f2c0c2402787ea00641378287004e29fa143c3cb07a629f2137c3f50032307c54083cd1839048618482fd079604843fb8b9c84db313c1e88c4c848b109465e424189ca253211ec47b00c908b618f801e836706cc4d8420d81ca0912062c3f50189081e1168c20836b122400c41b380ca11c44d241ad8a1200620c3c869182903fe00985f50bee15d42b681b50a61030606080ff0f2a2a020b6c567003104ae2998dbc82530c844a0406b91f60c8447b40678216073c0868114804f306c1e88c1e803f081c02e801f0de2009a00fc05d003e22bc033865306221674196406780ba007c1038001020a195c11e401f80ba081c00f802780020414122401f80ba007c0c3823c803f017407b801f040a04ac033805d003e397c10280f7040e0aec01382d704de0b2a00fc01f03c1009e0e480f7020a09dc013812880cf019c106805d047a08345464067857201740e48067048206b40358105036501ae0e4824100ba081c03581ad000205fc331816d01ee08f2127c0e504790836103805d0cc2196c0004207840e0832122c003047908d604d8570840f081c0e480b3034d0836001823d00b9081e216810883430fdc00c412b850e0b1c137812a830f198c0f041698692114a04ac93100ca0a3449c88c5012a24f20b3c01f05260172096c01f02d2017200fc16700c600340968e5f003d04b603180af073d0036006812c83070a2c31f82c882db0b4c013816c82cf041408080af014e018c19e82a30cbe198c18881670002295c1f5416b84da182c12941698162096a09fc277059a0f2c047412185160a5c1e582ce823b0964014c02900d100061fa8001003103d60c1823481a70e2c03240c9801612a425b80a7015e126c07b80d301ea0dc4215824f19160bac03182070c4a05bc0d080b301921b2409085e30afa15b40c3811c8243018c0098a8d0cb20ed409f40c9814e02bc24d80f7168903161e8801880a734c47c8404d82de014c0cf4043809a223c021820d06b6172c00d889c808721ec021887f0192031410688a10ba22242064c17501920b7444d40c9841a03141ad86b302ea136445080c901760c9415187630836091413b40c9841a317c3bc87570eee038427688a10a6e01343e2888f00ca1f0444b834118c240cc23880970c160484152841102d205ac06485b30c5216341cc407780ee006200dc33b0035013602685cb1139031626c889c809b0834450800b018a013443d906f0eee03842a284b1008621fc6a0889102ea1acc7f883510e3a17ec05d8023088e402a062c20d1142010c06285d110fd031644888a100ca226c62f877d0f363fc43138351017603121adc04310fd0d461aa8300812f1aac33e859e808708342e5889d114201fc43d8373012d001e0b780690a420d5c0518207000e010a04bcd4b111d014e0b7854509fa01a404b8052869f328c6b14231877e006204fc585042a08c404f434da25200620ccc60d03310d1e2808018868b115423680cc864f) (q (ReplayFast.packedGroup 6 0x6c007814901bd052e09f817500820d74123821f0d9a06a209fc0c100820db401f801303f6022c2b6823b00ca2d1417086cb057904ce0018063026602ec13c413383f605bc020857306a204cc27284b70942067a099c04106a215cc1ae8311026504f64df81f911be26b40e0814f069d04ce045843a825315cc25b852509420904365845281cf07e419c897881830104060836f0846169c01d81fb0b2e12c407381811959039e14185a70076165c12d8041084602e41b6836b007e187440d80170d22089c073812c8183018c21182790cc219745a240b980c601041b6836b007e078c099806300820db41ae836b062200fc05c803f00820dac1b680c103c60d741888129144a28540fa8a00826729ac0aa81ba8173078c1308667052204a451680b9140504a61628c7c81cf04a4146404180c6000c2e580bb01c900fe01f80bb1bea16bc02083b105d6039c0d8813300920362099c133007e019412a825f017637d42d7804107620bac2cb8caf01ce06c477a835d09d2036402a82250d221c1c0c08409057904e62228278826709545a2403f8b5e010405d83b106da00fc031412fa232045208cc357002d00ce01981e081f70d5400b40dd8232005a067c00b0759032e03080c7839e0c8446f407b80f60372062c0031f7502d602788b68157019423a80248143060c0e440938aba009423d8346810b04f4042408d81ca09e416982310875021609c80a88103000c7de407d8c76093a03dc47b04d901e64da832505b501c62c180da80af11f4032403f805202ec012800300ca00fc23e89a8808f2d1402380570006096c059851a80af011c032805700c5011e03280250c7611ec0238b850c862e0415d833c808f096c2b18a1303c20094001806508fa031c0ba804700ae1acc66a4057829622bc53740478a3619545c24025808e2c9413b807b167600945b48b78804b00940238003164a099c1358b0f1552337c02b820304c203ea012c071008e01f4012808500f20202042c42d00250206032804700e201f42e181cd164a02041228205161e099413380ef0dfe0b1a040c025008e01c40e680b4804b01f42d0804700e2073457d8a0f1dc22954042801316ee00ec1d88b7b0cc6020453c826100490206040807c810b011c03881cd04b62cea040c03b1bad01f603e8b3a80930b5c024801880fb011c03881cd04b62ddc0328b750c7a2de45b48047164a09dc03dc33105ea0c5c00b4071808e2cec03880ab04ae1bc402b842d05563f1203cc66316f501c612a8b3a80af2dd452a80c516dd00960128b0e808f2cec4578b79048e397c5bb80930de20ccc5ba403180060982014c541068e1572006c02903c6011c006830d03c6180c018404b9fe2005a023c047006300a45a28699166600c458481e515dd011e01481e304d100ce35c8b888063078c0148827005216f40f18aef00622ccc0f88f13149d00c650580290b7a078c79281dd0d3a015a014c029167a011c4388b0903d22bbc01981e31982078c0f48aef1e5600341098b430b16017459f86b900622cc418e86710e6500c60f18f2b04262d0c02e8b3f0d722c64006805b00c602ec01882bf04c62cda018c1e30062254426c81c10265011e505802903c601c402382c300363cac567804b1e0a397c04680d2808f01c402e81e31e22076478b8acf000a2d0402386031e563ec459f82bd063a2d0c2f7832680e300a40f182c1019e3c4456740478b8207142c08ab902d900a60238b3d166607dc0148a4e808f2cf40f68b328053083c853401b85f606a400bc16300c6011c0b18063002e078c080807c802f058c499800b010a01ec03880170a8a06140538390802f24cc0b1808500e201ec00d82e500160204014814d014203d403c8185025e005c059810304160ddc09f40798a8e08a44bf800300f22622050c16300c502160b1804700c502060b18081130a01ce2a0807281030aec1698081014219ec0be801a8103058c0428047048a0aec04082e5044a07544c1800b05a60362050c163010a0aec299802909ea058c06486b7045201944808395135e032c06e8043014108ce238806482c700a40b1823300be24ca119c0290b9626140328c5908fa1e0c37f80f2826313d416c8d63069e1dec3c183310e161bfc51a8e4902621c320d7c0bf147e01920b1c1af0466058a0d7c02900ca172c4c2827d035e006c05f80c31bbe248a0d7c02900ca172c4c28c590efa1e6c3c187430ef2342c23e85371e72189c0d780650c1a0c9480686c106621aa436b41af8b9600a4032898518b21df43cd847d1e72189c30684f5003606bc07a905a835f261401486a90dae37641988f37035d08ce11482330576172c00d82e505a61a9433d80650052261427a8f990efa1e6c3bc8d0b0eee038429a89890c1636dc35d86270d5202f46ec89008037006c4b44233805201842e581c11309082630580648037172c00d822883bf032405b808b02c244c20b9c51f04dd056e1a382870ab9048e200829280e70d1c1514029919e00a426c8984805302044678271119e00a4091807300b6056c05881c102c702ec4bf415b80e6016c03e80bb005207044bf407d841203d418f81de80e7002c02d802900e6021c03e908508f205cc3c186ff02b6058c0148e351239058e039832882b700a484287830dfe1dec3aa847902b600a416e8e35123d) (ReplayFast.packedGroup 6 0x1df43cd807c807705b404086910d2a05b406e8153007643e40ca8123012201ec031403b80161a5434886970d163d1c2a2803b037a04ac03481e105ae023c07a80230031054e0b6821902e90376348816d0d2e054c0eb80dc80f7056403d41d78212024206ec0dd02da1a5434881d7048a086403d90f902b1075e0ba816c8223169405d85f70bea4284259811082db1a445a2415981ca05b20a9c153204d044e2d280ba818b0564062907c819b169c08980eb0199073607080bc82db059c011823102d9071e118816682c300a405b808b02c203ba09ec4d9012501960b3802480a30144032402d805a019200dc01b00c9007e00f813c8273007c09c8064838b391c032408d80ca007c04641bd803e0ec2072c01f01ca01920b3c065003e059a03dc07b00c9025e04b806483770d14032416b803e05ac03241b3803e06ca0cdc19b00c9069e00f81a68363075c032419980ca007c0e34197837a01920c8c2a500c9042600f81088307019400f8182831f0adc032418d8a5e01920c5c18b00c9061666380648303007c550417b8e6a01920bac17500c905c600f833700c9057e032801f02bd0566032801f02b1058e7c1806482b709f40324155869601920a8c065003e05520a4c74d00c904fe00f814900c9029600f80a482771a3c032413780ca007c09b413380ca007c099412f80ca007c0974123803e3efa089c11300c9031600f80c48103007c04041218d26019208fcdb700c903fe7b2806481d7019400f8f0081d3396403240dd803e1ea2069c60f00c902ee00f8cc900c902d600f89a68167007c46a40b188b60192056c46d00c9028623a8064813f191c032409d803e24e204cc01f120d024e00f89a880fb192c0324079803e26b203bc029004901be00f896e80d7016c030837880b3007c03281850331015600f82de8053019400f845508fa11ec23a80291351014e08c81de808f022c21d803d896e02a201ac13b1c2e0cd2001c2d300ee0b5c0f38003003100be005831319fa01bc053832e804f094c0ae80531f51008602a827280130d0c004401f817600f4032806b003e0084069858300d6007c01080d3031e30b401386cb027d009e0358021003e063c1158be48043397c035801f085a009c017842f030200d412e812106560c2417e80eb008e0b5c363809900423352023c01f00d60b4c1ba403580d6007c2168027084210bc0c081bb038a180c02c803503fa05c40cb90e2803f02ec00f803d80fa019200fc01f00d6011a00fc065003e02cc2a3806b0125007e01e806501760734035801f1cd60c2200fc0650176007c059847d08f6027415d809e807b02ec032801f00d602b406d818d01ea028200fc065017602cc0b1847b08d201ac00f81cd00fa00f42c180a0807b01ac01e859b024601e201ec06b023e01e200fc0b3003e0644058821103e5007e059847b08d211f4035842f007a047c05a80b1043a056c00f89fd064a0a8205ac59d030205ec05a8151084210bc21680b308f601ac04780dd035203fc20780e90ba6138c1b9416380d602ec03e8a2303d20c2410381b10b46058c0bd81dc839b16740e641e9813602ec035807d14460f7a03ec07d016501ae03580ba83cf0aec0f2c2d703410146178805080830bc402041398c7604e2046c63b0119039631d80e482cf18ec13c409f8c76059a00bc2f1013d001e003801683bb079c00b40e981d2005a0ebc63b03ad0766178824a80130bc400441d585e208520e6c63b046d03d617880f4838f18ec0e3410f821e005a0a1c2f10285071631d86ce837718ec36941a98646005a0cfc2f10c4906361788238830b18ec28d40a38146005a0c1c63b0499060631d829c82fb0e1400b417b8c7619e20bac63b0679058e31d864e82bf18ec18541598c7627420aac63b1f39054631d90ee829f16dc00b414d85e2133a0a5c305002d052631d9122827f0c0400b41378c763f82099c63b1f9d04be31d8ef0822718ec20e40f99c1a005a06cc2e1002d03461a980168183354c00b40b985e2153205ac30f002d02563598016811f05d400b4089853e005a007c2f1001d01ae059820d0852151c035806904b2036a035c0ad00d607ac21480da80d7056413a4055850a0bbc896823e80a314dc6638200809f0bc40974041802e0d0c035403f9262231416a828c805b0c8404440238b96000a00dc08f039218f409b4003800601041b1800b01a2006c001804106c612c405c835d06220254005802309d1006e00d804100060d8c1ad82e5007e05d40c0816f001e00b440d869116d900fe001800b007e0104188836b06ba0db403180c106e20d8c2a284b1009e01943ad80d900d201543d48221126e091c20481ff02a22c4c1358b06809f022c005875b085602d200dc00300820d8c1b8835b00c60db41ae836b007e088c113876104f609e400d80030a8a01041b683110d4a1314034401b8a5a05c40c0818d042e05a2001c1fb0ae6013c042856f003601041b6836b062207bc0af8c530005013e020831103f615cc2b7835d02f613a401181130005006e2d581fa8007000c031813f04c204cc020836d06ba0dac188803f02923c0c0fd808b048e15b445b8051009e088c00d80f9001e110c171817a81f303e427441498006018c0a4842504f105260018063027e0984099804106ba0dac188814b007607ec04582470ae6))) (q (q (ReplayFast.packedGroup 6 0x1a004c5cb0216006c0048007001e05bc0fc8209006609c400b84eb09e613b427a82bb0536031c3528545018a072200bc01b03f200cc00386ad04663af401382d3002d009e00d80070466003c06481f9041205242e580e5184204cc13880cb039e29fc00d805b019208cc62b81550efa02fc3cd8ddf013e3e6c774400f800e003c010c10902be03d40e4401381ca0aec0ac400f8012003c00d82ed0a16018c04580b7059e016c0e0400f800e003c1a1801b000e057407e84f50075003e00d82330b96019c0034009803600dc11980070012004c198800f004205740868253005e38946988196804300dc00380130d5a00ac01380170041009e00d8209000e0b4c28580508043065c00d40178036082411985350ef21df4685879b0d760634830401380120d6400740098b96006c0858233002e00242e1807a8013042c00b8009034604b40e440098042042c00b8013000e002402040218216005c009800f000e0acc50f800902f2008200bc01b046614d4009800f000e05c41a18775143e05e40b540098036042c29a818505a6002450f8c170266014c14b81868013042c009800f001207bc0bc8151144d002600d800705ee08cc29a800909ea3af4013877d0f361de468586bb00560632009c5cb0216006c0078147034a02fc86080c8801f005c2e58319000e012400780130212066402282a9166d011600d82330a6a077a009c01301360752007c01b002e172c18c82330092001c00780c90332012c02280131842289c0cf809b016e0232022c01b033204243038007001e032400b85cb063208cc024808b016e10ac24d804d017e013c0ad8cb70ef21e0c3be818f0dfe1e6c076818b00b6011403685c302b22e7a00bc01b0092001c00b800f0192172c0508055178228645e380e500fe059c03586cb05a603540ce81990876101405b8109036d015602480070172076c0998012802f012400380170172076c009856b025d005e0038295177e0aa417a82f3176a2ee400b81430349014e2d4812e809301240258603000e07640e48be505f20534600404f84fe074414c404b803608240c181d104e5012600381d9150a05340d54007800e00de2e5810a800f001c084806300ae001c08482d30092044c09f86a5006e00cc0294049800e0424031801b000e17cc060804b032e1ddc070804905d20e340ae4049800e025404785f70e3a006c00381090a9e08cc012825b02ce013c024805c806f001c0848062800f006c047803700d2151400380550466065c02787830dfe01f47d3815c80fb006c0cb87790eae08cc104821b082a12ec57140378036028c04a8055046614d401b8189021e065c3bc87830eae1bfc7d3801b02ba05c40e28a1107fa12ca02ac01b00aa08cc012804300c6041406d8a0b046a0294259811c80ab006c119805500ae040c01240558036153c1198055003608cc0128105003614d451e877d0f3608cc04b806302be01f204bc06302be006c29a8a3d0ef21d5c7c98a8281270aec01840538036028c0cb87830dfe08cc29a8fa700a60572027c01b032e1df43cd87830dfe08cc1478fa70372013c08f40578036153c02b408984a2052a014c02900350206056802480ff03940e34079835a021c00c406f9a8e065a035c0e5069a059a00cc01900460682032c01b00af02b402ac0e5004900a60508064803701e400d809900aa015c014906f0eee038402c80bd00c500a62e580928037172c02a801b0a3a0324014802502ce0394118805905a613a40a28141001602a200dc0c90b960154014802501ca05bc03480cf06620464190805d010200c415d801a80af02cc09e805500b2018c059805500b2015c01280231dbe02d4276854f01ca00cc0358117024e1dc407b867b0cfe33840df85c30576072c15c86b9032101ae00580851a65013e31380c08093082411981970efa1e6c04f86270ef2173c3ab853d2182105c0c980bf07fa0d8201dc04f029100ce01d8033005601242e5869900fe0604037805905a2066c0908097136e26c404482ed05ca236c4ba84f1026a0ce4256805b02b201aa044c1211362066c050805901121ce439f80e10f36047c313804b018225d41c6890c811324f4018800b211a0da48128975066224340a3804b029e03640d2817d0692022409c84a10386165204bc0e90f061df43a1879b06d2047c198862701f101be168809301d2015c3c18743211a4094037809905ca0b9c04e8131016501fe015806180b2018a024c0330d3600ac02c803b1d62008c2a284cb024a12c4019800b0d32018c0548049047a009202fc209158d00ae01d85cb014e0b4402a810b0a7a028405781d3012e13b465b87790ef61c2c030811500fe073c02f802b0f1101fe02a84ed05ce0c0c083406180aa14f408582d100fe073c02f802b02ae04d408382e51bbe06bc146402b80aa0284030802a80bf015416888250d6a017c08382e5051902be02a8f5707de073c08b86b5045e041c6a58114814f00cc2e5803b05a203240858115014e074c7ab83ef0d06073a053c055021608cc1048cb70ef2063c08580c9022a1a6c34c82d1014e073c08d8055021608cc04b8cb70ef200ae3ab8209043600ac20a40a780aa08cc65b87790eae08240058083015e029c20a833f072a0792019c03301ba04245c240dd8066024631a8b44806700ec019407b832e) (ReplayFast.packedGroup 5 0x8340048043000600140da823108aa00c403c800d00b60562006c01b0002001c00781c101e623cc0e686f88007006c00080050012010c0da823105a6083405b815900b600c400181c110e6011a002c017001a08c4002808b01aa0424038400583320034008800501ae126a008c007000206640048043036a0cb41a0800d003a170c1188455003202fc0088021016e00e4084822d04860344073801e804300340cc800908aa08c40da80430b860d04196801d003202fc24d401d806a1db200cc0070036000407790c10df61bfc479873f0f42130409d89d5016e037a00bc0090126010a009c001137d003615d81750002004c15d800d11f5004e15d8009008606d4009801b01864302009c001001a254a007c00100360704496400b80022442004c00b001e002415d8174801f002c166800900ee0402005c0810035002600d800100ee018c08480d3184202b41198073137d00062e5801b041200240e48001027e17dc2fc859d01d6003c00580b1037606ca005c2b1051606c418a4001800e006c00782090012072409980590016038c145824900260004848817f062a0a243658263055d004e00d80070012002c10481c9072a169c02f8889025d002e00d8007001e082400481c90016016405080ad046602c41698013019a24ac0bd88f10066005a009c01b000e02b416980b1046602840078009001600041658083125605ec478400f800e006c10480090392004c05d85f701d6003c03f816708a602fc07282d308aa016400c815900b600cc352867b01e2383c0b140198036082400481c9001e039415d812d03c1005e04181650031004e00380610036082400481c90b3a169407282d300661a92004c00700c200cc00d80070642002400980a3014201640128a0b00d6021400d80070142009407282d306420024009805900462ccc00682ff01f6044401f82bb0d49004e003805904b5002600d80070642002404a801704122cfc018801b000e02840058059041200945b58a1100fe03940b380130d9603ec03582bb0006021c7398173003a114a00bc01b000e0c84104833106be06a400b803316ad005e003813700660bfa007c061000d002e00d800700b20324007832101fe1ee43dd86fd0e860d9c198800b02c1003e003800f00b20222007c01b000e08240e4802d0232052c007835f0066001c00d80590412091c602400f800e006c02c8209048e305a004c01b000e01641048090800f172c01081f900360024007803101ca0aec106801304320b4c352867b021614d400382090d5a005c35d4021803602ac007c0090042003c122828c8043078c0ba8008802f01bc3dc400f8042)) (q (ReplayFast.packedGroup 2 0x2ddc0828b3e8003172c00180290192000c009800b0002006c0bb8006800b02b400d4001800226d2001c0050012010c0da845500060664007801102b2016c006808500ea00f40354011801e022c0018199016e10ac0028009008606d40ac82d3046213a425a852514521c840948168801f0054001c0090086) (ReplayFast.packedGroup 0 0x42e5806500c604240d38001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23069 : (runProg 6 (evenMask 217) (s23069,get4 s23069 0) p23069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h64 h70 h78 h80 h87 h90 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23069 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4320 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1020,(R Z5982 u24 24),Z1020,Z1020⟩,⟨(R u109 Z1918 109),(R Z7639 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z184,(R Z4782 u126 126),Z184,Z184⟩,⟨Z1243,(R Z6824 u24 24),Z1243,Z1243⟩,Z2076,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u70 Z391 70),(R (R Z5236 u26 26) u90 90),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1490,(R (R Z7304 u16 16) u80 80),Z1490,Z1490⟩,(R u107 Z2273 107),Z3401⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5601 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1673,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1673,Z1673⟩,(R u113 Z2518 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4440 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R Z6466 u24 24),Z1038,Z1038⟩,⟨(R u70 Z1979 70),(R Z7674 u24 24),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4836 u26 26) u90 90) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,(R (R Z7055 u16 16) u80 80),Z1293,Z1293⟩,Z2095,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5263,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1523,(R (R Z7324 u16 16) u80 80),Z1523,Z1523⟩,(R u109 Z2316 109),Z3496⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5621 u26 26) u90 90),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1768,(R Z7429 u24 24),Z1768,Z1768⟩,(R u113 Z2551 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4506 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z6742,Z1102,Z1102⟩,⟨Z2025,Z7782,Z2025,Z2025⟩,Z2846⟩,⟨⟨(R u23 Z303 23),Z4926,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1388,(R Z7107 u24 24),Z1388,Z1388⟩,Z2178,(R Z3182 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,(R (R (R Z7340 u16 16) u24 24) u80 80),Z1584,Z1584⟩,(R u109 (R u78 Z2359 78) 109),Z3618⟩,⟨⟨Z922,(R (R (R Z5648 u26 26) u90 90) u126 126),Z922,Z922⟩,⟨(R u107 Z1818 107),(R Z7506 u24 24),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),(R (R Z3997 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,Z4608,Z159,Z159⟩,⟨Z1143,(R Z6781 u24 24),Z1143,Z1143⟩,Z2055,Z2882⟩,⟨⟨(R Z351 u87 87),Z5003,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u124 Z1446 124),(R (R Z7183 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u107 Z2230 107),(R u127 Z3299 127)⟩,⟨⟨(R Z614 u80 80),(R (R Z5439 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z7365 u16 16) u80 80),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R (R Z2485 u80 80) u111 111),Z3686⟩,⟨⟨(R Z988 u87 87),Z5769,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1874,(R Z7572 u24 24),Z1874,Z1874⟩,(R u124 Z2669 124),(R (R Z4202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4364 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,(R (R Z6242 u16 16) u80 80),Z1024,Z1024⟩,⟨Z1939,(R Z7653 u24 24),Z1939,Z1939⟩,Z2736⟩,⟨⟨Z188,Z4795,Z188,Z188⟩,⟨Z1247,(R Z6847 u64 64),Z1247,Z1247⟩,Z2080,(R u124 Z2975 124)⟩,⟨⟨Z406,(R (R Z5240 u26 26) u90 90),Z406,Z406⟩,⟨Z1504,(R (R (R Z7308 u16 16) u24 24) u80 80),Z1504,Z1504⟩,(R u107 Z2277 107),Z3432⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1677 u80 80),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,Z2522,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4448 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z6490 u24 24) u64 64),Z1042,Z1042⟩,⟨(R u70 Z1985 70),(R Z7679 u24 24),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u23 Z2791 23)⟩,⟨⟨(R u70 Z276 70),Z4860,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1305 u90 90),(R (R Z7062 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,Z2101,Z3105⟩,⟨⟨(R u78 Z498 78),(R Z5275 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u78 Z1548 78),(R (R Z7328 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 Z2324 109),Z3543⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5627 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R Z7452 u64 64),Z1774,Z1774⟩,(R u113 Z2555 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4530,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R (R Z6764 u16 16) u80 80),Z1125,Z1125⟩,⟨Z2038,Z7791,Z2038,Z2038⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u23 Z317 23),(R (R Z4953 u26 26) u90 90),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1409 u123 123),Z7138,(R Z1409 u123 123),(R Z1409 u123 123)⟩,Z2203,(R u127 Z3241 127)⟩,⟨⟨(R u107 Z558 107),Z5377,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1601,(R (R Z7345 u16 16) u80 80),Z1601,Z1601⟩,(R u45 (R u43 Z2383 43) 45),Z3635⟩,⟨⟨Z932,Z5664,Z932,Z932⟩,⟨Z1837,(R Z7530 u64 64),Z1837,Z1837⟩,(R Z2650 u60 60),Z4004⟩⟩,⟨⟨⟨Z163,Z4656,Z163,Z163⟩,⟨(R u23 Z1162 23),(R Z6792 u64 64),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2059,Z2887⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),(R Z5019 u126 126),(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨(R u124 Z1457 124),(R Z7234 u24 24),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3317⟩,⟨⟨(R u45 Z631 45),(R (R Z5587 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7371 u16 16) u80 80),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2505 49),Z3708⟩,⟨⟨Z993,Z5791,Z993,Z993⟩,⟨Z1880,(R (R Z7577 u24 24) u64 64),Z1880,Z1880⟩,Z2673,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4428 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R (R Z6278 u16 16) u80 80),Z1028,Z1028⟩,⟨Z1964,(R Z7657 u24 24),Z1964,Z1964⟩,Z2753⟩,⟨⟨Z192,(R (R Z4827 u26 26) u90 90),Z192,Z192⟩,⟨(R Z1251 u87 87),Z6852,(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2085,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1513,(R (R Z7316 u16 16) u80 80),Z1513,Z1513⟩,(R u45 Z2301 45),Z3462⟩,⟨⟨Z724,(R (R Z5611 u26 26) u90 90),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7414,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2527 49),Z3814⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4456 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z6734,Z1078,Z1078⟩,⟨Z1990,(R Z7722 u64 64),Z1990,Z1990⟩,(R u127 Z2818 127)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4874 u126 126),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1362,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1362,Z1362⟩,(R u109 (R u107 Z2129 107) 109),(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z512,(R (R Z5340 u26 26) u90 90),Z512,Z512⟩,⟨Z1572,(R (R (R Z7332 u16 16) u24 24) u80 80),Z1572,Z1572⟩,(R (R u109 Z2328 109) u111 111),Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5633 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z7483,Z1780,Z1780⟩,Z2575,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4556,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1131 70),(R (R Z6770 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2047 u111 111),(R Z7839 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2872⟩,⟨⟨Z331,(R (R Z4981 u26 26) u90 90),Z331,Z331⟩,⟨Z1413,Z7159,Z1413,Z1413⟩,(R u43 Z2212 43),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨(R Z586 u16 16),(R Z5395 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u127 Z1608 127),(R (R Z7355 u16 16) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R Z2456 u64 64),Z3649⟩,⟨⟨(R u23 Z941 23),(R Z5685 u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1853,(R Z7545 u64 64),Z1853,Z1853⟩,(R Z2654 u60 60),Z4060⟩⟩,⟨⟨⟨Z173,Z4696,Z173,Z173⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z6806 u24 24),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,Z2063,(R u49 Z2902 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5037,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1466,(R (R Z7296 u16 16) u80 80),Z1466,Z1466⟩,(R u43 Z2246 43),Z3337⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5591 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1655,(R (R Z7378 u16 16) u80 80),Z1655,Z1655⟩,(R u113 Z2509 113),Z3721⟩,⟨⟨Z1003,Z5807,Z1003,Z1003⟩,⟨Z1884,Z7599,Z1884,Z1884⟩,(R u49 Z2688 49),(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4432 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z6354 u24 24),Z1032,Z1032⟩,⟨(R Z1969 u6 6),(R (R Z7666 u24 24) u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2773⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4831 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1270,(R Z6873 u64 64),Z1270,Z1270⟩,Z2090,(R u124 Z3096 124)⟩,⟨⟨Z463,(R Z5256 u126 126),Z463,Z463⟩,⟨Z1517,(R (R (R Z7320 u16 16) u24 24) u80 80),Z1517,Z1517⟩,(R u45 Z2311 45),Z3467⟩,⟨⟨(R Z749 u16 16),(R (R Z5617 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1749,(R Z7425 u24 24),Z1749,Z1749⟩,(R u49 Z2531 49),Z3827⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1093,Z6738,Z1093,Z1093⟩,⟨Z2018,Z7770,Z2018,Z2018⟩,(R Z2836 u87 87)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4884,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1381,Z7089,Z1381,Z1381⟩,Z2155,Z3176⟩,⟨⟨(R u107 Z542 107),(R (R Z5344 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1577 23),(R (R (R Z7336 u16 16) u24 24) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u45 Z2334 45),Z3614⟩,⟨⟨Z883,(R (R Z5639 u26 26) u90 90),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z7501 u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z3878⟩⟩,⟨⟨⟨Z139,Z4592,Z139,Z139⟩,⟨Z1136,(R (R Z6775 u16 16) u80 80),Z1136,Z1136⟩,Z2051,Z2877⟩,⟨⟨(R Z347 u87 87),(R (R Z4985 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1430,(R (R Z7174 u16 16) u80 80),Z1430,Z1430⟩,(R u43 Z2224 43),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z591 u16 16),(R (R Z5433 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u127 Z1617 127),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R (R Z2460 u16 16) u64 64),Z3680⟩,⟨⟨(R Z983 u87 87),(R Z5741 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1863,(R Z7568 u24 24),Z1863,Z1863⟩,Z2664,Z4088⟩⟩,⟨⟨⟨Z178,Z4736,Z178,Z178⟩,⟨Z1239,(R Z6820 u24 24),Z1239,Z1239⟩,Z2067,(R Z2942 u123 123)⟩,⟨⟨(R u70 Z383 70),Z5198,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1471,(R (R Z7300 u16 16) u80 80),Z1471,Z1471⟩,(R u107 Z2269 107),Z3392⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1662,(R (R Z7385 u16 16) u80 80),Z1662,Z1662⟩,(R u113 Z2513 113),Z3759⟩,⟨⟨Z1016,(R Z5830 u126 126),Z1016,Z1016⟩,⟨Z1888,Z7619,Z1888,Z1888⟩,(R u113 Z2714 113),Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4336,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,(R Z6026 u64 64),Z1021,Z1021⟩,⟨(R u109 Z1924 109),(R Z7647 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,(R (R Z4786 u26 26) u90 90),Z185,Z185⟩,⟨Z1244,(R Z6825 u24 24),Z1244,Z1244⟩,Z2077,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u70 Z392 70),(R (R Z5237 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1496,(R (R Z7305 u16 16) u80 80),Z1496,Z1496⟩,(R u124 (R u107 Z2274 107) 124),Z3412⟩,⟨⟨(R u78 Z703 78),(R (R Z5602 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1674 u80 80),(R (R Z7393 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u113 Z2519 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4442 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,(R Z6470 u24 24),Z1039,Z1039⟩,⟨Z1981,(R Z7675 u24 24),Z1981,Z1981⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z237 65),Z4838,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),(R (R (R Z7056 u16 16) u24 24) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,Z2096,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨(R u78 Z486 78),(R Z5266 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1528,(R (R Z7325 u16 16) u80 80),Z1528,Z1528⟩,(R u109 Z2317 109),Z3498⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5623 u26 26) u90 90) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1771,(R Z7430 u24 24),Z1771,Z1771⟩,(R u113 Z2552 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4516,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,Z6745,Z1104,Z1104⟩,⟨Z2029,Z7783,Z2029,Z2029⟩,Z2852⟩,⟨⟨(R u23 Z308 23),Z4927,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1391,(R Z7108 u24 24),Z1391,Z1391⟩,Z2195,Z3183⟩,⟨⟨(R u107 Z554 107),Z5352,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1586 23),(R (R (R Z7341 u16 16) u24 24) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u109 Z2360 109),Z3619⟩,⟨⟨Z928,Z5653,Z928,Z928⟩,⟨(R u107 Z1819 107),(R Z7507 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,(R (R Z3998 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,Z4624,Z160,Z160⟩,⟨(R u23 Z1159 23),Z6783,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2056,Z2884⟩,⟨⟨(R Z352 u87 87),Z5006,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1447,(R (R Z7184 u16 16) u80 80),Z1447,Z1447⟩,(R u107 Z2232 107),(R u124 Z3307 124)⟩,⟨⟨Z615,(R (R (R Z5441 u26 26) u90 90) u126 126),Z615,Z615⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z7366 u16 16) u80 80),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,(R (R Z2486 u80 80) u111 111),Z3688⟩,⟨⟨Z989,(R Z5777 u126 126),Z989,Z989⟩,⟨Z1875,(R Z7573 u24 24),Z1875,Z1875⟩,Z2670,(R (R Z4204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4422 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R (R Z6246 u16 16) u24 24) u80 80),Z1025,Z1025⟩,⟨Z1943,(R Z7654 u24 24),Z1943,Z1943⟩,Z2748⟩,⟨⟨Z189,(R (R Z4800 u26 26) u90 90),Z189,Z189⟩,⟨(R Z1248 u87 87),Z6849,(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2081,(R u124 Z2986 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z5241 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1505,(R (R Z7310 u16 16) u80 80),Z1505,Z1505⟩,(R u124 (R u107 Z2278 107) 124),Z3434⟩,⟨⟨(R u78 Z716 78),(R (R Z5608 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7399 u24 24),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2524 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4450 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1044 23),Z6578,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u70 Z1987 70),(R Z7682 u24 24),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R u23 Z2797 23)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4868,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1306,(R (R Z7063 u16 16) u80 80),Z1306,Z1306⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3111 45)⟩,⟨⟨Z500,Z5293,Z500,Z500⟩,⟨(R u78 Z1553 78),(R (R Z7329 u16 16) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 Z2325 109),Z3553⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5628 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z7458,Z1775,Z1775⟩,(R u113 Z2556 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4532,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1127 70),(R (R Z6765 u16 16) u80 80),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2043 u111 111),(R Z7793 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u23 Z320 23),Z4957,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1410 u123 123),Z7152,(R Z1410 u123 123),(R Z1410 u123 123)⟩,Z2204,(R u127 Z3246 127)⟩,⟨⟨Z559,(R Z5380 u126 126),Z559,Z559⟩,⟨(R u127 Z1602 127),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u45 (R u43 Z2393 43) 45),Z3637⟩,⟨⟨(R Z933 u90 90),Z5666,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1849,Z7531,Z1849,Z1849⟩,Z2651,Z4008⟩⟩,⟨⟨⟨Z164,Z4676,Z164,Z164⟩,⟨(R u23 Z1164 23),(R Z6794 u24 24),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2060,Z2888⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z5021,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u124 Z1458 124),(R (R Z7293 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2242,Z3324⟩,⟨⟨(R u45 Z633 45),(R (R Z5588 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7373 u16 16) u80 80),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2506 113),Z3713⟩,⟨⟨Z997,Z5792,Z997,Z997⟩,⟨Z1881,Z7588,Z1881,Z1881⟩,(R u124 Z2674 124),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4429 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1029,Z1029⟩,⟨(R Z1965 u6 6),(R (R Z7659 u24 24) u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2754⟩,⟨⟨Z193,(R (R Z4828 u26 26) u90 90),Z193,Z193⟩,⟨(R Z1252 u87 87),Z6853,(R Z1252 u87 87),(R Z1252 u87 87)⟩,Z2086,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z446 65),Z5247,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R (R Z7317 u16 16) u80 80),Z1514,Z1514⟩,(R u45 Z2305 45),Z3463⟩,⟨⟨(R Z746 u16 16),(R (R Z5612 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7422 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2528 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1089 u87 87),Z6735,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1996,(R Z7740 u64 64),Z1996,Z1996⟩,(R u127 Z2821 127)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4876,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1368,Z7068,Z1368,Z1368⟩,(R u109 (R u107 Z2139 107) 109),(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u43 Z519 43),(R (R Z5341 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1573,(R (R (R Z7333 u16 16) u24 24) u80 80),Z1573,Z1573⟩,(R u45 Z2330 45),Z3601⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5634 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z7485 u64 64),Z1781,Z1781⟩,(R u49 Z2576 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R Z6772 u16 16) u80 80),Z1132,Z1132⟩,(R Z2048 u111 111),Z2873⟩,⟨⟨Z335,(R (R Z4982 u26 26) u90 90),Z335,Z335⟩,⟨Z1418,Z7160,Z1418,Z1418⟩,(R u43 Z2214 43),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R Z587 u16 16),(R Z5410 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1610,(R (R Z7356 u16 16) u80 80),Z1610,Z1610⟩,(R Z2457 u16 16),Z3653⟩,⟨⟨Z960,(R Z5696 u126 126),Z960,Z960⟩,⟨Z1856,(R Z7556 u64 64),Z1856,Z1856⟩,(R u124 Z2659 124),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R Z4702 u126 126),Z175,Z175⟩,⟨(R (R u23 Z1172 23) u24 24),Z6809,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,Z2064,(R u113 Z2924 113)⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),(R Z5049 u126 126),(R (R (R Z379 u6 6) u16 16) u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨Z1467,(R (R Z7297 u16 16) u80 80),Z1467,Z1467⟩,(R u43 Z2247 43),Z3339⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5592 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1656,(R (R Z7379 u16 16) u80 80),Z1656,Z1656⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨Z1004,Z5818,Z1004,Z1004⟩,⟨Z1885,Z7602,Z1885,Z1885⟩,(R u113 Z2708 113),(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4434 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,(R Z6454 u24 24),Z1033,Z1033⟩,⟨(R u70 Z1973 70),(R Z7667 u24 24),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4832 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1275 u26 26),(R Z6877 u64 64),(R Z1275 u26 26),(R Z1275 u26 26)⟩,Z2091,(R u124 Z3097 124)⟩,⟨⟨Z474,Z5258,Z474,Z474⟩,⟨Z1518,(R (R Z7321 u16 16) u80 80),Z1518,Z1518⟩,(R u45 Z2312 45),Z3488⟩,⟨⟨Z750,(R (R Z5618 u26 26) u90 90),Z750,Z750⟩,⟨Z1754,(R Z7426 u24 24),Z1754,Z1754⟩,(R u49 Z2532 49),Z3829⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4480,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1094 u87 87),Z6739,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2020,(R Z7775 u64 64),Z2020,Z2020⟩,Z2840⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4885,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1382,(R Z7094 u64 64),Z1382,Z1382⟩,Z2175,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5345 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,(R (R (R Z7337 u16 16) u24 24) u80 80),Z1578,Z1578⟩,(R u45 Z2335 45),Z3615⟩,⟨⟨Z906,(R (R (R Z5641 u26 26) u90 90) u126 126),Z906,Z906⟩,⟨(R u43 Z1793 43),(R Z7502 u24 24),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2604 113),Z3879⟩⟩,⟨⟨⟨Z141,Z4596,Z141,Z141⟩,⟨(R u70 Z1137 70),(R (R Z6777 u16 16) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2052,Z2879⟩,⟨⟨Z348,(R (R Z4986 u26 26) u90 90),Z348,Z348⟩,⟨(R Z1434 u26 26),(R (R Z7175 u16 16) u80 80),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u43 Z2225 43),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z599,(R (R Z5435 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1619 u87 87),(R (R Z7362 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R Z2482 u111 111),Z3682⟩,⟨⟨(R Z984 u87 87),Z5755,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1864,(R Z7569 u24 24),Z1864,Z1864⟩,(R u124 Z2665 124),Z4104⟩⟩,⟨⟨⟨Z179,(R (R Z4738 u26 26) u90 90),Z179,Z179⟩,⟨Z1240,(R Z6821 u24 24),Z1240,Z1240⟩,Z2068,Z2946⟩,⟨⟨Z385,(R Z5206 u126 126),Z385,Z385⟩,⟨Z1477,(R (R Z7301 u16 16) u80 80),Z1477,Z1477⟩,(R u107 Z2270 107),Z3395⟩,⟨⟨(R u109 Z660 109),(R (R Z5598 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1664,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1664,Z1664⟩,(R u113 Z2515 113),Z3760⟩,⟨⟨Z1017,Z5843,Z1017,Z1017⟩,⟨Z1889,(R Z7622 u64 64),Z1889,Z1889⟩,(R u113 Z2718 113),(R (R Z4317 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,(R (R Z6234 u16 16) u80 80),Z1022,Z1022⟩,⟨(R u109 Z1930 109),(R Z7648 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731⟩,⟨⟨Z186,Z4788,Z186,Z186⟩,⟨Z1245,(R Z6838 u64 64),Z1245,Z1245⟩,Z2078,(R Z2971 u26 26)⟩,⟨⟨(R u70 Z395 70),(R (R Z5238 u26 26) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1499,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1499,Z1499⟩,(R u107 Z2275 107),Z3417⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z5603 u26 26) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1675 u80 80),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u113 Z2520 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4444 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,(R Z6474 u24 24),Z1040,Z1040⟩,⟨(R u70 Z1982 70),(R (R Z7677 u24 24) u64 64),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z239 65),(R Z4847 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),(R (R Z7058 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,Z2099,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u78 Z492 78),Z5269,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1534,(R (R Z7326 u16 16) u80 80),Z1534,Z1534⟩,(R u109 Z2322 109),Z3536⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5625 u26 26) u90 90),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1772,(R Z7431 u24 24),Z1772,Z1772⟩,(R u113 Z2553 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4520,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z6746,Z1113,Z1113⟩,⟨Z2032,Z7784,Z2032,Z2032⟩,(R Z2861 u64 64)⟩,⟨⟨Z309,(R (R Z4939 u26 26) u90 90),Z309,Z309⟩,⟨Z1394,(R (R Z7117 u24 24) u64 64),Z1394,Z1394⟩,Z2201,(R Z3184 u64 64)⟩,⟨⟨(R u107 Z556 107),Z5363,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1589 23),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u109 (R u78 Z2362 78) 109),Z3620⟩,⟨⟨(R Z930 u90 90),Z5658,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),(R Z7508 u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2647,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z4636,Z161,Z161⟩,⟨(R u23 Z1160 23),Z6784,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2057,Z2885⟩,⟨⟨Z353,Z5013,Z353,Z353⟩,⟨(R u124 Z1448 124),(R Z7190 u24 24),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u107 Z2234 107),(R u124 Z3308 124)⟩,⟨⟨(R Z616 u80 80),Z5483,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7367 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2490 49),Z3691⟩,⟨⟨Z991,(R Z5784 u126 126),Z991,Z991⟩,⟨Z1876,(R Z7574 u24 24),Z1876,Z1876⟩,(R u124 Z2671 124),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4424 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,(R (R Z6258 u16 16) u80 80),Z1026,Z1026⟩,⟨Z1949,(R Z7655 u24 24),Z1949,Z1949⟩,Z2749⟩,⟨⟨Z190,Z4804,Z190,Z190⟩,⟨(R Z1249 u87 87),Z6850,(R Z1249 u87 87),(R Z1249 u87 87)⟩,Z2082,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z429,(R (R Z5242 u26 26) u90 90),Z429,Z429⟩,⟨Z1506,(R (R Z7311 u16 16) u80 80),Z1506,Z1506⟩,(R u45 Z2299 45),Z3439⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5609 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7410 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2525 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4452 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1045 23),(R Z6686 u64 64),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u70 Z1988 70),(R (R Z7684 u24 24) u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R Z2808 u63 63)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4871,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1360,(R (R Z7064 u16 16) u80 80),Z1360,Z1360⟩,(R u45 (R u43 Z2114 43) 45),(R u45 Z3115 45)⟩,⟨⟨(R u78 Z503 78),(R Z5305 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1559 78),(R (R Z7330 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 Z2326 109),Z3572⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z7460 u64 64),Z1778,Z1778⟩,(R u113 Z2557 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1129 70),(R (R Z6766 u16 16) u80 80),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z2044 u111 111),(R Z7822 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2867⟩,⟨⟨Z328,(R (R Z4979 u26 26) u90 90),Z328,Z328⟩,⟨(R Z1411 u123 123),Z7155,(R Z1411 u123 123),(R Z1411 u123 123)⟩,Z2205,(R u127 Z3252 127)⟩,⟨⟨Z565,Z5382,Z565,Z565⟩,⟨Z1604,(R (R Z7353 u16 16) u80 80),Z1604,Z1604⟩,(R u45 (R u43 Z2395 43) 45),Z3639⟩,⟨⟨(R Z934 u90 90),Z5667,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1850,Z7532,Z1850,Z1850⟩,(R Z2652 u60 60),Z4012⟩⟩,⟨⟨⟨Z165,Z4680,Z165,Z165⟩,⟨(R u23 Z1165 23),Z6797,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2061,Z2891⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z5023,(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨(R u124 Z1459 124),(R (R Z7294 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u43 Z2243 43),Z3325⟩,⟨⟨(R u45 Z634 45),(R (R Z5589 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1652,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1652,Z1652⟩,(R u113 Z2507 113),Z3715⟩,⟨⟨Z998,Z5797,Z998,Z998⟩,⟨Z1882,Z7597,Z1882,Z1882⟩,Z2677,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4430 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R Z6302 u24 24),Z1030,Z1030⟩,⟨(R Z1966 u6 6),(R Z7662 u24 24),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2756⟩,⟨⟨(R u1 Z206 1),(R (R Z4829 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1253,(R Z6862 u64 64),Z1253,Z1253⟩,Z2087,(R u124 Z3093 124)⟩,⟨⟨Z455,Z5248,Z455,Z455⟩,⟨Z1515,(R (R Z7318 u16 16) u80 80),Z1515,Z1515⟩,(R u45 Z2309 45),Z3464⟩,⟨⟨(R Z747 u16 16),(R (R Z5613 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R Z7423 u24 24),Z1731,Z1731⟩,(R u49 Z2529 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1090 u87 87),(R Z6736 u24 24),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2006,Z7744,Z2006,Z2006⟩,(R u127 Z2827 127)⟩,⟨⟨(R u70 Z289 70),Z4878,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1369,Z7082,Z1369,Z1369⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),(R (R Z5342 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1574 23),(R (R (R Z7334 u16 16) u24 24) u80 80),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u45 Z2331 45),Z3602⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z7489 u24 24),Z1782,Z1782⟩,(R u49 Z2578 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4576,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1133 70),(R (R Z6773 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2049,Z2875⟩,⟨⟨Z341,(R (R Z4983 u26 26) u90 90),Z341,Z341⟩,⟨Z1419,Z7164,Z1419,Z1419⟩,(R u43 Z2222 43),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z5431 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 Z1611 127),(R (R Z7357 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R (R Z2458 u16 16) u64 64),Z3654⟩,⟨⟨Z970,(R Z5700 u126 126),Z970,Z970⟩,⟨Z1859,(R Z7560 u64 64),Z1859,Z1859⟩,(R u124 Z2662 124),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R Z4704 u126 126),Z176,Z176⟩,⟨(R (R u23 Z1173 23) u24 24),Z6814,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,Z2065,(R u113 Z2928 113)⟩,⟨⟨(R u70 Z380 70),(R (R Z5195 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1468,(R (R Z7298 u16 16) u80 80),Z1468,Z1468⟩,(R u43 Z2249 43),Z3357⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5593 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1658,(R (R Z7383 u16 16) u80 80),Z1658,Z1658⟩,(R u113 Z2511 113),Z3756⟩,⟨⟨Z1005,Z5819,Z1005,Z1005⟩,⟨Z1886,(R Z7604 u64 64),Z1886,Z1886⟩,(R u113 Z2712 113),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4436 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,(R Z6458 u24 24),Z1034,Z1034⟩,⟨Z1975,(R Z7668 u24 24),Z1975,Z1975⟩,(R Z2782 u126 126)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4833 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1278 u26 26),(R (R Z7053 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2093,(R u124 Z3098 124)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5260,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1519,(R (R Z7322 u16 16) u80 80),Z1519,Z1519⟩,(R u109 Z2314 109),Z3493⟩,⟨⟨Z767,(R (R Z5619 u26 26) u90 90),Z767,Z767⟩,⟨Z1755,(R Z7427 u24 24),Z1755,Z1755⟩,(R u113 Z2549 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4484,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6740,Z1095,Z1095⟩,⟨Z2021,Z7776,Z2021,Z2021⟩,Z2841⟩,⟨⟨(R u70 Z296 70),Z4894,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1385,Z7098,Z1385,Z1385⟩,Z2176,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5347 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u23 Z1580 23),(R (R (R Z7338 u16 16) u24 24) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u45 Z2337 45),Z3616⟩,⟨⟨(R Z907 u26 26),(R (R Z5643 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1807,(R Z7503 u24 24),Z1807,Z1807⟩,(R u113 Z2605 113),Z3881⟩⟩,⟨⟨⟨Z156,Z4600,Z156,Z156⟩,⟨(R u70 Z1138 70),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2053,Z2880⟩,⟨⟨(R Z349 u87 87),(R (R Z4987 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1444,(R (R (R Z7176 u16 16) u24 24) u80 80),Z1444,Z1444⟩,(R u107 Z2226 107),(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z5437 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1625,(R (R Z7363 u16 16) u80 80),Z1625,Z1625⟩,(R (R Z2483 u80 80) u111 111),Z3683⟩,⟨⟨(R Z985 u87 87),Z5764,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R Z7570 u24 24),Z1867,Z1867⟩,Z2667,Z4108⟩⟩,⟨⟨⟨Z181,Z4742,Z181,Z181⟩,⟨Z1241,(R Z6822 u24 24),Z1241,Z1241⟩,Z2069,Z2952⟩,⟨⟨Z386,(R (R Z5209 u26 26) u90 90),Z386,Z386⟩,⟨Z1487,(R (R Z7302 u16 16) u80 80),Z1487,Z1487⟩,(R u124 (R u107 Z2271 107) 124),Z3397⟩,⟨⟨(R u109 Z663 109),(R (R Z5599 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1666,(R (R Z7388 u16 16) u80 80),Z1666,Z1666⟩,(R u113 Z2516 113),Z3761⟩,⟨⟨Z1018,(R Z5845 u126 126),Z1018,Z1018⟩,⟨Z1890,Z7627,Z1890,Z1890⟩,(R u113 Z2719 113),(R (R Z4318 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z6238 u16 16) u80 80),Z1023,Z1023⟩,⟨(R u109 Z1931 109),(R Z7652 u24 24),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734⟩,⟨⟨Z187,Z4791,Z187,Z187⟩,⟨Z1246,Z6843,Z1246,Z1246⟩,Z2079,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R Z404 u80 80),(R (R Z5239 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1503,(R (R Z7307 u16 16) u80 80),Z1503,Z1503⟩,(R u124 (R u107 Z2276 107) 124),Z3418⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5604 u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1676 u80 80),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2521 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4446 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z6478 u24 24),Z1041,Z1041⟩,⟨(R u70 Z1984 70),(R Z7678 u24 24),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2787⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4857 u126 126),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1304 u90 90),(R (R Z7059 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2100,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u78 Z496 78),Z5271,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z7327 u16 16) u80 80),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u109 Z2323 109),Z3540⟩,⟨⟨(R Z776 u111 111),(R (R Z5626 u26 26) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1773,(R (R Z7433 u24 24) u64 64),Z1773,Z1773⟩,(R u113 Z2554 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1124 70),(R (R Z6748 u16 16) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2034,(R Z7786 u64 64),Z2034,Z2034⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u23 Z310 23),Z4942,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1408 u123 123),Z7137,(R Z1408 u123 123),(R Z1408 u123 123)⟩,Z2202,(R u127 Z3239 127)⟩,⟨⟨(R u107 Z557 107),Z5376,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,(R (R Z7344 u16 16) u80 80),Z1599,Z1599⟩,(R u109 (R u78 Z2364 78) 109),Z3633⟩,⟨⟨(R Z931 u90 90),(R Z5661 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1833,(R (R Z7511 u24 24) u64 64),Z1833,Z1833⟩,(R Z2649 u60 60),(R (R Z4000 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4644 u126 126),Z162,Z162⟩,⟨(R u23 Z1161 23),Z6789,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2058,Z2886⟩,⟨⟨Z360,Z5015,Z360,Z360⟩,⟨(R u124 Z1449 124),(R Z7229 u24 24),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u107 Z2239 107),(R u124 Z3309 124)⟩,⟨⟨(R Z617 u80 80),Z5499,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u49 Z2496 49),Z3707⟩,⟨⟨Z992,Z5789,Z992,Z992⟩,⟨Z1879,(R Z7575 u24 24),Z1879,Z1879⟩,(R u124 Z2672 124),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4426 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z6270 u16 16) u80 80),Z1027,Z1027⟩,⟨Z1955,(R Z7656 u24 24),Z1955,Z1955⟩,Z2750⟩,⟨⟨Z191,(R (R Z4826 u26 26) u90 90),Z191,Z191⟩,⟨(R Z1250 u87 87),Z6851,(R Z1250 u87 87),(R Z1250 u87 87)⟩,Z2083,(R u43 Z3015 43)⟩,⟨⟨(R u65 Z434 65),(R (R Z5243 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,(R (R Z7314 u16 16) u80 80),Z1507,Z1507⟩,(R u45 Z2300 45),Z3460⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5610 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7411 u24 24),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2526 49),Z3800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4454 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1076,Z6731,Z1076,Z1076⟩,⟨(R u70 Z1989 70),Z7719,(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u127 Z2815 127)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4872,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1361,(R (R Z7065 u16 16) u80 80),Z1361,Z1361⟩,(R u45 (R u43 Z2115 43) 45),(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z509 u90 90),(R (R Z5314 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u109 Z2327 109),Z3581⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5632 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z7482 u64 64),Z1779,Z1779⟩,(R u113 Z2558 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4548 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R (R (R Z6767 u16 16) u24 24) u80 80),Z1130,Z1130⟩,⟨(R Z2046 u111 111),(R Z7836 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2870⟩,⟨⟨Z330,(R (R Z4980 u26 26) u90 90),Z330,Z330⟩,⟨(R Z1412 u123 123),Z7158,(R Z1412 u123 123),(R Z1412 u123 123)⟩,Z2206,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨Z579,Z5393,Z579,Z579⟩,⟨(R u127 Z1605 127),(R (R Z7354 u16 16) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,Z2435,Z3641⟩,⟨⟨Z936,(R Z5670 u126 126),Z936,Z936⟩,⟨Z1851,Z7533,Z1851,Z1851⟩,(R Z2653 u60 60),Z4056⟩⟩,⟨⟨⟨Z172,(R Z4688 u126 126),Z172,Z172⟩,⟨(R u23 Z1167 23),(R Z6805 u64 64),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2062,Z2892⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R Z5027 u126 126),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨(R Z1460 u90 90),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u43 Z2244 43),Z3326⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5590 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1653,(R (R Z7377 u16 16) u80 80),Z1653,Z1653⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨Z999,Z5798,Z999,Z999⟩,⟨Z1883,Z7598,Z1883,Z1883⟩,(R u49 Z2682 49),(R Z4248 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4431 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z6346 u64 64),Z1031,Z1031⟩,⟨(R Z1967 u6 6),(R Z7663 u24 24),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2764⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4830 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1254,Z6863,Z1254,Z1254⟩,Z2089,(R u124 Z3094 124)⟩,⟨⟨Z459,Z5253,Z459,Z459⟩,⟨Z1516,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1516,Z1516⟩,(R u45 Z2310 45),Z3465⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5615 u26 26) u90 90) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R Z7424 u24 24),Z1742,Z1742⟩,(R u49 Z2530 49),Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4470,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1091 u87 87),Z6737,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,(R Z7762 u64 64),Z2017,Z2017⟩,(R u127 Z2830 127)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4879,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1371,Z7086,Z1371,Z1371⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3151 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z5343 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,(R (R (R Z7335 u16 16) u24 24) u80 80),Z1575,Z1575⟩,(R u45 Z2332 45),Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5638 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z7492,Z1784,Z1784⟩,(R u49 Z2579 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4584 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z6774 u16 16) u80 80),Z1134,Z1134⟩,Z2050,Z2876⟩,⟨⟨Z344,(R (R Z4984 u26 26) u90 90),Z344,Z344⟩,⟨Z1421,(R (R Z7173 u16 16) u80 80),Z1421,Z1421⟩,(R u43 Z2223 43),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R Z590 u16 16),(R (R Z5432 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 Z1614 127),(R (R Z7358 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R (R Z2459 u16 16) u64 64),Z3672⟩,⟨⟨Z982,(R Z5723 u126 126),Z982,Z982⟩,⟨Z1862,(R Z7567 u24 24),Z1862,Z1862⟩,(R u124 Z2663 124),Z4080⟩⟩,⟨⟨⟨Z177,(R Z4716 u126 126),Z177,Z177⟩,⟨Z1238,(R Z6819 u24 24),Z1238,Z1238⟩,Z2066,(R u113 Z2937 113)⟩,⟨⟨(R u70 Z382 70),Z5197,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1470,(R (R Z7299 u16 16) u80 80),Z1470,Z1470⟩,(R u43 Z2251 43),Z3359⟩,⟨⟨(R u109 Z657 109),(R (R Z5594 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1660,(R (R Z7384 u16 16) u80 80),Z1660,Z1660⟩,(R u113 Z2512 113),Z3758⟩,⟨⟨Z1009,Z5828,Z1009,Z1009⟩,⟨Z1887,(R Z7611 u64 64),Z1887,Z1887⟩,(R u113 Z2713 113),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4438 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R Z6462 u24 24),Z1037,Z1037⟩,⟨(R u70 Z1976 70),(R Z7673 u24 24),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2783⟩,⟨⟨(R u65 Z232 65),(R (R Z4834 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R (R Z7054 u16 16) u80 80),Z1292,Z1292⟩,Z2094,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5262,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1521,(R (R Z7323 u16 16) u80 80),Z1521,Z1521⟩,(R u109 Z2315 109),Z3495⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5620 u26 26) u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1756,(R Z7428 u24 24),Z1756,Z1756⟩,(R u113 Z2550 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z6741,Z1100,Z1100⟩,⟨Z2022,Z7777,Z2022,Z2022⟩,Z2843⟩,⟨⟨Z300,(R (R Z4924 u26 26) u90 90),Z300,Z300⟩,⟨Z1387,Z7101,Z1387,Z1387⟩,Z2177,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z5348 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1583 23),(R (R (R Z7339 u16 16) u24 24) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u109 Z2357 109),Z3617⟩,⟨⟨(R Z908 u26 26),(R (R (R Z5645 u26 26) u90 90) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1815 107),(R Z7504 u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3984⟩⟩,⟨⟨⟨Z158,Z4604,Z158,Z158⟩,⟨(R u70 Z1140 70),Z6780,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2054,Z2881⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1445,(R (R Z7181 u16 16) u80 80),Z1445,Z1445⟩,(R u107 Z2228 107),(R u127 Z3298 127)⟩,⟨⟨(R Z613 u80 80),(R (R Z5438 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1626,(R (R Z7364 u16 16) u80 80),Z1626,Z1626⟩,(R (R Z2484 u80 80) u111 111),Z3684⟩,⟨⟨Z986,(R Z5766 u126 126),Z986,Z986⟩,⟨Z1870,(R Z7571 u24 24),Z1870,Z1870⟩,(R u124 Z2668 124),(R Z4116 u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z4771 u26 26) u90 90),Z182,Z182⟩,⟨Z1242,(R Z6823 u24 24),Z1242,Z1242⟩,Z2072,Z2963⟩,⟨⟨Z389,(R (R Z5235 u26 26) u90 90),Z389,Z389⟩,⟨Z1488,(R (R Z7303 u16 16) u80 80),Z1488,Z1488⟩,(R u107 Z2272 107),Z3399⟩,⟨⟨(R u109 Z664 109),(R (R Z5600 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1669,(R (R Z7390 u16 16) u80 80),Z1669,Z1669⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z1019,(R Z5864 u126 126),Z1019,Z1019⟩,⟨(R u45 Z1892 45),(R Z7629 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),(R (R Z4319 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23069 ok23069)
